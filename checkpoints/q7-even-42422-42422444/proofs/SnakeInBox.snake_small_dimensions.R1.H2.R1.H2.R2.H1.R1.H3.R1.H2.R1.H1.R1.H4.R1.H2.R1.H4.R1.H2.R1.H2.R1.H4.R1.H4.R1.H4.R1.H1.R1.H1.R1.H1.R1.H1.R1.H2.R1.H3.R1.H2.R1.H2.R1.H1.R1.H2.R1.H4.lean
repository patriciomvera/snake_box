import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s17976 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1130514568150859812) (lf 90117) (lf 90117)) (lf 102815948431523) (lf 58830516477995) (lf 85769021292572)) (node (node (lf 1155211) (lf 1071971069651173384) (lf 1155211) (lf 1155211)) (lf 9076653869361651925158) (lf 2105595) (lf 94565114265644)) (node (lf 1220755) (lf 11953832472922519257092) (lf 3260721) (lf 105560230510656)) (node (lf 253975) (lf 14027440272) (lf 837755301926486044) (lf 138002669043720))) (node (node (node (lf 1204359) (lf 1130514568553513002) (lf 1204359) (lf 1204359)) (lf 8707709974640019669132) (lf 15906480301) (lf 918834384642424872)) (node (node (lf 7527046286980976582794) (lf 936836693489877014) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 9224227824150619963546) (lf 3227907) (lf 6040502324)) (node (lf 12416458903) (lf 98531217785703672605851654) (lf 3178821) (lf 7114326088)) (node (lf 12953329823) (lf 6510321693) (lf 102263910383674) (lf 1130534357749841932))) (node (node (node (lf 2483200005) (lf 138002669535300) (lf 2483200005) (lf 2483200005)) (lf 12819226791) (lf 974899) (lf 6040502312)) (node (node (lf 1433735) (lf 7305766425083811184672) (lf 1433735) (lf 1433735)) (lf 106115691405471) (lf 3162383) (lf 918834385582129206)) (node (lf 85232590831888008332066826) (lf 927853687049044106) (lf 3391851) (lf 125351037239382)) (node (lf 55528357437477) (lf 15504007363) (lf 774704904257503260) (lf 1130507970141470742))) (node (node (node (lf 1122439) (lf 936831194992132104) (lf 1122439) (lf 1122439)) (lf 12282388627) (lf 958565) (lf 7084387488397454164012)) (node (node (lf 10805715081) (lf 127556637884486) (lf 10805715081) (lf 10805715081)) (lf 1597507) (lf 3277083) (lf 918836585008037946)) (node (lf 88521223397517) (lf 5302214727) (lf 3187075) (lf 137999716098084)) (node (lf 88859811120685952419553286) (lf 13208400242012121219142) (lf 864776896402423836) (lf 138004279803930)))) (node (node (node (node (lf 548871) (lf 138001058676774) (lf 548871) (lf 548871)) (lf 1417261) (lf 13355929156955920744490) (lf 94562832187432)) (node (node (lf 1155085) (lf 7305631306099873546252) (lf 1155085) (lf 1155085)) (lf 9076653868811560468630) (lf 2105533) (lf 1035922479409578028)) (node (lf 10537312389) (lf 15369543875) (lf 3424565) (lf 1026926274868412480)) (node (lf 12819112095) (lf 1728659) (lf 3489988619) (lf 1130485979237498892))) (node (node (node (lf 1597579) (lf 138001461477438) (lf 1597579) (lf 1597579)) (lf 385063) (lf 909415) (lf 102260621656104)) (node (node (lf 385055) (lf 114361558548502) (lf 385055) (lf 385055)) (lf 12685107357) (lf 3416479) (lf 7114276916)) (node (lf 12416458901) (lf 126457193447558) (lf 3260743) (lf 112156629188684)) (node (lf 2617548835) (lf 6510272591) (lf 9060434006) (lf 1130493676355878932))) (node (node (node (lf 11074084997) (lf 138004280164422) (lf 11074084997) (lf 11074084997)) (lf 4362444841) (lf 2056439) (lf 7114276904)) (node (node (lf 1695919) (lf 127557308776480) (lf 1695919) (lf 1695919)) (lf 864796144299262110) (lf 3293455) (lf 100062672371766)) (node (lf 6862900449933387776138) (lf 1679437) (lf 3408241) (lf 8053932118)) (node (lf 125905692565667) (lf 13134604257418382426180) (lf 85767947190300) (lf 138002669158422))) (node (node (node (lf 1122313) (lf 1044925282630533128) (lf 1122313) (lf 1122313)) (lf 1387172460461703188) (lf 8121147495) (lf 864785692227010604)) (node (lf 1543675923) (lf 5570650179) (lf 3195173) (lf 102261695627322)) (node (lf 846764701413228684) (lf 7449731143) (lf 3416479) (lf 1130484879457419272)) (node (lf 1035923583015338118) (lf 131407277777095) (lf 85768350007324) (lf 1130496975696117792)))) (node (node (node (node (lf 548899) (lf 1130514568285077542) (lf 548899) (lf 548899)) (lf 3020201997) (lf 7315742765) (lf 1035922479140667432)) (node (node (lf 95118293082253) (lf 936831195797438484) (lf 95118293082253) (lf 95118293082253)) (lf 34638576050203) (lf 974911) (lf 105558888153140)) (node (lf 10256632915856606773254) (lf 1026932878448541828) (lf 3408183) (lf 112156629106760)) (node (lf 855771900802187414) (lf 5839052823) (lf 126450682626059) (lf 1130494775330652172))) (node (node (node (lf 7158066364012550996100) (lf 16846225592) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 4228243499) (lf 7449960527) (lf 112155286896680)) (node (node (lf 1187975) (lf 127557308694550) (lf 1187975) (lf 1187975)) (lf 1564735) (lf 3178761) (lf 837769592020877366)) (node (lf 12416458889) (lf 180324806475844) (lf 3293515) (lf 112157300310092)) (node (lf 11476967587) (lf 745503) (lf 819740897712603164) (lf 138002669142036))) (node (node (node (lf 13221601413) (lf 16846225616) (lf 13221601413) (lf 13221601413)) (lf 532521) (lf 2056419) (lf 126450951569448)) (node (node (lf 2214731789) (lf 882806693175001126) (lf 2214731789) (lf 2214731789)) (lf 4362592289) (lf 3293461) (lf 100063611928630)) (node (lf 837756402512576650) (lf 114912724082885) (lf 3252619) (lf 8053850202)) (node (lf 1026915284114751620) (lf 128108474425541) (lf 819740900128636956) (lf 1130494776270176282))) (node (node (node (lf 79791760605864921497911300) (lf 936842190108573704) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 34638307581975) (lf 16577781943) (lf 864785694508711980)) (node (lf 10403094675) (lf 13624729795) (lf 3260711) (lf 102261695709242)) (node (lf 2214846491) (lf 16040730831) (lf 3359103) (lf 1130493675550572552)) (node (lf 22542605918217) (lf 128108608413863) (lf 918820093944234012) (lf 1130512368859136032)))) (node (node (node (node (lf 1204357) (lf 138001058709546) (lf 1204357) (lf 1204357)) (lf 846771849111306380) (lf 7315693645) (lf 112155286732840)) (node (node (lf 112711552966797) (lf 936857584076898324) (lf 112711552966797) (lf 112711552966797)) (lf 1414162721943142426) (lf 3162371) (lf 112155286896692)) (node (lf 12282159251) (lf 47834058006599) (lf 3244351) (lf 8053768264)) (node (lf 53330676293661) (lf 6510321755) (lf 112155286732811) (lf 1130511268005314572))) (node (node (node (lf 2483101701) (lf 1130514569895690302) (lf 2483101701) (lf 2483101701)) (lf 7449600047) (lf 16040706222) (lf 8053653544)) (node (node (lf 1302667) (lf 936838893184253984) (lf 1302667) (lf 1302667)) (lf 4228341815) (lf 3178765) (lf 918834384642572342)) (node (lf 1269787) (lf 58829979639883) (lf 3514795) (lf 6443188310)) (node (lf 15235113123) (lf 7181492323) (lf 85768349745180) (lf 1130493676490096662))) (node (node (node (lf 73735) (lf 6124949611188743929864) (lf 73735) (lf 73735)) (lf 3959857203) (lf 1859763) (lf 819749695013699628)) (node (node (lf 270353) (lf 127557308825638) (lf 270353) (lf 270353)) (lf 1153027620231151800) (lf 3277079) (lf 864793388808405050)) (node (lf 51129505521691) (lf 1062963875027697860) (lf 3449251) (lf 8053932122)) (node (lf 30239321546787) (lf 1062975421309026468) (lf 7527109337371195686940) (lf 1130511268944838682))) (node (node (node (lf 106507) (lf 936856483759947784) (lf 106507) (lf 106507)) (lf 105015777091735) (lf 25233924212) (lf 918828889097732140)) (node (lf 7748434236364146507923) (lf 15235375299) (lf 3260715) (lf 918839883140268096)) (node (lf 2080595991) (lf 1071971074416656582) (lf 100064618266635) (lf 1130507969201946632)) (node (lf 58827831877675) (lf 1908966) (lf 85768350154780) (lf 1130494776941264932))))) (node (node (node (node (node (lf 155653) (lf 138002669273124) (lf 155653) (lf 155653)) (lf 837765199746654346) (lf 13355938164705535475786) (lf 85769960816668)) (node (node (lf 1269899) (lf 936830095748923404) (lf 1269899) (lf 1269899)) (lf 9076653869361651925142) (lf 2056429) (lf 94566053789740)) (node (lf 10537312403) (lf 97926681079912863791333380) (lf 3309873) (lf 105559559454784)) (node (lf 516127) (lf 14027423888) (lf 94560953106439) (lf 138004279656456))) (node (node (node (lf 1335431) (lf 138002669322282) (lf 1335431) (lf 1335431)) (lf 1062952877763625100) (lf 7449960551) (lf 100062001020968)) (node (node (lf 7527046286980775231620) (lf 936838892513165334) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 9224218816401005428890) (lf 3252619) (lf 6443155508)) (node (lf 1319063) (lf 98531217821735768159698950) (lf 3162439) (lf 125351439925320)) (node (lf 12953329821) (lf 6241755165) (lf 105560230330375) (lf 1130485979774369812))) (node (node (node (lf 4630683653) (lf 1130534361507938372) (lf 4630683653) (lf 4630683653)) (lf 16040452263) (lf 811059) (lf 6443155496)) (node (node (lf 1695879) (lf 936856485370560544) (lf 1695879) (lf 1695879)) (lf 106115691372703) (lf 3211535) (lf 918834385984782390)) (node (lf 85232590957989897477251082) (lf 113263389532298) (lf 3441003) (lf 7114326102)) (node (lf 55528894308389) (lf 15504007331) (lf 774704904928591900) (lf 1130511268676403222))) (node (node (node (lf 1237127) (lf 936833394015420424) (lf 1237127) (lf 1237127)) (lf 12550824099) (lf 958517) (lf 7527109346167288709164)) (node (node (lf 14026940553) (lf 130857454469230) (lf 14026940553) (lf 14026940553)) (lf 4765294659) (lf 3178785) (lf 918836585679126586)) (node (lf 86322065875085) (lf 647243) (lf 3219847) (lf 138001460928574)) (node (lf 88859811120685952352403462) (lf 131407277777123) (lf 864776896805077020) (lf 1130534358689366042)))) (node (node (node (node (lf 286731) (lf 1130507971215212582) (lf 286731) (lf 286731)) (lf 3020251173) (lf 893035) (lf 918828887084204072)) (node (node (lf 80999653353768227677749252) (lf 936836692818788364) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 12953526455) (lf 1941693) (lf 100060390408244)) (node (lf 1237015) (lf 15369609413) (lf 3473717) (lf 105560230592576)) (node (lf 10671579287) (lf 1728709) (lf 100059182333959) (lf 1130488178260787212))) (node (node (node (lf 1335443) (lf 138001998348358) (lf 1335443) (lf 1335443)) (lf 516143) (lf 7449927759) (lf 1035930175722176552)) (node (node (lf 647215) (lf 936856484699471894) (lf 647215) (lf 647215)) (lf 12953559213) (lf 3482023) (lf 8053801012)) (node (lf 12416360585) (lf 126457663250566) (lf 3457353) (lf 112157300277324)) (node (lf 2885984291) (lf 794711) (lf 126450683002891) (lf 1130494775867523092))) (node (node (node (lf 13221568645) (lf 1130534361642156102) (lf 13221568645) (lf 13221568645)) (lf 368681) (lf 2023651) (lf 8053801000)) (node (node (lf 7600842271574581133446) (lf 828753601907441700) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 864796144030826654) (lf 3178773) (lf 100062001315894)) (node (lf 711654513434574986) (lf 51132458688581) (lf 3457393) (lf 125351037239386)) (node (lf 125905692565637) (lf 13134604257418382426148) (lf 85768349843484) (lf 1130534358420930582))) (node (node (node (lf 40134925950981) (lf 828753600028393480) (lf 40134925950981) (lf 40134925950981)) (lf 11363716796102272647188) (lf 8121147479) (lf 864785692495446060)) (node (lf 1812111379) (lf 6644392003) (lf 3309861) (lf 102261024571450)) (node (lf 846763051944411276) (lf 909391) (lf 3441021) (lf 1130485978969063432)) (node (lf 1035927981531652230) (lf 131407277777063) (lf 918820091662532636) (lf 138001058627616)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138002669289510) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 95119232770189) (lf 893029) (lf 94565113888808)) (node (node (lf 112710479126669) (lf 936838892378947604) (lf 112710479126669) (lf 112710479126669)) (lf 32439015923739) (lf 909375) (lf 105559156588596)) (node (lf 10256777031044682629126) (lf 1630279) (lf 3522871) (lf 112157300195400)) (node (lf 1318945) (lf 6241869899) (lf 94564040146951) (lf 1130496974353940492))) (node (node (node (lf 1089541) (lf 138004682702958) (lf 1089541) (lf 1089541)) (lf 7449468971) (lf 7449927759) (lf 6040387624)) (node (node (lf 1302673) (lf 7305631313796454940698) (lf 1302673) (lf 1302673)) (lf 35738356244535) (lf 3211529) (lf 837769592289312822)) (node (lf 1515681) (lf 180324806459400) (lf 3391821) (lf 112158239834188)) (node (lf 12013838499) (lf 193520556802080) (lf 837755296490520604) (lf 1130534358286712852))) (node (node (node (lf 11074183301) (lf 138004682899566) (lf 11074183301) (lf 11074183301)) (lf 11215908652483279650832) (lf 2056403) (lf 918828887084269612)) (node (node (lf 139277) (lf 127555698212902) (lf 139277) (lf 139277)) (lf 106115691389089) (lf 3162391) (lf 1026920777310273590)) (node (lf 1286173) (lf 114912724082829) (lf 3375481) (lf 125351439925338)) (node (lf 125355399856260) (lf 128108474179749) (lf 819740900531290140) (lf 1130496975293464602))) (node (node (node (lf 9740205152083120300038) (lf 114361558433800) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 11437512784544503578662) (lf 206716307161204) (lf 94565114118188)) (node (lf 10403111059) (lf 14161600707) (lf 3309863) (lf 1035930175990972474)) (node (lf 2214846487) (lf 13893198023) (lf 3383707) (lf 1130494775062216712)) (node (lf 2751782921) (lf 131407143297191) (lf 85767947468828) (lf 1130514567882424352)))) (node (node (node (node (lf 1335429) (lf 1130507971483648042) (lf 1335429) (lf 1335429)) (lf 1062952877763674276) (lf 7315497005) (lf 6040223784)) (node (node (lf 6346382602072256233604) (lf 936859783100186644) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 105015911211163) (lf 3187075) (lf 112156226453556)) (node (lf 10805764245) (lf 56630151028807) (lf 3277119) (lf 125351037190216)) (node (lf 10625612834976808796176) (lf 6241869901) (lf 100064886849590) (lf 1130512367516958732))) (node (node (node (lf 4630585349) (lf 138002669486142) (lf 4630585349) (lf 4630585349)) (lf 11745452199) (lf 131407076245678) (lf 112156226453544)) (node (node (lf 1433739) (lf 7305658338692754096160) (lf 1433739) (lf 1433739)) (lf 96111964126363120197550110) (lf 3195149) (lf 100061598515254)) (node (lf 32437539397651) (lf 99739700883462732043010058) (lf 3391845) (lf 125351037190230)) (node (lf 8338730055520019054755) (lf 15504023779) (lf 85769020833820) (lf 1130494776001740822))) (node (node (node (lf 188423) (lf 7453115184498247565320) (lf 188423) (lf 188423)) (lf 3959873587) (lf 1728691) (lf 819749696221659180)) (node (node (lf 9731940489) (lf 936857585553293354) (lf 9731940489) (lf 9731940489)) (lf 1153027620231151776) (lf 3293463) (lf 864793389076840506)) (node (lf 15944730714125) (lf 1062962225558880396) (lf 3473785) (lf 125351439925344)) (node (lf 30239724199971) (lf 1062977070777794724) (lf 837755298638151708) (lf 1130512368456482842))) (node (node (node (lf 221195) (lf 936857583271591944) (lf 221195) (lf 221195)) (lf 101717107859607) (lf 2056379) (lf 94564040491052)) (node (lf 1220629) (lf 8338874188302428700867) (lf 3309867) (lf 918839883542921280)) (node (lf 4228112411) (lf 14027440332) (lf 102263641554955) (lf 1130511267736879112)) (node (lf 90067113590792198824411146) (lf 1908964) (lf 1035913683048022044) (lf 1130496975964553252))))) (node (node (node (node (node (lf 286725) (lf 1130534359360454692) (lf 286725) (lf 286725)) (lf 837764100167843978) (lf 13355938164705535475754) (lf 1026906484061798428)) (node (node (lf 1400971) (lf 936831195260567564) (lf 1400971) (lf 1400971)) (lf 9076626847213796245654) (lf 2056381) (lf 1026915280154820652)) (node (lf 1286293) (lf 13758931139) (lf 3375413) (lf 1026926274868363328)) (node (lf 10805829787) (lf 1728595) (lf 94560953106443) (lf 1130534357481406472))) (node (node (node (lf 1597575) (lf 138004279935018) (lf 1597575) (lf 1597575)) (lf 1433647) (lf 909419) (lf 100062672109608)) (node (node (lf 253969) (lf 936839992024809494) (lf 253969) (lf 253969)) (lf 12953559227) (lf 3285391) (lf 7114244148)) (node (lf 12416376969) (lf 113263053914246) (lf 3211591) (lf 126450951569480)) (node (lf 106113677893777) (lf 6510305367) (lf 105560230330379) (lf 1130488178797658132))) (node (node (node (lf 9463472261) (lf 1130514570432561222) (lf 9463472261) (lf 9463472261)) (lf 16040583343) (lf 679987) (lf 7114244136)) (node (node (lf 1433759) (lf 1044943975939096608) (lf 1433759) (lf 1433759)) (lf 864796144299327662) (lf 3244303) (lf 918834386655871030)) (node (lf 85232590957989897410068490) (lf 112163810721930) (lf 3457387) (lf 8053850198)) (node (lf 55528894341157) (lf 1876069) (lf 819740897712701468) (lf 1130512368188047382))) (node (node (node (lf 1368199) (lf 6125039683181291503624) (lf 1368199) (lf 1368199)) (lf 12550824083) (lf 2023543) (lf 837764094731173932)) (node (node (lf 14027071633) (lf 936857586895470654) (lf 14027071633) (lf 14027071633)) (lf 5033730115) (lf 3244321) (lf 102260621885498)) (node (lf 88521223348365) (lf 7449731147) (lf 3375485) (lf 138004682154094)) (node (lf 127005875298467) (lf 128108608643271) (lf 864776897476165660) (lf 1130493677161185312)))) (node (node (node (node (lf 286739) (lf 1130511269750145062) (lf 286739) (lf 286739)) (lf 3020251149) (lf 7315742821) (lf 94563771711528)) (node (node (lf 81000833945388945089052676) (lf 936857583540027404) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 1531963) (lf 140754267504828) (lf 918834384642424884)) (node (lf 47832446984211) (lf 125907840311429) (lf 3522869) (lf 1026926275271098432)) (node (lf 12819095707) (lf 1613973) (lf 100059182333963) (lf 1130491476795719692))) (node (node (node (lf 1597587) (lf 138002266783818) (lf 1597587) (lf 1597587)) (lf 909359) (lf 909391) (lf 102261695397928)) (node (node (lf 81605370723245044590002182) (lf 936857584211116054) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 12953559197) (lf 3547567) (lf 125351439925300)) (node (lf 1220745) (lf 1035941177349128326) (lf 3195211) (lf 112156629221452)) (node (lf 2886000675) (lf 745559) (lf 9329000538) (lf 1130496974890811412))) (node (node (node (lf 10000375941) (lf 138002669584458) (lf 10000375941) (lf 10000375941)) (lf 532525) (lf 2023635) (lf 7114326056)) (node (node (lf 1187857) (lf 936839992964333604) (lf 1187857) (lf 1187857)) (lf 860289795624386718) (lf 3195157) (lf 1026920777310224438)) (node (lf 837756402579759242) (lf 12249124504285601153092) (lf 3482023) (lf 126450683084890)) (node (lf 94569074278532) (lf 13134604253569890156580) (lf 819740898920677404) (lf 1130491477735243802))) (node (node (node (lf 9740061023700435124228) (lf 936839991085285384) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1387172460461588500) (lf 8121147447) (lf 864785692898099244)) (node (lf 1812127763) (lf 13356277955) (lf 3162407) (lf 1035930175722438714)) (node (lf 846764701413179532) (lf 14027448523) (lf 3473789) (lf 1130488177992351752)) (node (lf 8486322024707295297670) (lf 135805324288199) (lf 8486421093999130017820) (lf 1130507970812559392)))) (node (node (node (node (lf 1106053) (lf 138004279902246) (lf 1106053) (lf 1106053)) (lf 103915460010125) (lf 893005) (lf 94566053412904)) (node (node (lf 112710479093893) (lf 7231871355800711905300) (lf 112710479093893) (lf 112710479093893)) (lf 1414164371814629418) (lf 210014640652350) (lf 105559559241780)) (node (lf 10256777044239291965446) (lf 47833655337027) (lf 3359035) (lf 125351037157448)) (node (lf 53328528793629) (lf 6107586635) (lf 94567328858156) (lf 138001058463756))) (node (node (node (lf 872488965) (lf 1130511271360757822) (lf 872488965) (lf 872488965)) (lf 4228243495) (lf 16040902862) (lf 6443040808)) (node (node (lf 1433745) (lf 936857584479551514) (lf 1433745) (lf 1433745)) (lf 4362592315) (lf 3227913) (lf 864791190053584950)) (node (lf 1515657) (lf 1663051) (lf 3318163) (lf 112157300359244)) (node (lf 11476983971) (lf 6913040483) (lf 85766739132444) (lf 1130488178931875862))) (node (node (node (lf 13221666949) (lf 138004683096174) (lf 13221666949) (lf 13221666949)) (lf 1466419) (lf 2056371) (lf 94564040212524)) (node (node (lf 2214731785) (lf 936856485773213734) (lf 2214731785) (lf 2214731785)) (lf 141300197744825) (lf 3211543) (lf 100062672453686)) (node (lf 18143888236565) (lf 112713566560397) (lf 3408249) (lf 125352379449434)) (node (lf 125355869642884) (lf 1062977070778040516) (lf 8412535038512355262492) (lf 138001058578458))) (node (node (node (lf 79174032212100) (lf 127555697967112) (lf 79174032212100) (lf 79174032212100)) (lf 11437512784544503578646) (lf 206716307161204) (lf 918828888023990316)) (node (lf 12013756563) (lf 15235342531) (lf 3162411) (lf 102262635315258)) (node (lf 4228128799) (lf 16040714443) (lf 9060024331) (lf 1130496974085505032)) (node (lf 2751766537) (lf 9076870067985174806694) (lf 85768350122012) (lf 138002669240352)))) (node (node (node (node (lf 1597573) (lf 1130511270018580522) (lf 1597573) (lf 1597573)) (lf 1062944631225090188) (lf 15906676941) (lf 6442876968)) (node (node (lf 7526974222789667537028) (lf 127557308678164) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 9224227824150620029098) (lf 3195139) (lf 112156629106740)) (node (lf 12416376981) (lf 56630687899719) (lf 3309887) (lf 7114276936)) (node (lf 10625756950164884652048) (lf 6241869853) (lf 918836587893719098) (lf 1130514566540247052))) (node (node (node (lf 1409392645) (lf 138004280098878) (lf 1409392645) (lf 1409392645)) (lf 12819226795) (lf 24696963180) (lf 112156629106728)) (node (node (lf 1695883) (lf 936839992695898144) (lf 1695883) (lf 1695883)) (lf 106115691405495) (lf 3244301) (lf 100062001168438)) (node (lf 50031738724379) (lf 99740291233317385855918090) (lf 3457381) (lf 7114276950)) (node (lf 1351717) (lf 15369789635) (lf 7527046286976412385308) (lf 1130496975025029142))) (node (node (node (lf 319495) (lf 936825697433911304) (lf 319495) (lf 319495)) (lf 12550856883) (lf 1126035161941164210) (lf 819749696624312364)) (node (node (lf 10805715085) (lf 127556503666756) (lf 10805715085) (lf 10805715085)) (lf 1153027620231119008) (lf 3195163) (lf 864793390150582330)) (node (lf 18143888187405) (lf 1062963875027648652) (lf 3506553) (lf 137997837049864)) (node (lf 88858040197222780681601030) (lf 1892455) (lf 837755299040804892) (lf 1130514567479771162))) (node (node (node (lf 352267) (lf 936859782294880264) (lf 352267) (lf 352267)) (lf 105015642742935) (lf 893021) (lf 94564443144236)) (node (lf 1243008891726479364) (lf 1613893) (lf 3178801) (lf 918839884214009920)) (node (lf 253979) (lf 114912791199888) (lf 105562176487435) (lf 1130512367248523272)) (node (lf 90068884478223274941366282) (lf 59930564976683) (lf 85769021243420) (lf 138001058660388))))) (node (node (node (node (node (lf 548869) (lf 1130496976098770982) (lf 548869) (lf 548869)) (lf 837765199679471754) (lf 13355938164705535279146) (lf 1035913683316555804)) (node (node (lf 1663115) (lf 7305604284502109274124) (lf 1663115) (lf 1663115)) (lf 9076653869361651826838) (lf 2105581) (lf 1026915281094344748)) (node (lf 1220741) (lf 125907840311491) (lf 3391797) (lf 105560230543424)) (node (lf 10805829783) (lf 1728707) (lf 3489988615) (lf 1130484879725854732))) (node (node (node (lf 1335435) (lf 1130534359763107882) (lf 1335435) (lf 1335435)) (lf 385067) (lf 7449960527) (lf 864793387331960872)) (node (node (lf 253963) (lf 882806692101259286) (lf 253963) (lf 253963)) (lf 12685107373) (lf 3318163) (lf 6443188276)) (node (lf 1515671) (lf 1035941177349128326) (lf 3227975) (lf 112156226535500)) (node (lf 1335331) (lf 794715) (lf 9060483144) (lf 1130491477332590612))) (node (node (node (lf 10000343173) (lf 138002669551686) (lf 10000343173) (lf 10000343173)) (lf 4362461225) (lf 13651122103079349665842) (lf 6443188264)) (node (node (lf 1695903) (lf 936859783905493024) (lf 1695903) (lf 1695903)) (lf 864796144299327646) (lf 3260687) (lf 100062001283126)) (node (lf 102814874558611) (lf 113263322349706) (lf 3285391) (lf 125351439925334)) (node (lf 88255274378863047984037892) (lf 55531981545509) (lf 918820090991247388) (lf 1130514567211335702))) (node (node (node (lf 1630343) (lf 936836692550352904) (lf 1630343) (lf 1630343)) (lf 1387172460461703204) (lf 991351) (lf 837764095804915756)) (node (lf 1204243) (lf 5033746499) (lf 3277089) (lf 102261024538682)) (node (lf 846764701413228692) (lf 647239) (lf 3391869) (lf 1130480481410842632)) (node (lf 819750800901554310) (lf 135805726957799) (lf 918820090991411228) (lf 1130494776672829472)))) (node (node (node (node (lf 548883) (lf 1130512369261789222) (lf 548883) (lf 548883)) (lf 7315234859) (lf 7315742797) (lf 94564040146984)) (node (node (lf 81000834017446539126980612) (lf 7231799298206673846292) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 34638576115755) (lf 974959) (lf 100062001020980)) (node (lf 47832447049751) (lf 15369543813) (lf 3359031) (lf 105561170198592)) (node (lf 12819095703) (lf 14094467220) (lf 9060401192) (lf 1130493675819008012))) (node (node (node (lf 1597603) (lf 16846028984) (lf 1597603) (lf 1597603)) (lf 3154468903) (lf 7449960551) (lf 105560230330408)) (node (node (lf 1187979) (lf 936859783234404374) (lf 1187979) (lf 1187979)) (lf 12684992669) (lf 3383707) (lf 8053932084)) (node (lf 1515669) (lf 40136939708425) (lf 3260747) (lf 1035940071327088716)) (node (lf 11208532131) (lf 745551) (lf 85765396955164) (lf 1130507970007253012))) (node (node (node (lf 11074117765) (lf 1130534361910591562) (lf 11074117765) (lf 11074117765)) (lf 4362412049) (lf 2023603) (lf 125351439925288)) (node (node (lf 1140957193) (lf 1044926384021225508) (lf 1140957193) (lf 1140957193)) (lf 1581121) (lf 3227925) (lf 100062672404534)) (node (lf 837755303000948874) (lf 12249124504285601103884) (lf 3359091) (lf 7114326106)) (node (lf 125355869642914) (lf 13134604257418382180388) (lf 7527091322972686172188) (lf 1130493676758532122))) (node (node (node (lf 9740205138888510980100) (lf 1044926382142177288) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1499191) (lf 974903) (lf 864785693569187884)) (node (lf 10134659219) (lf 13624713411) (lf 3227943) (lf 102261695660090)) (node (lf 1302559) (lf 14027448519) (lf 3539325) (lf 1130491476527284232)) (node (lf 2751782949) (lf 135805324288167) (lf 918820093004709916) (lf 1130511269347491872)))) (node (node (node (node (lf 1138821) (lf 1130534359494672422) (lf 1138821) (lf 1138821)) (lf 130303739076749) (lf 892973) (lf 100059182432296)) (node (node (lf 112711552835717) (lf 936839991890591764) (lf 112711552835717) (lf 112711552835717)) (lf 1414164371814629402) (lf 2105536) (lf 105560230330420)) (node (lf 84023517546408279781031942) (lf 56629748359235) (lf 3391803) (lf 7114244168)) (node (lf 53328528777233) (lf 6107521051) (lf 94567328989228) (lf 1130507969470382092))) (node (node (node (lf 1409359877) (lf 1130512370872401982) (lf 1409359877) (lf 1409359877)) (lf 7449468967) (lf 16040902830) (lf 7114129448)) (node (node (lf 1695889) (lf 7305649331493499338784) (lf 1695889) (lf 1695889)) (lf 4362592311) (lf 3293449) (lf 864791191127326774)) (node (lf 828750302433935496) (lf 58829979623499) (lf 3490145) (lf 1026932872340865100)) (node (lf 12013887651) (lf 7181475939) (lf 918820090991149084) (lf 1130491477466808342))) (node (node (node (lf 1105927) (lf 5903588682303826657288) (lf 1105927) (lf 1105927)) (lf 3691421747) (lf 1859795) (lf 94565113954348)) (node (node (lf 139273) (lf 936857585284857894) (lf 139273) (lf 139273)) (lf 869299194305118368) (lf 3227927) (lf 1026920777712959542)) (node (lf 18143888236557) (lf 114912724033677) (lf 3424633) (lf 126450951569498)) (node (lf 1368103) (lf 1062977070778040484) (lf 819740901202378780) (lf 1130507970409906202))) (node (node (node (lf 1138699) (lf 936853185225015304) (lf 1138699) (lf 1138699)) (lf 105015777091751) (lf 206716307161204) (lf 918828888426643500)) (node (lf 14161240211) (lf 14161633475) (lf 3195179) (lf 105559559307328)) (node (lf 270367) (lf 16040714439) (lf 9060122635) (lf 138001058430984)) (node (lf 1400875) (lf 15638249700) (lf 85769021210652) (lf 1130534359092019232)))) (node (node (node (node (lf 1138823) (lf 1130512369530224682) (lf 1138823) (lf 1138823)) (lf 1062952877763674252) (lf 15906676909) (lf 100060390408232)) (node (node (lf 7527046280383705464964) (lf 7305631311597431685142) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 9224227824150620029082) (lf 3219847) (lf 112157300195380)) (node (lf 10805764233) (lf 98530627489893313900199942) (lf 3547567) (lf 8053801032)) (node (lf 10625756967207516225552) (lf 6510321741) (lf 102263910252602) (lf 138002669076492))) (node (node (node (lf 4630618117) (lf 1130534361105285182) (lf 4630618117) (lf 4630618117)) (lf 16040452267) (lf 974947) (lf 112157300195368)) (node (node (lf 1302663) (lf 7305676353091263610912) (lf 1302663) (lf 1302663)) (lf 106115691405487) (lf 3260685) (lf 100063611781174)) (node (lf 85231410240267290920763402) (lf 99740291233317385788735498) (lf 3457383) (lf 8053801046)) (node (lf 29140078370853) (lf 15369789603) (lf 774704903854850076) (lf 138001058545686))) (node (node (node (lf 581639) (lf 936830095480487944) (lf 581639) (lf 581639)) (lf 12282388643) (lf 991349) (lf 819749697295401004)) (node (node (lf 14026940557) (lf 114362498351174) (lf 14026940557) (lf 14026940557)) (lf 1153027620096901280) (lf 3244315) (lf 918836584605384762)) (node (lf 88521223397525) (lf 1695823) (lf 3539321) (lf 137998776573974)) (node (lf 88859811084653856798556166) (lf 61029808136231) (lf 837755299711893532) (lf 138002669191194))) (node (node (node (lf 614411) (lf 127557308579848) (lf 614411) (lf 614411)) (lf 7010591510958326464662) (lf 208914994790492) (lf 94564443177004)) (node (lf 10182836931262867980292) (lf 55530505183301) (lf 3211569) (lf 105559156768832)) (node (lf 4228112407) (lf 114912791199888) (lf 9060679691) (lf 1130514566271811592)) (node (lf 102816082665643) (lf 61030076604459) (lf 85769960767516) (lf 1130507971080994852))))))
set_option maxRecDepth 524288 in
private def p17976 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7cc3c28833121a24d208dc941014e084c413822700fa082423d811b02a624e43f1892b0276090416682c904fa0b3c3e5892500b605e43c280d70c2904ee419813b02661fda09dc941014e246c3c280d70426209c40b81ad00ba24ac08d815312721f8c02780af01020274113807d041211ec16382c5059e094c27e885309360d5c1a9849909ea210c42781fb00760b9409d8012839f073c276491b8236054c49c891b0fc524ae08d815312721f8c289881703e61e1448dc833121b04c409587f702aa1eca289c065048206bc28981e6823725143c2892b023607cc28988168237250448d87f702c21f8c495826f128a1e1402c80a70426209c113811b0936134c2768671102e09f43e5890d02f2044208dc92b1282029c4a2878501ae016448d87f70426209c113820908f6115422484b109fa01b408d8253006e0b3c3d982c902520904142416182c224e2495c91b0fee11ec49582c48237016408d806d006e1eca4a2c91b0fee04c441949259282013c03080af00e9246e492891b0f0924964a080a70426209c4a28241102e06b4113807d08f60b1c16282cf00e50b1e4a080a703e6084c41381ad044e09bc49282c6920b094c48281dc928f1584276494583261214240847b059a0b2414582de9283029c49fc485090611ec10f8223010a08f44a040af814e1214241847b015e02d449f821f1287088c4a0c1b1040d24fe06f88528a5f0d4c42944e18ac6130a004c14109ba138424f84a5098614bc05680090675029e0538832926b03b402d8934927b036449d4917890a120423d89169277066c056892109c524e623d89338106053248ec91d02ae02043d0459585be0b12053c595123e029a493c49b096201b248fc47b03120b4c16440a783aa209c053820b100a08343d0804f0102089c2ca847b0fee249c49887851266054c04d80b312320534137827904ee1f8c3e5881701da06b448f493380b20364493822700fa24cc0c7818d0f961f8c3b2893781da02b449ac4c10986131424d849f0946138c26e84d7033a05041d281129267089c03e847b059a0b2413b82cf102e06b40394931809e020424280db039a026c015812b02ce24b60c688ec8b2b029c0ea882700fa121423d80b5017603141128241102e06b4105820d100a1e84027809b02a6165416282cf05a61fdc0398785039a04ac01588ed02cd01ce0f980d9124e01740cd84e309ca126c25184c109da12d405681df00e601b41ee831b0076212c42988f71085165605a80bb03aa209c053820b100a08343d0804f0136090440b81ad044a031413782790b2a1f2a492c05d03ba13b424d84b101ae249c48f800300d9165602781cd005623b43f1817901da165448f812b0f09247e02e81f30222077426c854709e116563f180ed02f2017424287b302ce04c43c2803703e6035c2b8c11100da134c0e7c5610961029e41980a70c1a15c423d81cf100a07bc40b859504ee0b32053c925014d165630685710482205c0f781cf1009029e2ca80a70166063c0c681890f961f8c076891f109e241c496492f86920cea496c84b072219ea495c2d31065075623d808503a924a61a98342921b039c076890c924b0eb41d3867c8a8315a42a046158eca248a27fc4f3015a129c26444af88f624920eac23d0405029e49387f7014e1f8c0bc87cb01fe20ca0e7c1cf0036075207fc47b04f20b4c16240a7924e1fdc0b780a7014a15c4257847b010605340a8815f02a6058400c802b01ce1ecc3d0803d011612ec25e849f094613fc267861503a220140e180fe8c2b05bc05480a508f6185416482cf04a5249e0b7847b02e205cc3f187cb01062492338c1ad03b918560b780bb124d0b1e16387ca8ae319c430a8570924f11ec0c0817d0f961f8c492c0f302a1248e12980ad09fa24862b084c0923f1f8c3fb891d0eca01ec24283970b7e05040b4816709c2013404f84a5069214bc19d82e510860d5c429491d82a605540ab87b30f42244e026809a8ecb0d9c1b1884b120e213a30ac47b017e030416645718ce224643b282b1123a090440b89130ae21852489c1f30f0a244c03a491d8ce2246c3c2860d03e607d440b854b1009183630783ad0c19246e09a8832923311ec05980b50599152e0d781e6895712ac2a54671923218541288671051620ca48cc2b111d5245e05a891585be0b22489c48308a2012402583d891d7119c24a88eb08e5244603382ed0651243e00e802f039924363f188ed88f61a1e04181508ae3119c47644af85621a1c23384ae8a2709dc41942c784f220ca162c2c7018a0b12257c4950ae212bc2a9876508e912b625685128a2b0a5c28a84af0aa611d2282c5050a29242e2aa88fd8ad2141a287c5730a1d14162b985048a1309a423f88fd0a110e0e20e830b06b10dee1bd80b7070524260d981b11205241e043837305e20d1a482c4ed0ac213f2151c47b054e0a8a481c47b05452406033832487cb0f941f6845c91ff02f4061803091fb15642b548fb80c201d247cc3970efd0d0604382ef068123de1b7806705da0c9a1a0c35106da0d0247ac36f064923ce157848c8acb15cc2b24407881e0cdc20348f188be11d41e588ef8aaa14ee2b4853a91db11d424a88eb8aa623a62b9857081ef03dc0a5447988be11e223bc45f08da11da473c387071200c214ac25b05660a52239c45f08e5) (ReplayFast.packedGroup 6 0x243dd896100b6029c4b5822d08f602b426084c50936128c27184d712e21f9c16982c504de04424b8c96100b611ec088811304de0b1416783ab033d25be1ff881092db054c0cd496b86ca0da44b4c811120e203a4b3c05b015a140c08b496581ae04c43b9496181ce03b44b0450584ce141414b496381ae034c026882f0ecd258649687d092bf021c48383430f360d4c423495d81b2035c3b7495b83aa036406b87e912b304c43ba495782e605e43e6478f84161e3a4aac03700d9254e2838266923f11ec22a84490312247c14282cc92a320441ef8844929f158c25d494d84de19c24a5c7d10fba0f7c48387da8acb111c23f85650a9d252606f804f0135129e25384ee928b01744864689884a1a2249bc17102ae02b404689358982158425c492b8102011404d46f388f610943794929890a0114023816a905f0db4417492586ca0da442249218946246e26280ac800f02b426084c50936128c2588527000e01c2489c05d00be203a486c1ad03bd20be04089288b2b1214240847b08aa112414285948f530b9c1c883228f3b23b411e85838056081a257c23d040d046e04184ae8013002449f81d5014e046c2c188188ca3039c076892d0fa5160e053800902360904242848108f601f42c182df058a0b24137827d02de06343d446158fb6241c3ee44a581da12922c1c0a70012046c49f824108f6062416482cd04de09f42c187948b7f01b400181108b2f012447d45838b2e1efa218c6130b0610c4491459780ca16fc0bc80ed00b6034c106823300fa165c30a80cb06be02b426284a309ae045c417836f072220aa30ac0e5105d165e043859707fe20b22dfc7d5034624e20d5c36d0195046e49f81d50482019423d8277123e0b340f380b9018e05bc0c6802f034e06bc1a3811b00b605940d585bf1256082c106878e8b7f08b43f9879d0fba03640ab836b124106ae24281690f261fec3e987e9104208440ab83970b7d046e0c780b903aa19443de40098482019400481af0c2a09040538485090211ec0d5816f031e06340c482df058a09bc08d48ff8a0602b2252c4a5015920c62a884d68237020408d81650f511fae212862e8f5308b43df87eb0faa016c07680d9022224d4281c4d7094f154426244a5894a131a0d5c241121a00240d7804f0102046c03280a7090a120423d82c9059a032c16f826f04fa05840b281e903561f54418822d06be01941f880750f7e016c07684a701ae02b441584c50946135c4a044a78efa1dd43c0836d11f21dfc1ff83910e790bee253850283571efc0bc87d4800f001c190416580f601f43e9404d81ae1e02004c2410102046c03280a7090a120c240847b08aa114c10d8009009a0b2416682cf04ee09f448682df019605840d5816501f21ea440c87bf0faa08cc0bc807b06be0204229845100b6248c06b882f0eee01141b6836f013e23fc1ab82fa8f531ea43fe41658102059448947a984162062254c56109a506ae120847b059a09dc492804512350136004848509060904040811b0436029c059816f031e06340c484a900fa08cc0d587b90f9e1f9406c836b124202040a98155013601343d4492180b624da48ac06d015a248425841ab814e0904040811b001212a40d58189031a063c0b780c7090a120c10d80650416185448a49418722045a49ac7bf00b60dac056491581021efc417805b125624a4416461584ee079a254c24100ca079c13b88188013121424182410102046c10d80a7003600ac017892d0952249405980c702de062404f809b068e059c1a481530012063c30a4009805624b40d384850906090408d821b00fa08cc48a805b001207d4105892b105a04ac3bf492b846601f41b283ff0d0207f427b849f098602b406c83970f9900263e787e5100203b406c8008924b121424182410102046c10d848108f60b241668277121a0b7c0d1809a92371ff40fa8776922b121424182410236086c23d8651059a09dc13e87be8ca300ac496802f018e063c1a387b90f6a1f1c10583ff072e1a0230ac6150f7912a624284830482020408d821b014e12a413b81e50b2619443158818921b1214240847b0166037448a465188521942315c47b03f210bc31545938c2610bc30844a9805624b4017801b090a120c12080810236086c0eb847b05620b1448c82cd059e027c04d80c702de063c0c4834902a60d1c25487bd0f6e1ee43da87c7045a01f406c836b072e082c2c989228953016c30a890d07fe12a4312490d846601f440087f304160364288c36b124512a623d83ff0c5a192412d846f04e614442548517072e0a5a30ac7e90fa6208406c822d00f603b4004c36b072e002208dc47b0c29029e242848308f6029c4a08081023602bc120821b0c2b06d410342c787ba0c8a057c11b100a25040578817058e07c43c28061008a01d2163c11b100a205c0d4805d014e0824242848308f60b1c05280a902de086c11e82cd0592144e13782cf1209129625284d902210b1e08d8805102e06a44a08081014e0824242848308f6086c11e8207005624b43f1807b0eca04ec06c87f7123e20ca09dc22900ba11ec0568923098a0b3c25182c509de09bc0ee411b9282029c104847b0426209c03e8227023605bc0c7818d03121f2c3f187f70eca016c06c80ad098a128c2778513102e04ec4918671059e09bc162413b81b2)) (q (ReplayFast.packedGroup 6 0x212c1f8885490930fcc49a884892c70cbc1904935818e03141f5843a8b7f1b240c2806912ba07cc49a816f12c608d42b8c0590b7e14d427981dd001a00142b845bf80b212dc26d85be92f70dac3b244a7894e07824b1c935031a06140b780b900b211ec3c587ed01aa01b425884b50ac2154426984e50222045407383ab12c525a623d82b50d65258e0a78153033925862498826925b05bc05c805908f604440cd80e7125924d636481f312691b2608d818d0f820314364495386c60d9c3e389070f8924d60c2818d00b209c43c587ed01aa01b425884b30ac2158c26084d3097608a43b0492d82a6053a3b0c18d030a1fb406a816f00b21d843d780e902260e4441b8907107201fc3cec36301591d860c681850fda03540b780c70172016423d816301e21e5c0a7807902a602b41b1836712ee20e227dc53509f51bd637a87e28e1f0d1c40046f58522209a36ec93501591abe26180ac8d53035406787e70f3a1e4234bc0eb01d21f4408d87ba8c8b02142184507893612f20a6c0ed022104de03e81fa8253049c2ac864500d2258c094814d026e258422f828b08f215542b4850704a211ec36e88f90d2d053608d8083090a11542248483030a058449f89688253258c09385590c8a01a44968129029a04dc14586af0fca1fec3b0847b0ffe199c12486a90dba1a5c2aa828f0ad2254a0a6c12712c624b43f280830c8a156423d8185029a05843fe81a30d5e1ffc3c786668d5f09dc0f987f88253049c4b0808308f606140a6864503461c3c37a81290d5d24b6093855912f6073408d8455089200ac0d7892d051125ee041848508f60064029804f029e05440c2816c92d30a24218821e92c707d432249618d5e15640938069026e0a2c322847b0e1e1bd4094c2b5025110c623d8960825307d4094413782361154224813708620a0a28bc4390fed10ce2b4851685a7016406a81730336044441884e4824f049c3d2812f0fa9049e3ea813301f61f3406c85590faa0a2c1378645024e04d43da82d30eda016c21981f309a61f442b0827709c61f5c1688707074e067a4b0c1b50476081a364c11b0d9111d623a895b88fe15542b485668e930c2c1ec46e9803201140b6814e8d93031c249866988721f2a2acc55908f61bbc1d686e88ab319a42ac86ce8d53119c23a4189831224b40b0802b003224fc0e646698cd21b22352c6a9075a1a92334c46f08be11d42aa85690a2e19a2364c759075a1d222acc3ad0d91155e2ac855692af1f5c08d87c092ab1efc08d87d48c8b19241d686449283118c12c82689263081c40d466f88f624c2333c47b0cce0ad433749318dba0ae415a86b69233243448bc3dd086923e612c8266905720e41b2883e8fcb020c23d8205040600ac06288ec8f3b06140b0411b8316046a0b1c08308f6058a3c5c08308f600d401b87970f5e058e0788163029d19a612d82b9052d1836122824f86e210e2066c24f014e03344aa451588be096428a40e18fa60ffc3ee40cd849e0024066880903de07cc3fe87770b2e02cc0708916849f033424284550892120423d8245049e0b3416482df0c1a0a14334880903e6047c3bb478791f21db2334c24f08921154122847b059a033430682850236183c21c837506e221341cb87de8c1b091421b83eb08720dc4428424f848a03340ea8485090211ec063816f031a063c0c4843b02ca0b7c2ca83f3058a09bc334882b0c1a0d9c123824f0f7e1f541c880ed12cd19a633583ad0cd11a261138229100d194602d881f0ca206044a0459386ce0d8c4b4427988f6063c13c82cc8b0b07d43fc4505848a10e2218c0f112590336066843100ed13e627c85050f0e05543c5450582ba055c3d244f98f4e1f340ad878c8253118c09440cd819a10c6122847b08620914270c0c70871127e1af843888630b3414582c887631fcc0b987c68253096428240cd819a04a41d8868085a7255c3da81710f6d07660b787e902e205cc3e9811b0f7904a621280a6819b029c114805d03aa049c0ec82d303e6033409881290ed61dd43b4807d035a03a408884d90a8e13e421881fd12c62582066c2d303e607bc05381d703aa033409a87750d12127a219c11101da03a43d2443180ba131c27880ad0866078a066c0cd12ba03642cb87e485a7255405341d9814e08a40eb8451089211ec13782c5059e0b4c0ec85930c26161421883f512b6036448383ff0fe5076623d826f058a0b4c48c81d503de07cc0ec879d09c21dd42cb87fa89c308a402e807d084a10b40fe80ad09c213da27ac56109e91e76069895d01b21e3449887e48f1f1e743c787928d130d941b4811c893f0174053822d00fa02b4261849f09ee06b4228844903fa0ffc3bf811d120e0f7c1fa868892f32084483881e8947017411680ad098a128c2778429121904ee042823d08f6080c1038209034e04ea4bbc34312be0d2401a808c92eb017433881e107be207a4b9c55109dd25c608887bc92cb035c069876692c3035c4ad83ff0efd25562128612927707bc0f987708f3b084410687fa8937154425a411d8efe241c3be40ff80ba07cc4aa4077814e08b4004847b12d6258403b849b031e046c13c80ff0fa20b143f382cf02e2049408e87730f5601640aa893a8937002403b89610f76060424d407788f601dc03d807d0fa2201c0c6879c92c303644b287e68937) (ReplayFast.packedGroup 6 0x42c08b8073048e07cc1804247831e124c123430186d605bc02c807b031e06441ef849307ba031c06280bf017211ec41b881b040e00bc19641178002063c03484930fad042e1b5806902de01f408587d1035a07cc25f410b86d6035c0b7805900f602b4262855109de149c26185630a5a13dc26e84c10ac212e40008187031e031c05c810b120e0d0c1a3834905c2045c177882f0602139c215879b02ae25da273c07b101a1e4401d8157011910ae03d805907be2434190806b065e24dc3cc430180b21f9c3f887ef02b30f7c4b141178002063c249883a821701ec1b5816f08f6042c249880b048e1d8c41c839707fe1bbc0fe833d067e0a4c2478158821711ec3f687f305220ffc1cb86ee80030004034816f018a02e402c847b0f6a1eec03d810b12a6045c3de8207005e06c43dc81f10a521f2c11b830101ae0642180c0c7017e0f741ef832d0f89064627f81de822f000406380c50cd200043dd822f12a6042c03487b500f61d7c0b780c500b211ec08b87c7072e0ffc377848f09260a4c3e0891f0f6e035405684c30ac6137427b852d03fa0cf419f81598836003c17482eb0aca05640a04117818e02e402c890706860d1c3e2834905c20bbc1ef87c300760cbc19085230ac21484180410b818a02e423d81a7035a081c3de400188aa1124085819100020ac414481f309ce03b41388235018e031405c805908f610ac148811703c207741ee81a70876081c4b0411782de13cc29a84db022e0eac1d686ca89cf01a406380c5092610e43f1442b88f610ac3594001832207cc000819109ce14a441f44e780d21f5c03d824702de0dac25f44d387fe206a25fc23700b2035c05684c50aa213bc21481de8003031408580010322247c0f980690f9a01ec0b780c7018a035c28b836b0276128c3f444b58aa2135c0a6442b88f60eb435842c5856e25a20c8c0c5018e06444be41eb88f61ad415c86da833b0eb436c419180021f9c062810b123e01ce249880a800306440ce80010326042c06380c50b2a10e403b400181aa016416284e509ce15442a384b509de131c28081eb03e600d40028001006603540b780c7018a016411484bf015a077c0a9842b087201ca162c0d502de01640cd8153058a134c26c85610a8e12c427e84c709e207cc03680330002001401a84bf82de031c05980c5017208a412980ad03be0824215809b08721e82162c16f01aa067c240847b097e09bc162848503260b7c03480590d2e0eac08980e9025e1e9234bc16f01da0eac08945bf80b207c401c806c8a53031c0628438833b11ec167819d04de0b140c84247818a02e423d81a7035a24c20c8c193021601a40c8419d81aa01a40b78059033a12fc3e8807b029a134c26c85610a8e12c42638593015a091c3fc803903ea01b2123c0d5016602e402c824700da00cc01a87910136084c344419d833a12fe06a816f03e608a42b843f380b207ae0f9806c833b12140c9806902d2054c0b780590fa201ec076814d09ae154426f8141072e2044417881280d305bc06380c5017211ec0c681850b7e1b240f5806910161f9c42488070fca081c104802b005e053c1a38153102201fc16889350d52066c16984e70d2e151c3d584bf02c6022c3c84069818e031432281150ec201a208ac07d00f201fc3c98821105e208a034c645030a06340b7805900d2206c3f480d5033a0454056419d8c8a031c06282390872209a08ac6c9030a19143f480d5031a206c0f584c1098a15842a884e309ae0b444964069822a07ac364818d02de016403480030f16044411888fe80d304540f586c9031a05bc06380c5017e02e402c847b00d2053c015802d01ce0d1c08884d90a8e131c29480ad046208cc0f48839107e0f741f987a9106d045606787fa80d30614034895d044e054c0b78059015a04541068982822b07ac364818502de016426084c50ac2154427184d70222045407487a7075606723d3c78d02c61e9a3fdc1390252061406380c501aa1fd43c6882f0ff61fca4c1c0cf03d61b240c6816f018e02fc02c808b097a12ec2a8856309ae130c08a80ad072208c41198837107e0fcc195498187e610ea0f5c5bf030a06340b780c7018a02e402c847b03d61aa440587e70b26212440387e5040e082401781b1068e1fe4408807f05a208ac0fa8922909316fc2c9818d10161aa409c812902de031c062805900fa08c405684c50aa2149c424881107fe25f621c8816926b00d401b879102c61eaa424c5bf0b261b2406380b900b2241c1a3880f05c20bbc1c8831f065e20320f5c0c7018a07ac3b0c36b08721d920f5c6450d9206340f585230a4e14a42b085510a8e12e426284d91092206c3b08233107e24d441e484983d6149c2a884c50c8a06140b7805912fa1fa406a8849104a01fc49a80ad12ff08e4413497d83d6149c2a884c5027204a40c2816f018e031402c807d046202b406a88490ff70ffc28b42c78c8a152c3fd41eb83d621220f6c0c7018a02fc05c8839120e0d1c41b802f05c20e4416381ec909319141378185031a05bc06380c5017e02e402c847b03ce00ac017814f068e054c3f988391042035403e8231015a13042b084e3056e066a0f5c64504de1b2409c8129018a02fc02c884907fe07ac41283dd07e21ea440f454b818a02fc2a5484984de1b2406280bf00b207ac1ee87a91092))) (q (q (ReplayFast.packedGroup 6 0x204c41d81ad07be0b3413781e280730ebc0a6800702fa01ec14884930072033c0854039902e06b41188907010e25ec02c80ad0982130c2b08563096213dc0fd852f041a0bbc3d083550689001e1d78039000e1914004881a800f0ebc01c8279029a021c4bd817d00f608dc09e80c9044a08f41a382e910160bbc1ef80d703e6001c41a413d846e0ebc01c8279029a035c116808708f6081c017834506920d1c1b6820304121124483845107ea25ec0be807b00b202b4260856109720bac3cf8099084a10a4379813d0c0d09e6053883e846f00e40a68907075e25ec0be807b00b2209c403881b046e0b1c06b892104f10b1e1d78827100e08dc0a6808701920d1c17784f084f3135c000847b059a09bc32887bd04f2206201cc14d010e0ebc4bd817d00f601642428483007203241128343068e0d24017801d05c20bbc30a8645058e207401d832f01ae123c05680890982087c2b084b90a42023c181878f078a074230ac0390192089406b83af029a241c043834705de25ec0be807b00b202b426085610962124c297c059102e212c42181f300760cbc0384039875e035c01c83278c8a258201cc3af0562045c0a6897b02fa01ec02c80ad0982158425c849300710bae01a808e8073021c03d847b104e080c1038209005e06c41a28805069214bc01c808f0f4105361cb83af12f605f403d884f029a0bac41083271072090406b8626864f0e5c1d784a485d705341d78397109e08f42498838829b0ebc1cb884f12f605f403d800100b211ec17588210466124c41c82cd04de035c05684c50aa2135c277814d0c290bae1d78397109e25ec0be807b01ae0bac19346279022128e0f984a28c2b08cc000847b1022124c41c82cd04de1852193c05908f6021421882071022008c01781a7036208dc40081f103220f7419389508c2b01640f9867085d702f41d78397109e25ec0be807b00b211ec2188207102206c411b8801015a07c401c89270981053613e814d05d514a61ee8436875f1854294823f0486089406480bb072e05f403d8627120e0d0c1a8834705c213c406b8059086a0f7433483af101d19a602c836712420c8602c852709de0c84197880d035a07cc0ef44f1872e05f403d8059091e25e4403881d019e00d41b381f309e1189e11f8243044a032402c88211022035c1d7c1f3035a10d41ee83af032118562948243044a032405d8397109a241c1a382ef122e1852278c32f09e202b230ac17d00f6204c423884103e6035c1b38007865e001a2cac1f30321152e48b81908a3711ec04282070046146a294c24f0a51146e242848308f602141018207019606c428d45298a460e5c426452386ea10e228dc0df0445146623d8085047e081c0178375068d145e11284388a030dc427fc23f087113c6262849b00e1139e1c887ca896b124c08544a58926213a1b5c83b0f2e0e5c1b5448f8f26208c1cb882f104110b61c886e48003035c000430192c2206a175c3970f8d0a4e0b7829285d320dc483839710710b1e1cb89788527206c119883e849b0e440f6420f86920d0a0f6c0590225064e09480e181c21f8a0c3c3ff067d05be118897e80df1f6401d832f00dd01a613781e68003031c06284390001001e02c80068003000432280090472064c034816502de031c05c805903da083c3f187f70dea061c3e580ed0eca02b426184c50ac6154426e8527028a0e5c4278907068e212c17082ef07220c7c1978842841f01640348001032600243228239092607b6322816502de1fb43eb8763107e206c0c380730f8202b407684c30ac6137427b852d03da0ffc1cb833f05d2050419e8011028a0bac1d1848f03fa0a4c107856483db05bc03980ad098a1544293883903da241c1378837048f0e444b341938002191406380c5017212142408483032610e400482db0472093412382d104a220fc40d8829107a0b1c01781af068e086c41c83ff0c250b1e00080690fae19140b2816f018a02fc02c81e903ce0fc4137827b106e1f041b484a4848f000406380c508720024240848503260b6c1268645047201a4241847b048e0b1c3f188270602086c0d780010c8a01a437a87e302de031405f805903ce20cc137827b05761f2c25a8518858f01a4000864502ca05bc06380c5017e02e402c842d124607d427381e7058e19bc01781af07fe1c3a273c069000219140b2816f00b210b405684c70a8e146c260856109c609bc15d8425024e1c1c09e819a848f01a4000864502ca05bc02c87d7107e10b405682471245093606380c50872093412584e70fd620fa273c24b049a11ec313824b049a031c062843900d2000432287eb0de9091e0fa84c50ffe091c2a8854b0f82135c137814c897f24944258361109d10ae26080ac86d720bc41c430185a20a4433042478ffe20a413d854a8473089c115881a8003031c06284390001063e0b287d3035a064209fc36306ce1852039c36306ce20e44838836800300040c78073022f045c11b82391015045e40b8235107d01ce06b8001030e063c034816f018a02e402c847b00e6205c3f187f7107e1d9403d80ad098215842588117104e081c0d885bf1009045e03487e300f605bc02c8765015a130c2b184f709ba031c05980b9052206b40fd8209123a04fc0a18003072e213c1a18349126e042e3d0882f10a501ce06b8001031e) (ReplayFast.packedGroup 6 0x244b581f30071028602a800d06be141202ac00d00aa25ea039c2d10db5015600680550486127a02ac00d00e600342c981f300aa0a4423d80070c5101de16281ea80ab00344bd800d001e0d9c1b18978801f0d7c27f400d800e003400780a7001201dc01c4053920e0fd201cc4250c91004602c81f30a49003e0068245000211ec166800f044e0044127826f00f6204c13e814d0f9212d40768179048d004600782270002003423d8245059a09bc03d805903e619c42798535099205f4056400f801a0914306800108f60b3413782c9059e016441180850862075410388130412069c0f9822912090036003807b00b205f401c8645047202b4261856309ba13dc2968055046a014c006883b04f220dc483883906d60ffc0c3833d001e00441a4814103fa054c104820d0f2e037c050400d847205f403d800c80a708d402a817d00f6016401c8645047202b426185630a5a13042b084b9000e014c41d8279094e20e4043882f06da04f43cb4053846a01540be807b00b200e43228239015a130c2b184f709ba001c006c47b0522167c0a28143001a03ac0a981fb04120834105823709261ecc3d0880500a60ba211bc47b0dde109442942358072191440d896100ab05f403d80590072191411c80ad0986158c27b84dd0486015411a883b06e210ec1f5883c846b090c003807b08f60a442cf814502860034075815303f60824106820b049e1ec43cf8803029a014c05b809a80ab090c322882306e210ec1f58824807305f4003807b00b200e408b80ad0982130c26285610ac6154425884dd09ee14b42778055046a08dc41d8837101609e448381f3107224340c383dd05ca23dc41a4237800e134c08b817d00f611ec14886ef028a00340fd820d12be08dc4b78816846f05f403d80070522051400183f2846b01540be807b00b200e408b8007000208d441d883709e2202c40d8067120e146c0f98839016a0cac05684c30ac614b41ee8237032108d601c82eb00aa05f403d80590072045c00381f3060208d416380c101920f74214832b10950c0601c8960858f021405684c10ac213f423d83af032209bc0d382c5040a08241294235810a11ec181405582fa01ec02c8039022e02b4262855109de130c2b184f709ba13042b084b1000e0c4c11a82c700aa0a44405827903e60f7c4864055889211441fa800700f611ec377859f028a050c376800d01d6054c21781fb0f6614bc104820d00aa1e84174c0df01350b1e224803908a20c4c1fa800705d200e41758007007208d4224845106260fd40be807b00b2045c05684c50aa213bc00081f30602145c28d80b50892114418983f5000e0b1c0038235062601ec02c80ad0986158c29684c10ac212c42978341109e0b9c3344517862611ec413897507be0ae43764301807205f408b847b017a03241808303840e185410142358892114418983f510260b1c429403982fa01ec01c84b5046a089c18185170b5a202a28bc07b00b202b4261856309ee137425a800708f60a442cf8145028600340a981fb0412083410585710a2d0c0e0be807b046a089c01c84b50b5a204a11ac17d007212d411a84ff103508d611a817d007212d411584ff12f2201c03d8059015a130c2b1852d096a001c21c8435016a056411bc37f002224ba01cc039046e089c003807b00b211ec05684c30ac6137427b830310160a442cf8145028600340a981fb0412083410585178f2225243fc4303898a1544277837100b207cc48c4237800e11ec4098521107500e6003807b00b208d41b885010a2e206c0bd80ad0606130c1978563103a13742968341046e10e401c80b50cd30cec1a4837e846b11ec4098823107608d4042823f040e080c0bd8615834e082430a4651852209c4359452183e6148203bc1f300ed185603d8059015a13142a884ef000e07cc49181dd04de0b122d6c1ad0ae3056421a430380f6201c0f98917060502be08b822d015d149606480bd08f6081c10181a704122412290c2910c51134e269849309e320ec1b7883689a712d4429836f109512d61b88377108d129e173818689471d3c1d5873c891f0e4408943af894e02b21b5c08509a616b21a1c49310a50c8629285630a590c0e02c80ad098215842588071000a0642175c493102d0ba64058279058f0f7c2128756846f05ec003807b001e0b9c0a28291007108ce2828278846302b42818112841f021c1a341e3848626020acc05907ba16520a6c2430871042e138857080732084280884c800f0ebc0a680070072042c0ac80cf00120daa0acc007075e053401c810b04f208cc043897b02fa01ec02c80ad0982158425c8009107605641b5413d841a04f2085c17d00f608dc249897b0462016405684c10ac212e4043810b10a60566106836d027b083c175403981ae0ebc0a68007007204f413c808701920d1c17782e1044a241c4bd817d00f6016405684c50aa2149c0ac81e30cd20f7c03b4159875e09e402c82e91016056441a413d810e03241a382ef05c20894483897b02fa01ec02c813d015a08de06784b4827b124c26285510a4e25ec02c884b10860cbc1d6831e8073035c00383af007209e4119814d120e25ec0be807b00b202b42628551027a078a03bc077101104f62778233010e04f41a0836d068e0b84214832083c709e4251880e827b08cc000805908f6)) (q (ReplayFast.packedGroup 6 0x904166826f00b213142a884d702220014000847b04820b3413b800712a901be002803900d3000423d8241059a09dc00387d48073035c000847b00720894034808302a200ac103868880d3001c11487d0807300e40028007025201a421380a680d300e41af8505000900e601c8005007608f4034807d00fe2082034c0070252001401c803b047a09140538059015a13042b084b102f20ffc313403b88f6020c000815101ce00ac49c81530236001402c82c9059a247c10382cf04de061c03e80ad098213142b0855109c6135c0cd81110f6d00e600282b1000e1f743e8803906be0d94119403983e6001c3ee807f000a000402c847b015a04ec26281930fa6154412284ef129a0b32002c0070002016423d80050fae255c041811b02a2035c015802d01ce00ec41c8907068e20dc064835f06ea0db401c8207052601f40c080bd015900ee003800512ae1f5c23d80830002054407380210056035c094807f0076202c322881b04720ffc13c824300de060402c8069015901be1af836103c620da034c059098a154426b8069022100ee003800512ae060400280070fae11ec041800102a203c43d780d701fe12c42b084c1045201fc02c879c800b001401d8645047201c40c18907010e001c000847b00de1f6c0a8802d068e0db4423406f810e000402c847b00de02840a880d7005a039c1a3835f06da02f408a80ac817b0164262855109ae123c3e440a1800e01643da81650fc6035c1b480ad098a154429380a1041e0b8417787d9065e0e4418f406f800e016408d81650fc6035c1b480ad0982158425880a1041e0bbc03740a1800e0db43ef407186ea053201dc005045600cc043800108f600ec0a8802d068e0db41a1403b845603ac019c907000e000402c83750a32083c01682ef11da1f643ed87d10fa600ec19780d703e601c4258856109da2462002c0070252028400286450326046c0a280a1000a19140c9847b010600040a880e7005a00ac06b811b02de02f402c8033108a1f1c410807d01da25ec05640ed80ca0164262855109ae03b4088403381420014322819308f6020c000815101ce00b401580d7023605bc05e805900fe1e7400381290c8a019402c84c50aa2135c01983ff103e25c4076c26f03ce0324192403380ca212c42a83f1065100160c180a1017a045c01980d7023609f40508117017a00cc08d845508920a2407683630fca082403f847b010600040a880e71272054c06b811b00b202b426084c50ac2154425c84b109ae04f4002893501161e4403682130b09001603f8059015a13142a884ef0982158425c8209000e04a40f9892308460b140c881e1066e00140d48271011e1ee4109878881db07ec0764033800e1f8c0c987dd0fb61f4403f8365030607cc06b80070252016405684c10ac212c401987b504e2108c1d7403383e6035c003803301de03fc3d2403380ce021400380590b7e01b43e78033007606c401882ed0fb102f60508007025202f432281930236035c0a2816f032611ec041800102a2039c08d8313097e001c094805902b201fc05684c50aa2135c12681430f95056602c88210f8e01f41c88230817b060c050811701d6020c08d80d708f600040a880e7062612fc02c81eb015a13142a884d7048e028408b80eb023607ac06b8313097e02f43f2820902b107ae224831308a20fd403f884f0f8e25441c885aa82b307cc189844908a20fd402c81eb12460f7c37982b3075d02f607580d7062612fc02c823712c203b403e81ad12a21652050c0a1029a060c05080bd05d2020c000847b02a200840168159101e0cb41f4881482b3028405e82e90106046c00080d708f605440108439047e00b411581f305d60c04196815902161f1a180c10b0f8905660d6807d06c60562175c10b0f790ba611580070fba1f4400384ff0fa606b403f80d7030604fc2b842d3872a0e4c2b240bd8142053405080bd0236060c06b822b087208fc11b827d90221f1c0f9810a846f0b9c1b0807f045611ec041800102a2039c08d8059015a130426184c50ac2158c2a884b1093a135c2778179046e091e24787ba846f11ec041800102a203c4073811b00b206b400980370f4607cc138867082f311ec041800102a203c43d680ff100d02f605080070fba053400387d103e610e411f87d3035a0d8403f822b01ae01640c1854a814311ec06480bd000208dc0a8802b06e2030c05081e907d62142050c47b019202f4000823702a200ac10380f101ce046c0c1837101420d7c02c822b02f201f405684c10ac212c4050881301fe1ec211bc007046b0dc43ef41fb88f6020c000815101ce046c003812900b201fc1b283ff100e1ef4138811109b2151c26380ad01aa033c3f481610f2503b60c1847b010600040a880e702360164413813d00fa25ec26c8547098e03b405641eb88f6020c000815101ce046c0c187cb09ce205c138896701db035406780ec8327001c0c941878f7a0b4c3f4413d80b21f2c09e881682f30d7c06480bd00b2015440387bd00fe09c4056850312e105160bf87cb0f8e050e1ff87bc827b09c408840ed8fee05843d040eb800e124c3f140a1800e000406a80cf0fea1e7c0b087de8073001c000847b0fae206c041803880ab001c000847b0fba208401cc58302a1001e06b8006801b04841444007800e003402a80a1014e) (ReplayFast.packedGroup 6 0x43b589650ece1da4115805b02fe00f4024808b0976158c261879c80930004104820d0fca1dd2019c00100aa000402680490c8a08e4240848505b6001409a807f023600044ae876b0ede016c0bf82d100661da40748363015a130426285610aa2138c26b819f0222044c13783a500ed00ce00087750eba1214241847b02c61d9c10f820d0cce19ac33083fd080200ca024c0010092015609a877880930004024804d826a1dfa024c0050236115422482890902121416d813500ee04e42ac833900fe08ac08d800d0106000423d877312ba1dac3b7827102fe0b4405684c1098a15842a884e309ae011c3b480f112da053a023c0e90221003e00787be807700043bb401b90320ffc4194011808e020c242847b0dd1003e1388808801b016c02e87ba800b003432280050022090c21b83eb0fc100160028829000a013400d40058036003c01d8131023e11542248283000a01da01dc01b01d6003e0248291001a19140008485090611ec01d805500d218a436d82490cca1ddc10d81af001d01a6000878680ab0034242848105b219140008485090611ec00781af0ee2086c10587870cc9003e000800f0efa090c032847b03ce09ec3b5878708590126006801b000219143ba81311031006e006864500ca0004242848300361de441c881b00aa09e41ff806901c601d40238049008a24a410d878f09f2170a034c01b10750156121824f1075006e240848505b60034322801b0fe6208416882910179006e0068481090a0b6c0348071064e006c148806f01c60152038c069068501be241847b008e0114494804b09f20d6c2ed85df066e1762034c00d0902121416d801b0c8a053405b80a5008a0156032807480371914039400f86ee078a006c00f001a1f5400081310ed9003e00687d70fa208ac3e680d902ea04fc000876d0fbe003c02a8011010a006a02ac05d06e210e421a823f07ba063a007c0010eda038c0f785970f9d0036006800f1052013600081310ef1003e006883900f61fb40b8800f105620a43f680d91016017411480ad0986158c27b827900021de4030883b01c6013403a881b002e006a026c22900021de424281ad07fe07f4104820d0f2e01a4495401b81c60184242848308f6165c03a801b008a088c102400f90161fb40b88481090a0b6c03d8363072e20ec280837101b2017411480ad098a1544277881b001e08a402e82511231003e40d80010ef2038c242848308f61b6c38381f90cd6165c10d400d80aa0034000804c801b003c02a845508920e5c038800d00ed003e240848505b2003c02a81310075015600784a5001e120424282db015e00ea017c085090a120c23d89430405003e0008055005e003c026c0ed0efd00be017823f09c1003e2418485005e021411f847b0406081c0d8822300aa0374011822b02f601ec00780cb06e20ddc48980a108f608fc0428207036200043b98787009a24ec29482c680ab00bc23d823f010a081c0d88203041208ac0bd807b00aa204440087f300ba07bc16880d9001e248a02ac02f047e13842418485010a08fc23d8203040e06c411181a700460824007822b02f601ec07080db01960dc41bb89131026120424282db08aa1124037828900a901be03d817b045601bc262855109de14a40ef81ef024a1ff2070c0010ee61dbc4ae893b00ba0b44491402f800200bc3bf80e101db04c441640e190420a44242848105b61fcc16880bd88f6067436d402f817a0384050802e81d71214240813105b100be000802f0f0e048403840e1872e01c40008958817b120424282db00e602be22a8449072e01c403b8125051102962428483043e05a40528291072e11ec36d866505a208343c640a58f261fa40ab82d1072e1782039c00108f61dd43b78787052201ca050c397026201c624284550892120414082d900ed01be3fa80d90f3901a6095816680ab0e5c03b403b8002124c3c240398dba023a019c491051e0b4a017c45508920a24000847b0ee61dac3bc87870ca100460708126800f00043c04005872e20b2000c005000e000423d8241059a09dc1648645090a120400882df02c224fc06681890f1d00460028069000f0014000847b0072021c003811b02a200b41a380c90075001e01c8087006602940548005000e000423d87d100aa1f4c11e82c9059a081c167826f005e00441a34055800e1f440f98039120e0cd4002812908a2112402a80a707ea252c3158611127e20bc3ef4055800a09142914039800a000423d80390106054401584af08f600e4041800102a20064015811b000a0154053806f02c224fc06681cd0f1d01be0198007025207641ff83b080ab001408d82450077247c08d8033030205dc3db4039806602940548005000e000402c847b0fa207cc01c808503aa08f4103820905920b340d385128073001c0028193048a08d421c4033800a00e406b803300e20022019c039010e000423d803302a200b41a380c906be0dd4057803a806700e44838005000e016422884490fa21f6c0f982290066029c1fa836907be063c2c8813a8073035c0028039000211ec12082cd04ee0b24322848509020154037893903460b7a037c007044e1f4a02ac0050072000423d8241059a09dc164806500b21214240806f010624e40a880e705be0694065835f014202b403e807f00a90286002800108f6)))) (q (q (q (ReplayFast.packedGroup 6 0x26c1048253059e23140328067117604dc45b8213117e06bc4a24137818202fc0e781708217019c031889f01d201940ce88ba809307a408582c70006019c032806311ae22b401980e90091042e0f482c700060354058806700c600540a9815d02aa22b444688b502e6026c1048021017e02bc146806300ce22b403288d7045200cc0f9810b0962239427a822b026e236a08dc507006502360ae808c80fb01f40d6811a811b0344046414981fa052426f418f81a2063a163c0c301620e0416442bb87aa074622b838e8007030c058838100060184439800303a10a7e0308866850f018443f41d1825e0b1a047c06300c2218201ac479044a10f2001c1e90006019c46f812f1131008e2ad847880070cbc0018023006a019414388d0806b000c197802300ca04bc14388948047018c453812f111d000e06180b100060e34011837d1139008e012801500060e3418882cd018602c403083d306fa217c03280631122225c44983910595000e1c682cd00c6000c1c881e91121000e166836700ca018c15d829f03d2224444b81810046220c1aa889b00fe015c001402383d20d24067803500ca225c02b8015004607cc114808f0072224c10483d303a10a7e06180b1053d0aee03080c301620aea166c06703d20e3444c42cb83e2163a164c06700c221ea001c0d703e608a40a2805b0962000c036428787220a1a163c06110bd023e11481a9042200e4047831b097a25cc0b442c584922502160c473023a154a15dc38110bd0ace1db840d029907be0f7886e85430fec1fc83bb07b10a7e1c0889c853b23f40af427f83e609fa0e9c3d303a5063e0ae818e82b70a74459815b11110a760ae8155110d0a6e210809906b90a662aa829391fa05620c7c18f01190a46032806110da0a3e0fa88cc850f07cc2c741fd88f607f20b6c2af02d909fe032806110d607d446541d3802a008c0e941e9818602c41c0417582ea07a213ec45708b606ea13dc2a701c509e6154848c84ef01f403d88710536218a137c2f908b9036e06d88fa842b0a9410a426d88d211ca134c41904d109ae1db814e84d30bfc0a7416384d204c40a6843f088611cc485816284d3142c2ad8163088211ca133c2af0842026410f424f81f6058a126c1610493050c2af84728373119c11c41938102021410f8193083e06e2123c1310a1509161d182388487155447e80fe848311b411cc45f08e908de0408085032508d61f1845c84670484098814e84630edc0a641b9802e009c0e941b788da09d423984ad0abd03ae11d81b501d5055e0db81b908b9017e1b082e700be0c840ab405d80ba06a408a422b831a0a6c057415182a2089e477847283f307e420242258956156a0b2c39702c903d607a8686843b046c259405b80b608c210cc20d026f06b409b4217878211c422e40a387b2107420f80a2842b0af412e80dc82db02640b64207884a1252102c415023d080e1df83bd006107f6153848c83f7096414c41f98aae150a0f6c3b70811002e48d800b02d1006600c81cc83d7014404e41e984560b4415d41e788420d6a0f1c0b7016a10e2025c04b11f505fe0bf82710221078617a82f308b9073e13782ca82e306a42df81cf02e1077616482cb055207720efc399023d077612e890281970b0406541d9842e085424641af87ba0fe20d3c0fd022612a426541898312246a0d2c209013d067e0a980fc833b00cc024c0370091064e10e848b043106462098124831f12f40c4c14901f9061e13f844f050d00e603c8038830711b428a404782e6011a0bdc17303d901b602c806c82f311841e6417180ba0772047c079011d05be03e81fc828301ec0a0408b80f2022a02fc05f064505a602e81de8227016c089411180b604420b2c07f0675023603c808c82c7118c135416188c609a20afc46304d90566231826682af01fc19f415188c20f3a0a7c4610791053623083ca824b15a4092414b8ad214ca009c551002505262a884ce828b158421541158ac204520a1c51f0a1904fe29c8536827b15342a2413b8a9a14fa09ac54d0a5504c62a6853c823b15cc08e412b8a6a13aa08dc563023504a62b184e8824f15bc23f41258ace11fa090c56d08fd047e2b5847e823b153c22340138942004a08dc49d0025045624c801281ff118c47c40f780ce23d2051c0810145027e040809e81df01940f340ed810e0d12075c06503d1039e042820681c711ec14f409d8102027204dc0810135038623d82a081bb11ec14e40bd810603da059c083029502be0418148815b020c0a740a580ce0caa000c00102390286071859680ef00043c2407580021dfa039c0010ef501c6000877480df00043b9406980021d9a02ac0010ed901360008782809312cc2b184cd01f900ee1ab837e8067035c07f401b8842086a008c0670659003e29a851c801b0b7424482d6800b00cc4168005006620a2002c005023600cc00881850272115422482830ab20034322847b01060544010802b03ce090c00d400d800a04e422a8449023600cc14185590902121416c80770672004423d8083030a0544073816100fe0034007822b03061efc08884d90a8e131c05680d30f290046019803b000a00440308049016601d2024c00500220184041848508f624e40a880f102da036c03a4033800a000401981310efe1de403f81851272057c0a981610236) (ReplayFast.packedGroup 6 0x11ca00ec41d003a0254186809e8337095c236827281870ee421180c2803f020c00f80e08333066c0cc419d82060e3a0cdc3ab074e1a820ccc6a7075a1a8a071c41b0d3d038607180e1010a063e13182650061062e231850883130e7c1cc86c0813f027c1ad417f831205fc1d5867b049619020c4c3a702fd0516205814480ff0e14222807e83070eac37f417f82fe19fc125864682ff01940b8812882f70dc41c0417588ce11cc2ad84ab004905ce214843c82e31094205803482d303ec126407f80fe0e3a0b1c6cb07361b0a0b0c3ad0d8d05760df80b0815311b4054415b838a04e6233813882ab0e841cf85ee828b105420b867880cb01943a7413b882e104c342413988f223c42aa8443052504de1cf83990e6104ce1d083990bf902761d3809c825704141c74129875a0e9c3a2411b82361d441ce860282370e641d085fe81e7115c22680f2822b04542e5839d0d4d04561cc83a10b91044e36983990d99044608886fb07361c0a088c399073e1be2085c1c50c1d03f62f083990bc503ce0f283f481b70bfc06840d9874616e206ac0d50d3a0e8c2e540d5873e0e842e340d1881a089c13540cf84ae0b02064c3ad0e81031e0fb822081870c74239855b02760f82051c0a308ed030623d8278817f0714058c25702b102be17b826e815b1044207865281570a9412e82bd01c502a623184748147095c14c409f841e0db41ae409d87561cea047c1990765023615083da811704e40fd407f81f6058203ec2b104e501ee20681ec80f311bc15b849480db0a0c033c18b01e602ca032c3ad0e85018e2a080618a9210f2019c3b700650176206870880b710944754057861a01260e583d8808f06d411d80e6808b256c23c40438826102c356403d8826058a019c413006500b623d80ad005a24cc063820f031a001201dc04501b500de07d815e8067070c0a64025884a10f200ac40b082a104c39b4013878600c2005c435019210da001c00b013e000c06180b10702018c09988a08007018c00580490006019401e8037002a0d2400981e9114a221408d808c8027005406180b107020354031806500ae004c4528355115e01fc1b08229006612c40bb8144802b035401b8063018602c40328025002a0df400988a511620c441e283d3114607c40d485bf0966253c094803b038e0694442403d80c2002c03181e910c100ee0ae808a804307cc11489148027018c047832f1155003e209843c80170124001809f0016003c010813300c2011c009803d007621f443380e9008500ee0998047002600f407480610076216c0218856807b0194030886d00762162009c015004a0c441a480e900ca018401e8013031e2192009c015004a0c441a480c30162018402b80130702219a023c13301d20194030805700b601e401e805d10fa21b4433836105ce05cc0ae80d101fa033c26584a9022a076c023405d86160172009c03d00f203a40b980d10026023202dc13301d20194030805b0076216c42b8859008701fc1b0804280b704cc030886700c221f41b0807f00ca21b4074804384520e440214021804a030c1074013897a253c4188021022602ac18a8012808705cc06c805a801f07a4007402189aa01b4357400f8092002c030809f000602a442e80c100ce08a4099829f01b205cc07480bf00c20084021817f04e2136c418800f09ca05d40cd828d02a6055405788628087018443c804305c60a1c099829f02e6019c074805710ee01f414582d507f60fe41dd80a303360274030887700f615fc13b85790aee060c2bd40a380c2001c058801502a6026c0ec80a280fb05cc074806100ae15f404e819b02220d9c438807d0d5d0306030800b0092030c060810b06d210e4440410b8016012404f800302660a7c1688067045203640b980e900c2015c43c887705c6010c08586af00fa21c4067811180c200840a981550456218a085c2510ae9033e07481888153012400580670452027c099829f01b205cc00180e900ae01e401e815d06ce062204ec4e509c620c40a2806d8632044a033c06500c221b202ec0c301620df2005c1e900920cbc0018037013e04cc032805d01aa002c46c88d500ce01b40e9829080cf03a4033400b80ae05cc06a80e9006607cc11484b1093612a44a3817b063a0c64005406780ce12c202ec32f006e03a40328057118622f4464809d111601e406781d3117206a402e85bf062a087204ec09d03a622e204ec065117a00dc02b81f1035202741aa88c700fe0b9c10e803280bb06a40f88079019e16fc25884a9128e01740898317015205a2033c4a900cd027e030809f03d221ca009c03d00f203a40b9808d01a212f425c8831002605140ed81108077030c058803a813f035c085409d8162009400a8311013e02741e2820909a204ac0e3410b8006042c024832f00ca04dc01988d0826f000c01b810b00da04dc0e9827e826f042c00180650066234a085c4b109520124001806303d222a4074806783020e44089404980ce01240f488de813b02c400a819f0139012609980488117084404540498006019c0318049113e03a403288bb058e02fc0108033045212c427a84a902fe23040858153026e22240ad822b015e22fc1468218826f000c163804900ce042c0a98063113e03a403288bb006612c4254817f118212dc17d8947045207cc06b80b1002a)) (q (ReplayFast.packedGroup 6 0x9f60b6820104f908fe231823e812b102c04a420b890a082a121c3bd048506961c381a4823b118c08e40d788c2047a010c0d70041018e205806283db104c20586d6835f08840d781ec80ff11e42aa88fd0a760edc03f81e8854317dc1d58600852f0a5c2f7429f856a016a14bc39d07461cc20aac155052e0e8c39a429b820a036a064c6d30742175204ec09d0191067622b819d04050a660518694852b0a5414c40d981b218f41d085b68533173c1cf85d2852f055430040f9855e03e214ac3a3073a1b02149c40b082e19ca121c30704850a46075821a85130c24144428d816a07aa144c3bb061e0982143c39d07461cba142c10b0c3509860b681d280db097415e806d015502e613080b88507105408c422788f2156c2558555044e117c209812503e21c841cc871c850310940a0422788f2156c2558227004a1c8a13fc71b075a1c5213cc067051109de1d0823884eb17341ce86ba84e709cc1d183a10e2109ce2f4839f0bcd089e209840b0e45033e05881bd04d501fe17e807f019d0886157822081d3115c22d80e88317095c0c542198432089a0c0c2190301004e10c801283a708640e942038432080a070c21901c1032e10c80ca831f08640c74031843200c20b6c21911cd039610c809902da0a6c0f680e502d508862108099044108962398225028109c620c811884df102c0dc426d883e23ca0dbc257036d09ae15780990842088a134c41d06160aea12dc5f9075a17d2117c2a701b9089e473838e8417120c322821e835b11cc2aa85410416101204ac469012903661cf80d882df06b4117816e843b0ed413440e981d20fd20c8c461032108161168510836f11b412641a788161a920c5c40b0315034e37083a10bb100e6069803880bb0174385415982b2192a0c0c101020e00c2048c4730ab604d4198402b855a0242014c93f00550036145800c803f00a400f40e1855203820b9c2ab0445049e2318126803f005c00f416788be118c35541658742023a0a4c3a1023d050620a843c825707940dd410d882e047a030c413084a01840f440e983c2240202cc36302c9008602c802081b70abc0b340cd87460812020c41f07b1000e0bf8041075a03a423c855311d215542a0874f089a113c15480cd000611942258207084a0ac406e81f7040205cc3a5804901c20c2409540418d46113c07487390552036c23284730aaa154c47e854100820ac406e810d0cfa0574321410d83ee1d0c2128173080e1d0411587288083036c12b8465021a0104051410d84ae0932020c4650a1e09d40c08153008103a606d8465021a1b9c07484790aaa23f407f86a281d3054c35182b904b606dc16281810083010407481a6821b043423c855b09561bc4087c425081610f2086c0db02a6096c15c8479036e1554087810d075a23f421986a7044e087407f814100820522132c2fd066a07b206dc47104ca1b4c06d865d029a1a3a06dc46508e2099436986bd04d6108436a80db0d8509ae23882af04ca1b4c23c855b02621b52132c4790ab612ac238844904ca107c4798497047a1b0c20a843d084a1b52132c4710cba092c311426383ea0cca12cc45908960a020abc15701cd08d61f3823484a7107c1504247854e0a8c0c680dc810b1074185808681030204042848709120882041c085010609741514243883a0f520e8c30b03a2077211fc40f074604920acc40d02b106d623e81b481fb03f41d0839d0e0508f60d1810502d908ee23d86ee83530e7c1d185dc826f04dc0d4874e8093107c187804884630efc0e481dc826704cc300839d0e9d08ae20f830b0132027c08281da84530e8409242118a7605e6149844302f105462098150841b104c09c41c78386071a04ac3b9084602520f7c20d052906d60e181388357107418583d48343107c1eb415b82b607bc434415b83e607d446740f1847e039a052c36f0149015607880b2805b00b402a40ef836a08ec077401186e60bc400840cf88c6033a0a6c41702b500360d082c3001904c62098425026104f614581a3001904c61db8131027a08440a6404588be0e8c022406380c6100a0c2c40b082a18fa072c185010603940d5422788d60b1210ec259052d086600183ab074e16a208ec8fd04b201fc08e421182e606f4106c1f7043507ee20f81d107b1000e00185a683f3156c25581f1882600920f6c09903cd05ce206817280af108402b41e9881a09aa0eec41d0e91051e20f814682330e6c08f40bb84a21892048c0910445021e040808706b502e608c8284803f0aa40418085017202ec0ee801e828f0efc0e483d681c300c40a380e0805700ac03441db86120e1c1c741d583aa1bac1cd86e083ab0e641cf86de819b020c042890280570754066820d00e10066015801881db03b41de82ef07b1076611e80e682471cfc1d5875081f3051c07c812302cd074e238845d04be098401841cf873e0eca0e3c24308f1032e15f80ca838b0edc13441af83ee0cd420440618a7601820d4c39b0e69004e1e08012834b0c141c74023829a04c401140cf88da033a064c0c90e95067e31e839b0c8d042e0e1810a83070e9c0c14173876e10120acc1c302b104ee205813a82b302c41238230815f0dd4057820e818711ac061414385fa0a8203cc42500f1038e0b9822504d902b605680e30cad049e093814302b2110423a409583f2) (ReplayFast.packedGroup 6 0xaac10d805d00d5002e005814500b60fe40dc8155084a238a03cc3d708a2123202ec05d08960fe40d0406b87f202340a380e680bb107c15282bd04ba0a440b9405b8516000e001805d011e06e2015c41f055a11ec479808101860c24187804b0402086a001c00308da117c2398555031200aa025c18f02da00c41c680f880570614092402188160242001c02100460ab4035825708da11cc2aa855b0aa6052c255850f00f2107c01580ed015a09b404080c300fa000c044804b015208e402d81368097102c1164003804201ac0118079083e03b423684730aa6143c01580ad04ae09b404080c300fa107c011826d034600ac04080c300960ab410d804702b60f441fc838b0536000c0ab845d018a03d2061c041021207ea03ec26d0102107c0158309061e0dec0c7807d01860f441fc845d07ca08d40a9837901960382061c081031e0684101810301f101e623684730aae030c22f814501a601e433a83990471022620a839f0111034e33f81190ced02b6228800500820ac4025893b033502a601286e281231054371406b88da1a94239855b0956043a02ec40b00b90086056841f00460aac046821b01de0bf41bd815d08f2156c09a806b0042034c35c402180d611e42ad8135015a107c01182ab011a086c07782fd06f600840ae80910152034e19981f503e62332048c09108161c4a048c4790aaa23f4058855b026a107c04682fd04c501ae23c8555029602b420f802305560574048829500d5024620a8021012202a613980a8812302b4010841f011a11e42aa855b026a23f417e815d04c602c2010c15d004602b415580d500421a3423c85550296107c035c41501110086056841f00460aac046821b01de0bf41bd80d308da11cc2ae813f0ab604d406a815d0286166434c809107660ccc0bb836700d600841474143815a11b406a815d0046105420f84730aaa052c15580898446086c044803b01de0d3c0a1815a81a711b423980d502ba02b401182ab0d3a15540a5841f01a6088c10d8089007603bc1a7815b05fa094a0aec0ad02ba058c1048023059e11e40c6855b0aba18842c685b10b1612ac09f81cf028206540cb8204831b057406c81850151058e2dc86230c7a11b42398555047e19320aec0ad0412008c167861d0b0e16242d786170c3211e4236855d027e073c0ca8197040a0892061c46d04920572056c0c3028a02b423c855511fa058c0df818d037106fe2e0865d0cee0e8c054418d852a11b40c64163837e057414a8126815b02b406a81b881a7105434e40c382c603640dc409b88e6155c11c827303ae0a5c04d80c301a5075e22f83a3050608942fd84230bf9072e0c6867682e709e413d40e782e60a3407341bb882e1054331419f88160b02059c247016506260c4819e835306a42ff839b0be106a61d1839d0e65067607d804e831b0aec11c839f0b7906261cc839f0c75058e20b84150c150156481805501bb03740c6890281ef029407b83ed03c1037e042830b0339034e393839d0bd5013e02781d081370a1c2f6404f810a0c2c20e81db013e013c10c8231013602dc06f820f070502ee0d480d28027085c00981d280bb1054362402380ba008c05d86b682a7051c0e4820107de06ea0a4c42500c5033e21081308047008c13780cf00ba11e423e845f029205fa089c11307420e642e84107810a07440ee8101020e080a0a4c0850616155447e8557046208ac06b818101f60ef40ee81bd02be0522011c17f04de033c02e80228227174c1ce86ca804711f4011847d08ce075c08940d7839607ea067c05d04de023e0c4816280bb01740bf407f88e6155c06b405d819e0174352807f04ae11b412682bf014501fe02e807f02a61a940f7846d08e6157409f81330482104c047875a83df11b4239855511fa18140b2c0c90b75054e352870d08da11cc2aa88fd019218ba067c153019e017403f847d08da11cc2ae813f082a17bc047873482a7033c02e846d08e6157409f807f02a617bc0b2873482a7017403f82a107460902067c07f00ba11b42f286fd082a091203fc05d08da11cc2aa88fd019e054c02e8299083e11b423985550866155c15786a5014606f40f7822f082a117c08c823b00fd0a6602e8137002a0902117c735045b0eac395415380ba1c04385805d0b4a168c0a9846d08e6156c2ae84ab027e08b411786fc84fb074418582310397072c10c422f80ba11b4239855511fa033e06786a4845b073c0a08177075208b449e41d788e615542a0853b076e034415482b280f30e7c11c405d80ba11b4239855311d201e2022c40f008903f601d8222817f0fe40a3407f883e125c479405d80ba03f40eb405b8572016a02ec05d08da11cc082807f017e07440de8298817f102c37d855708be0464381407f820a01fc0e881bd01461a4c1d2869080ff11b420581110471017623684730aaa150447e853b00fe1bdc384805d076e07a415981c505fa06f437d81af017d01fe03f846d081608e41cc870480ff11b4206807f04720e6434941d78816090203ec16d08b609f410081d700fa08ba160c4130c9d03260e180b0804711e42ab845f029206e406480230c460aec2d84023876e10340e18022857f06f407d81d082130424081820285770e840dc40bf8d2a02fc33642b781aa049215ac32f10e90aa60de82fd035d05262e281490d1d))) (q (q (ReplayFast.packedGroup 6 0x10c07d8115036e044a017c015005e00140cc402f88ce1744365865b082e09da00ac01500331cec1d5874a802f03ec0154009805e005c017847d001205d43524009805e002401b827e801300bc03183c508fa00240718725000a0062004c4790ab612ac00440198002006200bc017052606e200bc03904fe00bc22f84790aaa23f40928081008603ec00b8068807300bc23c8555032200bc23c855b095607c43528037836a00e2016c3f9005900860d380ff004100d602c8198806300041fc401f80d6096a00ec8fd01fe0ada00cc0350d15005e0de8106800b095c23680a3037a000c0b481d08003000423d83bb08e2097422e817f010601240e4801e8003018c1dd84790aaa23f403681bd000a00040af80fb009e11e42aa88fd037a03fc0dd80768003018c23c855511fa0eec03681bd01fe001400080850b421674022858080030eec03681c9000a06f403184790aaa23f4024801d000211e42aa88fd01fe02ec0108126800b006415783bb00da072403184790aaa23f40de8471002e012400e82af083e0eec018893f043e082c002851900a500c601d804d07a6019a00ec3bb08e20a2403c845c80330224042806308f2155447e83bb00da06f4044830b121e006403c801d006200dc0f2830b083a11c4487809f01260eec0d5838f08a601f41c180f702f603ca044c06308f2155447e83bb00da06f407f81bb03aa049a03cc45b04aa093c1c740778176049a03ac8dd056a2382039c3a702c101c6001801d01be01b2037c747074a1d6a003c0fb000d009e013819880d3057c0d3406180c200c2031c1710d4901860d981b101662422006c28b0019009e4a0802680b303fc013405781f6010a028c40d0371011e29d81c302f1010e042827c807f02140314039807218c431b840f02ea18e201cc0390c72010c115803e8087182420b86390c6a06e41cc8632807f16d423c855708be18dc205811f073a18ca01cc27f0c7211e42ad84ab03e218da01ac27f007200fc35c86bf08f2155c01a403f84fe00fc35f83f908f20eec2aa855711fa01e42cd846302be03ec13e865904ea043201fc61f0456092c32c40398b36018c35c803f082a00e201fc39f0d7900e60dc86be806b118c14186ba804f1bac1d686e6802f009c00b8193039900be01a871e804b1094012402d83560c2c0428050800f0abc04c8007044100a620981b8804b0edc030400988fa0092003c16b03ee022a000c45100ae107c00083d5000e0d5c0464007890a001c47d80b5005e087a003c00700520012000c47b04560d2420f82090012011c02181c907a6084c0ec80f103ce0d7408b8335120e0284000891300e600b4034807706d200fc0be80388087121422a84510892114c20f808901fa010c111400786a2001a021c357000d0026242801b090a107c10f83d304560d24104808d105e02840028073005a01c403a860d00120b9402c80a700de14c41ff8042811b00ec003408987b2120c22e4081881610543894035875a00d203fc1bd001500d638b840b084a00d438c407d815e014a03cc1bd00db0774001401f8402007a033c067020a035a035c3a700b9019e20f83bf03920f62024c457009205b2008c011014a24441ac406380c60efc0d5406384860604134400d857a0034238806c80c30184132806280cb0a1408581c10ca9017e011805b802a016c11e817e80b7002c0de820d001606f402d8478802b0054011404389f605ba00ac47900be0054155855b019e010a02fc4790aaa23f41e286a500be0194064841303720e8432640658daa07b415d405f8bae1a9423c855511fa059200ac3c5027611e42ad84ab004a005423c855511fa1a9432f80c90c25005623c85550a76053435283b70566119c212801480bb0eac2f940438086002c0de820c8087010c346846d001606f4239805b8aaa14ec025c2b30d49010e02180d500b6012c0aa405b883204e41a583c702920552025c46701a1010e20c81b88067117c03f843f046500ae15780e4803f0f0c02d4015882206b2005c01f0006027400a84790aaa14ec005802b0066070c020c2b300b9002e00a84790ab612ac01284790ab604d42aa814b0a760194005822680671cc4019863a805711e42ad84ab004a18fa00fc00308f2156c25586a500860092005c419043a0e7c17f81c5074e0eac1a6805f0661000e005817f083e000c15780fd06f6125c003826c8007000c00f817f046e00ac1dd804900820c2420f837b009612141c581d2809708dc23880fd0436011c11181eb000e02dc0f180e903a500ae1dd80410612012423d806b0055007e0058067092e007c20f82af07f201e200fc00b00ce119c2398555003e117c0a28125026e044414f81d4803f05fc00f80c3061e0c2405f804a80cf119c04d8067081608ba033c4790ab612ac20a81b90746038c21e84250c0d01761d6872a80a3115c084838e801b085405580eb001900ae02d8288801b019c0c3400b8006002c2388051055a05fc20f821b0056011c145800d020a068c05c868701b50146001800b0776017420f82ab0436088c020819303d60144184806b008e11c405b81e312020fd2035c47b0402098202ec145037211e40aa80d90ab61094233824b095605040e5405b84be04aa005c00300160ab40bf841f043600ac14583f9008e06840a381d904b1002e001800b083e) (ReplayFast.packedGroup 5 0x11e42aa88fd0aae117c1158005000606f406081df00690026004840b03061c2a004c2510011002e00181bd0041001e23c855b09560014087800700dd002600483a7000900260b8864c800f117c00384790aae09c40024007800a11e42aa853b000e002c0de8040800f11e42aa8019000e0bf40238013078a067c0194007800e006423c855502fe00241358267037a07fc00b829c801305fc00382a700be020c00c84790aaa108400481bd053a03ec0d2838f013e0e2404b8060801305fc210800708f60a9c02f825d01060f14111801b012e08040b68025025a06040048217025e0044018401382fe006423e8139037a004c13581328027017c23c85550a8211f41db817f003204e40de853b03d20bf40d78421000e07f412e82a7010611ec00483c5004e00a41ad8097005608040b68219025a04040978013014a00c61fb80748057085424b402988420cd41a980c700f5009e0bf82a708420d6419a807b03ee015415180dd017a0e3a003c029003211e42aa88fd004e03fc0e1843302fe001c23e802b08f2155429d814f05fa00642a98467023900ae002839d076e16ea013c0190056070c0bf84790aaa009c01880510c5900c6002839d0b6500ae1068018804f10841578099004e069404f82fd044606f4108402781320abc21080fb053a06f41114025810e086200cc47903f21a9200ac031007d001e07f8941037a001a007c00f037a119c239855511fa00140cc80b100e5003e017802300b60272002c005001e1c1c1288648801f102c0ba8122800b048c00a800f000a183c0a6861a800b048c00a8005004a1922007c123002a016c23380050012003c01286a50032070c01e821502a203ec0ff82fd05fe00ac398402588f2155429d82b3004a01fa00cc6a5038e1bba007c4790aaa14ec1e280650566003c0254015803205fc09184790ab612ac002822b002a043c3984015824611e42ad84ab0502128a002c0150c8e00141288702800b00140bf400f8d0205343a94005802a048c23c855b0956155447e855702ce17e4066872d0072124c002802701f6010c007874a800b00542fc8167000a048c23c8557019a1cb421082ab0ab608543a781f7012a04c401b403988f2154c4748467040e1d3a01bc74d00021d2a017c1070015005609184790aaa059c02e82290756102c39e4005800a00543aa86d10d5605643ac4015800a0054341824b0c95005600280150e6610540d48167024212ac1408758802b015c002811b0da21aac0c58758800b0014017801508ce00dc02180fb0472102c0cc81b70d9d00de00581bd0472105434d80a30d8100160178015006e03540028294806f)) (q (ReplayFast.packedGroup 2 0x4a4003800f00020014003800300e206f4004802d08f2155447e80350aae117c01081de8013000c004800e8007003c001800d003e11e42aa88fd000e00bc0de80350576002c0ce80688013000c15e813c8007008c003849702fe00240088015083e000c0de84790aaa117c00e812503fa02ea008c41f092e) (ReplayFast.packedGroup 0 0xa)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17976 : (runProg 6 (evenMask 217) (s17976,get4 s17976 0) p17976).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  intro h24 h28 h30 h40 h47 h52 h56 h63 h64 h76 h84 h90 h106 h107 h108 h109 h110 h117 h120 h127
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u88 := (R u24 Z1182 24)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u112 := (R u108 (R u106 (R u76 Z2281 76) 106) 108)
  have u100 := (R u108 (R u106 (R u76 Z2283 76) 106) 108)
  have u124 := (R u108 (R u106 (R u76 Z2284 76) 106) 108)
  have u111 := (R u47 Z2401 47)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s17976 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z6380,(R u1 Z4 1),(R u1 Z4 1)⟩,Z1054,Z2738,(R (R Z5038 u112 112) u117 117)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z6877 u40 40),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1389,(R u126 Z3195 126),(R (R Z5288 u109 109) u117 117)⟩,⟨(R u106 (R u76 Z470 76) 106),(R Z1734 u42 42),Z3548,(R (R Z5621 u107 107) u117 117)⟩,⟨(R u47 (R u7 Z723 7) 47),(R (R (R Z2081 u100 100) u112 112) u120 120),Z4068,(R Z6012 u40 40)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z6472,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1127,(R u126 Z2818 126),(R Z5091 u84 84)⟩,⟨⟨Z297,(R Z7197 u40 40),Z297,Z297⟩,Z1497,Z3321,(R (R (R Z5382 u90 90) u107 107) u109 109)⟩,⟨(R u76 Z578 76),Z1788,Z3632,(R (R (R Z5689 u100 100) u112 112) u117 117)⟩,⟨(R u76 Z790 76),(R u62 Z2364 62),(R Z4408 u117 117),Z6100⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6612 u40 40),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u71 Z1172 71),(R u57 Z2941 57),(R (R (R Z5157 u84 84) u107 107) u109 109)⟩,⟨⟨(R u71 Z328 71),Z7454,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1582,Z3382,(R Z5456 u109 109)⟩,⟨Z621,(R Z1919 u109 109),Z3803,(R (R Z5796 u107 107) u112 112)⟩,⟨Z877,(R u121 Z2547 121),(R Z4930 u112 112),Z6200⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z6759 u40 40),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u121 Z1277 121),(R u62 (R u57 Z2970 57) 62),Z5222⟩,⟨⟨(R u71 Z365 71),(R (R Z7752 u28 28) u52 52),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1659,Z3446,(R Z5535 u112 112)⟩,⟨Z680,(R u7 Z1990 7),Z3866,Z5898⟩,⟨Z942,(R Z2634 u52 52),(R Z4983 u109 109),(R Z6288 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z6412 u28 28),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1076,(R Z2744 u61 61),(R (R Z5061 u84 84) u100 100)⟩,⟨⟨Z247,Z6939,Z247,Z247⟩,Z1393,(R u126 Z3203 126),(R Z5303 u117 117)⟩,⟨(R u106 Z484 106),(R u106 Z1746 106),Z3566,(R Z5632 u112 112)⟩,⟨(R u71 Z739 71),(R u121 (R u106 Z2119 106) 121),(R (R Z4127 u84 84) u90 90),Z6036⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z6536 u28 28),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u24 (R u7 Z1135 7) 24),(R u63 (R u56 Z2830 56) 63),(R (R Z5107 u84 84) u109 109)⟩,⟨⟨(R u7 Z314 7),(R (R Z7252 u28 28) u40 40),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u126 Z1536 126),Z3331,(R (R (R Z5393 u90 90) u109 109) u117 117)⟩,⟨(R u76 Z584 76),(R (R Z1815 u100 100) u107 107),Z3647,(R (R Z5718 u107 107) u112 112)⟩,⟨(R u1 Z814 1),(R u47 Z2406 47),(R (R Z4590 u107 107) u109 109),Z6116⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6648 u52 52),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u24 Z1193 24),(R u121 Z2954 121),(R (R (R Z5168 u84 84) u109 109) u117 117)⟩,⟨⟨(R u71 Z332 71),(R (R Z7481 u40 40) u52 52),(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1603 u127 127),Z3388,(R (R Z5477 u107 107) u117 117)⟩,⟨Z646,Z1924,Z3827,(R (R (R Z5812 u107 107) u117 117) u124 124)⟩,⟨Z897,(R Z2581 u52 52),(R (R Z4944 u90 90) u109 109),(R Z6216 u40 40)⟩⟩,⟨⟨⟨Z141,(R Z6804 u52 52),Z141,Z141⟩,(R (R Z1311 u28 28) u30 30),(R u57 Z3020 57),(R Z5238 u107 107)⟩,⟨(R u1 Z389 1),(R u1 Z1677 1),Z3489,(R (R Z5555 u107 107) u117 117)⟩,⟨(R Z702 u110 110),(R u7 Z1996 7),Z3875,Z5960⟩,⟨(R Z966 u84 84),Z2645,(R (R Z4995 u100 100) u112 112),Z6304⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6428,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u24 Z1088 24),(R u62 Z2781 62),(R Z5068 u84 84)⟩,⟨⟨Z287,(R Z7048 u40 40),Z287,Z287⟩,Z1461,(R u63 (R u47 Z3230 47) 63),(R (R Z5343 u90 90) u107 107)⟩,⟨(R Z514 u12 12),(R Z1761 u100 100),Z3574,(R (R Z5656 u100 100) u112 112)⟩,⟨(R Z754 u111 111),(R u47 Z2207 47),(R Z4171 u84 84),Z6052⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z6564 u28 28) u52 52),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u7 Z1143 7),(R u63 Z2839 63),(R (R Z5127 u84 84) u100 100)⟩,⟨⟨(R u71 Z319 71),(R (R Z7285 u40 40) u52 52),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1553,Z3351,(R Z5422 u107 107)⟩,⟨(R u76 Z589 76),(R (R (R Z1839 u40 40) u44 44) u52 52),Z3668,(R (R Z5728 u109 109) u117 117)⟩,⟨(R u65 Z843 65),(R u63 (R u47 Z2417 47) 63),(R Z4906 u84 84),(R Z6152 u40 40)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z6684 u40 40) u52 52),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u56 (R u24 Z1200 24) 56),(R u121 Z2958 121),(R (R Z5183 u84 84) u117 117)⟩,⟨⟨(R u7 Z336 7),(R Z7589 u28 28),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u24 Z1614 24),Z3418,(R (R Z5486 u109 109) u124 124)⟩,⟨(R Z651 u109 109),Z1951,Z3854,(R (R (R Z5821 u109 109) u112 112) u124 124)⟩,⟨(R Z913 u84 84),Z2589,(R Z4958 u109 109),Z6244⟩⟩,⟨⟨⟨Z164,(R Z6824 u40 40),Z164,Z164⟩,Z1358,(R u121 Z3059 121),(R Z5245 u124 124)⟩,⟨(R u65 Z418 65),(R u65 Z1698 65),Z3503,(R (R Z5568 u112 112) u117 117)⟩,⟨(R u7 Z707 7),(R u71 Z2013 71),Z3880,Z5976⟩,⟨Z973,Z2649,(R Z5010 u124 124),Z6324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6456 u28 28),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1123 u88 88),(R u62 Z2789 62),(R (R Z5077 u84 84) u90 90)⟩,⟨⟨Z293,(R Z7153 u40 40),Z293,Z293⟩,(R (R Z1472 u30 30) u61 61),Z3317,(R (R Z5352 u90 90) u100 100)⟩,⟨(R u76 Z522 76),Z1770,Z3609,(R (R (R Z5678 u100 100) u107 107) u124 124)⟩,⟨Z774,(R u62 Z2351 62),(R Z4271 u90 90),Z6072⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6580,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u7 Z1149 7),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z5136 u84 84) u100 100) u124 124)⟩,⟨⟨(R u71 Z324 71),(R Z7406 u40 40),(R u71 Z324 71),(R u71 Z324 71)⟩,(R u63 Z1566 63),Z3372,(R Z5443 u100 100)⟩,⟨Z599,Z1885,Z3763,(R (R (R Z5789 u107 107) u109 109) u112 112)⟩,⟨(R u65 Z856 65),(R u57 Z2518 57),(R (R Z4914 u84 84) u112 112),Z6180⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6718,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u57 Z1242 57),(R u121 Z2962 121),(R Z5210 u100 100)⟩,⟨⟨(R u24 (R u7 Z342 7) 24),(R (R Z7625 u40 40) u52 52),(R u24 (R u7 Z342 7) 24),(R u24 (R u7 Z342 7) 24)⟩,(R Z1654 u88 88),Z3427,(R Z5512 u107 107)⟩,⟨Z656,(R Z1971 u110 110),Z3861,(R (R (R Z5833 u109 109) u117 117) u124 124)⟩,⟨Z919,(R Z2611 u122 122),Z4968,Z6264⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6858 u40 40),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1373,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z5264 u117 117)⟩,⟨Z436,(R u65 Z1704 65),Z3522,(R Z5600 u109 109)⟩,⟨(R u7 Z716 7),(R Z2024 u111 111),Z3915,Z5996⟩,⟨Z1032,(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),(R (R Z5029 u109 109) u112 112),Z6352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6384 u40 40),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1073 u117 117),(R Z2740 u61 61),(R (R Z5040 u112 112) u124 124)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z6896 u40 40),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1390,(R u126 Z3197 126),(R (R Z5290 u109 109) u124 124)⟩,⟨(R u106 Z473 106),Z1735,Z3550,(R (R Z5625 u109 109) u112 112)⟩,⟨(R u47 (R u7 Z725 7) 47),(R (R (R Z2082 u100 100) u112 112) u120 120),(R Z4121 u84 84),(R Z6024 u52 52)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z6476 u40 40),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1128 u88 88),(R u56 Z2826 56),(R (R Z5095 u84 84) u112 112)⟩,⟨⟨Z298,(R Z7210 u40 40),Z298,Z298⟩,Z1498,Z3322,(R (R (R Z5383 u90 90) u107 107) u112 112)⟩,⟨(R u108 (R u76 Z579 76) 108),Z1791,Z3642,(R (R Z5694 u100 100) u117 117)⟩,⟨(R u76 Z796 76),(R u62 Z2368 62),(R Z4453 u117 117),Z6104⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6628,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u71 Z1174 71),(R u57 Z2946 57),(R (R (R Z5158 u84 84) u107 107) u112 112)⟩,⟨⟨(R u71 Z329 71),(R Z7463 u40 40),(R u71 Z329 71),(R u71 Z329 71)⟩,Z1585,Z3384,(R Z5457 u112 112)⟩,⟨Z623,(R (R Z1921 u109 109) u117 117),Z3805,(R (R (R Z5798 u107 107) u112 112) u117 117)⟩,⟨Z879,(R u121 Z2548 121),(R Z4933 u117 117),Z6204⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z6774 u40 40),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u121 Z1279 121),(R u62 (R u57 Z2972 57) 62),Z5224⟩,⟨⟨(R u71 Z367 71),(R (R Z7768 u28 28) u52 52),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u1 Z1663 1),Z3469,(R Z5538 u117 117)⟩,⟨Z683,(R u47 (R u7 Z1992 7) 47),Z3868,Z5918⟩,⟨Z943,Z2640,(R Z4984 u112 112),Z6292⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z6416,(R u1 Z13 1),(R u1 Z13 1)⟩,(R u24 Z1077 24),(R u62 (R u56 Z2774 56) 62),(R Z5062 u84 84)⟩,⟨⟨Z268,(R Z6941 u40 40),Z268,Z268⟩,(R u76 Z1426 76),(R u126 Z3208 126),(R (R Z5315 u90 90) u100 100)⟩,⟨Z493,(R u106 Z1755 106),Z3568,(R (R Z5634 u112 112) u117 117)⟩,⟨(R u71 Z742 71),(R u108 (R u106 Z2164 106) 108),(R Z4129 u84 84),Z6040⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z6544 u28 28),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u24 (R u7 Z1137 7) 24),(R u56 Z2831 56),(R Z5110 u84 84)⟩,⟨⟨(R u7 Z316 7),(R Z7267 u40 40),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u126 Z1541 126),Z3335,(R (R (R Z5395 u90 90) u109 109) u124 124)⟩,⟨(R u76 Z586 76),(R (R Z1816 u100 100) u107 107),Z3656,(R (R Z5721 u107 107) u117 117)⟩,⟨(R u1 Z817 1),(R u63 (R u47 Z2407 47) 63),(R Z4603 u107 107),Z6120⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6652,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u56 (R u24 Z1195 24) 56),(R u121 Z2955 121),(R (R (R Z5170 u84 84) u109 109) u124 124)⟩,⟨⟨(R u71 Z333 71),(R Z7491 u28 28),(R u71 Z333 71),(R u71 Z333 71)⟩,(R Z1604 u127 127),Z3412,(R (R Z5481 u109 109) u112 112)⟩,⟨(R Z647 u109 109),Z1929,Z3829,(R (R Z5817 u109 109) u112 112)⟩,⟨Z909,(R Z2582 u52 52),(R (R Z4945 u90 90) u112 112),Z6232⟩⟩,⟨⟨⟨Z157,(R Z6808 u28 28),Z157,Z157⟩,(R Z1312 u28 28),(R u57 Z3021 57),(R Z5239 u109 109)⟩,⟨(R u1 Z392 1),(R u1 Z1678 1),Z3495,(R (R Z5559 u109 109) u112 112)⟩,⟨(R Z703 u110 110),(R u47 (R u7 Z1997 7) 47),Z3876,Z5964⟩,⟨(R Z968 u84 84),Z2646,(R Z5003 u107 107),(R Z6312 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6432 u40 40),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1108,(R u62 (R u56 Z2783 56) 62),(R (R Z5069 u84 84) u117 117)⟩,⟨⟨Z288,(R Z7090 u40 40),Z288,Z288⟩,Z1464,(R u63 (R u47 Z3231 47) 63),(R (R Z5344 u90 90) u109 109)⟩,⟨(R Z515 u12 12),Z1765,Z3579,(R (R Z5659 u100 100) u117 117)⟩,⟨Z758,(R u47 Z2297 47),(R Z4221 u109 109),Z6056⟩⟩,⟨⟨⟨Z35,(R Z6568 u28 28),Z35,Z35⟩,(R u7 Z1145 7),(R u63 Z2842 63),(R (R (R Z5130 u84 84) u100 100) u109 109)⟩,⟨⟨(R u71 Z320 71),Z7300,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1554,Z3352,(R Z5423 u109 109)⟩,⟨(R u108 (R u76 Z591 76) 108),(R (R (R Z1844 u40 40) u44 44) u52 52),Z3672,(R (R Z5730 u109 109) u124 124)⟩,⟨(R u65 Z845 65),(R (R (R Z2480 u40 40) u44 44) u64 64),(R Z4907 u84 84),Z6168⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6688 u40 40),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u24 Z1203 24),(R u121 Z2959 121),(R Z5197 u90 90)⟩,⟨⟨(R u24 (R u7 Z337 7) 24),(R (R Z7595 u28 28) u52 52),(R u24 (R u7 Z337 7) 24),(R u24 (R u7 Z337 7) 24)⟩,Z1638,Z3422,(R Z5488 u112 112)⟩,⟨Z652,Z1954,Z3858,(R (R Z5824 u109 109) u117 117)⟩,⟨(R (R Z914 u84 84) u90 90),Z2602,(R Z4959 u112 112),Z6248⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z6843 u28 28) u40 40),(R Z166 u12 12),(R Z166 u12 12)⟩,(R Z1363 u28 28),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R Z5254 u100 100) u117 117)⟩,⟨(R u65 Z424 65),(R u65 Z1700 65),Z3505,(R Z5577 u117 117)⟩,⟨(R u7 Z710 7),(R u71 Z2016 71),Z3881,Z5980⟩,⟨(R u24 Z976 24),Z2658,(R (R Z5021 u107 107) u109 109),Z6328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6460,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1124 u88 88),(R u62 Z2792 62),(R (R (R Z5080 u84 84) u90 90) u109 109)⟩,⟨⟨Z294,(R Z7158 u40 40),Z294,Z294⟩,Z1487,Z3318,(R (R Z5365 u90 90) u109 109)⟩,⟨(R u76 Z573 76),Z1771,Z3610,(R (R Z5681 u100 100) u109 109)⟩,⟨(R Z779 u12 12),(R u62 Z2356 62),(R Z4324 u100 100),Z6076⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6584 u40 40),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1167 71),(R (R Z2877 u117 117) u127 127),(R (R Z5140 u84 84) u109 109)⟩,⟨⟨(R u71 Z325 71),Z7416,(R u71 Z325 71),(R u71 Z325 71)⟩,Z1574,Z3373,(R (R Z5446 u100 100) u109 109)⟩,⟨Z605,Z1893,Z3776,(R (R Z5790 u107 107) u109 109)⟩,⟨Z859,(R u121 Z2535 121),(R (R Z4917 u84 84) u117 117),Z6184⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6725,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u57 Z1248 57),(R u121 Z2963 121),(R Z5214 u109 109)⟩,⟨⟨(R u71 Z361 71),(R Z7668 u40 40),(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1656 u88 88),Z3428,(R Z5513 u109 109)⟩,⟨Z657,(R Z1975 u110 110),Z3862,(R (R Z5839 u112 112) u117 117)⟩,⟨Z928,(R Z2612 u122 122),(R Z4971 u109 109),Z6268⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6864 u40 40),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1375,(R u126 (R u121 Z3157 121) 126),(R (R Z5277 u107 107) u109 109)⟩,⟨Z440,Z1706,Z3524,(R Z5601 u112 112)⟩,⟨(R u7 Z719 7),(R (R (R Z2077 u100 100) u112 112) u120 120),Z3919,Z6000⟩,⟨Z1044,(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),(R Z5031 u109 109),Z6356⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6400,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1074 u117 117),(R Z2741 u61 61),(R Z5043 u117 117)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z6912 u40 40),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1391,(R u126 Z3199 126),(R Z5299 u117 117)⟩,⟨(R u106 (R u76 Z479 76) 106),(R u106 Z1743 106),Z3563,(R Z5626 u109 109)⟩,⟨(R u71 Z733 71),Z2083,(R Z4123 u84 84),Z6028⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z6488 u52 52),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1129,(R u63 (R u56 Z2827 56) 63),(R (R Z5098 u84 84) u117 117)⟩,⟨⟨(R u7 Z304 7),(R Z7222 u40 40),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u126 Z1530 126),Z3324,(R (R (R Z5386 u90 90) u107 107) u117 117)⟩,⟨(R u76 Z580 76),(R (R Z1813 u100 100) u107 107),Z3644,(R (R Z5698 u100 100) u117 117)⟩,⟨Z798,(R u47 Z2402 47),(R Z4455 u117 117),Z6108⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6632,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u71 Z1175 71),(R u57 Z2947 57),(R (R (R Z5161 u84 84) u107 107) u117 117)⟩,⟨⟨(R u71 Z330 71),(R Z7472 u52 52),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1601 u127 127),Z3385,(R Z5460 u117 117)⟩,⟨Z625,(R (R Z1922 u109 109) u117 117),Z3806,(R (R (R Z5800 u107 107) u112 112) u124 124)⟩,⟨Z882,Z2560,(R Z4937 u90 90),Z6208⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6780,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u121 Z1280 121),Z3018,(R Z5227 u109 109)⟩,⟨⟨(R u71 Z369 71),(R Z7777 u40 40),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u1 Z1666 1),Z3471,(R (R Z5551 u107 107) u109 109)⟩,⟨Z689,(R u7 Z1993 7),Z3873,Z5950⟩,⟨Z958,Z2642,(R Z4987 u117 117),Z6296⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6420,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u24 Z1079 24),(R u62 Z2777 62),(R (R Z5064 u84 84) u107 107)⟩,⟨⟨Z269,(R Z7017 u40 40),Z269,Z269⟩,Z1447,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z5316 u90 90)⟩,⟨Z509,Z1757,Z3570,(R Z5639 u117 117)⟩,⟨(R u71 Z745 71),(R u108 (R u106 Z2177 106) 108),(R Z4131 u84 84),Z6044⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z6548 u28 28),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u24 (R u7 Z1139 7) 24),(R u63 (R u56 Z2833 56) 63),(R (R Z5111 u84 84) u117 117)⟩,⟨⟨(R u7 Z317 7),(R Z7273 u40 40),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u126 Z1542 126),Z3339,(R (R Z5404 u90 90) u117 117)⟩,⟨(R u108 (R u76 Z587 76) 108),(R Z1817 u107 107),Z3663,(R (R Z5725 u109 109) u112 112)⟩,⟨(R u1 Z823 1),(R u63 (R u47 Z2413 47) 63),(R (R Z4636 u109 109) u117 117),Z6124⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6656 u40 40),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u56 (R u24 Z1197 24) 56),(R u121 Z2956 121),(R (R (R Z5174 u84 84) u112 112) u117 117)⟩,⟨⟨Z334,(R Z7496 u40 40),Z334,Z334⟩,(R Z1605 u127 127),Z3413,(R Z5482 u109 109)⟩,⟨(R Z649 u109 109),(R Z1945 u40 40),Z3830,(R (R Z5818 u109 109) u112 112)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z2584 u52 52),(R Z4954 u100 100),Z6236⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z6813 u40 40),(R Z162 u12 12),(R Z162 u12 12)⟩,(R (R Z1314 u28 28) u30 30),(R u57 Z3022 57),(R Z5240 u112 112)⟩,⟨(R u1 Z398 1),(R u65 Z1689 65),Z3498,(R Z5561 u109 109)⟩,⟨(R Z704 u110 110),(R u71 Z2007 71),Z3877,Z5968⟩,⟨Z969,Z2647,Z5007,Z6316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6444 u52 52),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1119,(R u62 (R u56 Z2786 56) 62),(R (R Z5071 u84 84) u124 124)⟩,⟨⟨Z291,Z7099,Z291,Z291⟩,(R (R Z1469 u30 30) u61 61),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z5345 u90 90) u112 112)⟩,⟨(R Z518 u12 12),Z1767,Z3589,(R (R Z5674 u100 100) u107 107)⟩,⟨Z762,(R u47 Z2306 47),(R Z4224 u109 109),(R Z6064 u28 28)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6572,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u7 Z1146 7),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z5131 u84 84) u100 100) u112 112)⟩,⟨⟨(R u71 Z321 71),(R Z7378 u40 40),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u63 Z1557 63),Z3353,(R Z5435 u109 109)⟩,⟨(R u108 (R u76 Z592 76) 108),Z1871,Z3756,(R (R Z5734 u112 112) u117 117)⟩,⟨(R u65 Z849 65),(R u57 Z2509 57),(R (R Z4909 u84 84) u100 100),Z6172⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6712 u52 52),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1235,(R u121 Z2960 121),(R (R Z5200 u90 90) u109 109)⟩,⟨⟨(R u7 Z339 7),(R Z7607 u40 40),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1639,Z3424,(R (R Z5490 u112 112) u117 117)⟩,⟨Z653,Z1957,Z3859,(R (R Z5826 u109 109) u124 124)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z2607 u122 122),Z4960,(R Z6256 u28 28)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z6846 u28 28) u52 52),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R Z1364 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z5260 u109 109)⟩,⟨(R u65 Z430 65),(R u65 Z1701 65),Z3517,(R (R Z5582 u117 117) u124 124)⟩,⟨(R u7 Z713 7),(R u71 Z2019 71),(R Z3903 u84 84),Z5984⟩,⟨(R u24 Z982 24),Z2665,(R (R Z5022 u107 107) u112 112),(R Z6332 u40 40)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6464,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1125 u88 88),(R u126 Z2815 126),(R (R (R Z5081 u84 84) u90 90) u112 112)⟩,⟨⟨Z295,(R (R Z7165 u40 40) u52 52),Z295,Z295⟩,Z1495,Z3319,(R (R Z5366 u90 90) u112 112)⟩,⟨(R u76 Z575 76),Z1773,Z3611,(R (R (R Z5683 u100 100) u109 109) u117 117)⟩,⟨(R Z780 u12 12),(R u62 Z2358 62),Z4380,Z6080⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6596 u52 52),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u71 Z1169 71),(R (R u56 (R (R Z2899 u40 40) u52 52) 56) u64 64),(R (R Z5141 u84 84) u112 112)⟩,⟨⟨(R u71 Z326 71),(R Z7418 u40 40),(R u71 Z326 71),(R u71 Z326 71)⟩,Z1580,Z3375,(R (R Z5447 u100 100) u112 112)⟩,⟨Z609,Z1895,Z3780,(R (R (R Z5792 u107 107) u109 109) u117 117)⟩,⟨Z864,(R u121 Z2541 121),Z4926,Z6188⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6726 u40 40),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u121 Z1274 121),(R (R u121 Z2964 121) u122 122),(R Z5215 u112 112)⟩,⟨⟨(R u71 Z362 71),(R (R Z7746 u28 28) u52 52),(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1657 u88 88),Z3443,(R Z5517 u117 117)⟩,⟨Z663,(R Z1976 u110 110),Z3863,Z5874⟩,⟨Z938,Z2613,(R Z4972 u112 112),Z6272⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6869 u40 40),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1384,(R u62 Z3191 62),(R (R Z5278 u107 107) u112 112)⟩,⟨(R (R Z462 u12 12) u42 42),Z1712,Z3545,(R Z5604 u117 117)⟩,⟨(R u47 (R u7 Z720 7) 47),(R (R Z2078 u100 100) u112 112),Z3923,Z6004⟩,⟨Z1046,Z2729,(R (R Z5032 u109 109) u117 117),(R Z6364 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6404,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1075 u117 117),(R Z2743 u61 61),(R Z5047 u117 117)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z6925,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1392,(R u126 Z3201 126),(R Z5301 u124 124)⟩,⟨(R u106 (R u76 Z481 76) 106),Z1744,Z3564,(R (R Z5628 u109 109) u117 117)⟩,⟨(R u71 Z736 71),(R u121 (R u106 Z2117 106) 121),(R (R Z4125 u84 84) u90 90),Z6032⟩⟩,⟨⟨⟨(R u65 Z29 65),Z6492,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u24 (R u7 Z1132 7) 24),(R u56 Z2828 56),(R Z5102 u84 84)⟩,⟨⟨(R u7 Z308 7),(R Z7249 u28 28),(R u7 Z308 7),(R u7 Z308 7)⟩,(R u126 Z1535 126),Z3326,(R (R (R Z5390 u90 90) u109 109) u112 112)⟩,⟨(R u108 (R u76 Z582 76) 108),(R Z1814 u100 100),Z3645,(R (R Z5717 u107 107) u109 109)⟩,⟨Z811,(R u63 (R u47 Z2404 47) 63),(R (R Z4486 u100 100) u112 112),Z6112⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6636 u40 40),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u24 Z1187 24),(R (R u57 Z2948 57) u61 61),(R (R (R Z5165 u84 84) u109 109) u112 112)⟩,⟨⟨(R u71 Z331 71),(R Z7474 u40 40),(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1602 u127 127),Z3386,(R (R Z5474 u107 107) u112 112)⟩,⟨Z631,(R (R Z1923 u109 109) u117 117),Z3823,(R (R Z5803 u107 107) u117 117)⟩,⟨Z887,Z2570,(R Z4941 u90 90),Z6212⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z6788 u40 40),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1310 u28 28) u30 30),(R u63 (R u57 Z3019 57) 63),(R Z5231 u117 117)⟩,⟨Z387,(R u1 Z1672 1),Z3472,(R (R Z5552 u107 107) u112 112)⟩,⟨(R Z701 u110 110),(R u47 (R u7 Z1995 7) 47),Z3874,Z5956⟩,⟨(R Z964 u84 84),Z2644,(R Z4991 u100 100),Z6300⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6424,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u24 Z1080 24),(R u62 Z2780 62),(R (R Z5065 u84 84) u109 109)⟩,⟨⟨Z270,Z7045,Z270,Z270⟩,Z1458,(R u63 (R u47 Z3228 47) 63),(R (R Z5320 u90 90) u112 112)⟩,⟨Z512,(R u106 Z1758 106),Z3572,(R (R Z5648 u117 117) u124 124)⟩,⟨(R u71 Z748 71),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R Z4154 u84 84) u107 107),Z6048⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z6552 u28 28) u40 40),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1141 7),(R u63 Z2836 63),(R (R Z5123 u84 84) u117 117)⟩,⟨⟨(R u71 Z318 71),(R Z7278 u40 40),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u126 Z1546 126),Z3341,(R (R (R Z5413 u90 90) u117 117) u124 124)⟩,⟨(R u108 (R u76 Z588 76) 108),Z1822,Z3666,(R Z5727 u109 109)⟩,⟨(R u65 Z840 65),(R u63 (R u47 Z2415 47) 63),(R (R Z4905 u84 84) u90 90),Z6136⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6672,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u24 Z1199 24),(R u121 Z2957 121),(R (R Z5179 u84 84) u117 117)⟩,⟨⟨(R u7 Z335 7),(R Z7499 u52 52),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1606,Z3415,(R (R Z5484 u109 109) u117 117)⟩,⟨(R Z650 u109 109),(R Z1950 u40 40),Z3833,(R (R (R Z5819 u109 109) u112 112) u117 117)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z2586 u52 52),Z4955,Z6240⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z6816 u52 52),(R Z163 u12 12),(R Z163 u12 12)⟩,Z1341,(R u63 (R u57 Z3031 57) 63),(R Z5243 u117 117)⟩,⟨(R u65 Z415 65),(R u65 Z1692 65),Z3501,(R (R Z5562 u109 109) u117 117)⟩,⟨Z705,(R u71 Z2010 71),Z3879,Z5972⟩,⟨(R u24 Z971 24),Z2648,(R Z5008 u117 117),Z6320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6448,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1121,(R u62 (R u56 Z2787 56) 62),(R (R Z5073 u84 84) u90 90)⟩,⟨⟨Z292,(R Z7102 u40 40),Z292,Z292⟩,(R (R Z1470 u30 30) u61 61),(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127),(R (R Z5348 u90 90) u117 117)⟩,⟨Z519,Z1768,Z3591,(R (R (R Z5676 u100 100) u107 107) u117 117)⟩,⟨Z773,(R u47 Z2310 47),(R Z4240 u117 117),Z6068⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6576,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u7 Z1148 7),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z5134 u84 84) u100 100) u117 117)⟩,⟨⟨(R u71 Z322 71),Z7404,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u63 Z1560 63),Z3357,(R Z5439 u117 117)⟩,⟨(R u76 Z593 76),Z1879,Z3762,(R Z5739 u117 117)⟩,⟨(R u65 Z854 65),(R u57 Z2512 57),(R Z4910 u84 84),Z6176⟩⟩,⟨⟨⟨Z88,Z6716,Z88,Z88⟩,(R u57 Z1239 57),(R u121 Z2961 121),(R (R Z5204 u90 90) u117 117)⟩,⟨⟨(R u24 (R u7 Z340 7) 24),(R Z7613 u40 40),(R u24 (R u7 Z340 7) 24),(R u24 (R u7 Z340 7) 24)⟩,(R Z1653 u88 88),Z3425,(R Z5495 u117 117)⟩,⟨Z654,Z1963,Z3860,(R (R Z5828 u109 109) u117 117)⟩,⟨Z917,(R Z2608 u122 122),(R Z4962 u117 117),Z6260⟩⟩,⟨⟨⟨Z194,(R Z6851 u40 40),Z194,Z194⟩,Z1372,(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z5261 u112 112)⟩,⟨(R u65 Z431 65),(R u65 Z1703 65),Z3519,(R (R Z5591 u100 100) u112 112)⟩,⟨(R u47 (R u7 Z714 7) 47),(R u71 Z2022 71),(R Z3911 u90 90),(R Z5992 u28 28)⟩,⟨Z1023,(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R Z5025 u107 107) u117 117),Z6348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6468,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1126 u88 88),(R u126 Z2816 126),(R (R Z5090 u84 84) u100 100)⟩,⟨⟨Z296,Z7195,Z296,Z296⟩,Z1496,Z3320,(R (R Z5369 u90 90) u117 117)⟩,⟨(R u76 Z577 76),Z1787,Z3620,(R (R (R Z5685 u100 100) u109 109) u124 124)⟩,⟨(R Z783 u12 12),(R u62 Z2362 62),(R Z4392 u109 109),(R Z6084 u40 40)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6600,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u71 Z1171 71),(R u57 Z2939 57),(R (R Z5144 u84 84) u117 117)⟩,⟨⟨(R u71 Z327 71),Z7427,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1581,Z3376,(R (R Z5452 u100 100) u124 124)⟩,⟨Z620,Z1897,Z3789,(R (R (R Z5794 u107 107) u109 109) u124 124)⟩,⟨Z875,(R u121 Z2542 121),(R Z4929 u109 109),(R Z6196 u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6743 u40 40),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u121 Z1276 121),(R u62 (R u57 Z2966 57) 62),(R Z5218 u117 117)⟩,⟨⟨(R u71 Z364 71),(R (R Z7749 u28 28) u40 40),(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1658 u88 88),Z3445,(R Z5534 u109 109)⟩,⟨Z679,Z1977,Z3864,Z5886⟩,⟨Z940,Z2632,(R Z4975 u117 117),(R Z6276 u40 40)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z6876 u40 40) u52 52),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1388,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R Z5285 u109 109) u112 112)⟩,⟨(R Z465 u42 42),Z1724,Z3546,(R (R Z5617 u107 107) u109 109)⟩,⟨(R u7 Z722 7),(R (R Z2079 u100 100) u120 120),(R Z3967 u124 124),Z6008⟩,⟨Z1051,Z2735,(R (R Z5034 u109 109) u124 124),Z6368⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17976 ok17976)
