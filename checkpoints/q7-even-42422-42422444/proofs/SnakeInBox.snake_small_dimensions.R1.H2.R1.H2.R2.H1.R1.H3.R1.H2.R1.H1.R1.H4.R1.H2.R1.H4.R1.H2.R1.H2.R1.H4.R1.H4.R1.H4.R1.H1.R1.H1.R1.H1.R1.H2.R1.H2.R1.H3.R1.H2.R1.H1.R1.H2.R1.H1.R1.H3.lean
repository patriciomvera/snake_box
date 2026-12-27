import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s30675 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8486421091800106762264) (lf 90117) (lf 90117)) (node (lf 1958059) (lf 7822338321638029361206) (lf 1958059) (lf 1958059)) (node (lf 12544182333624451366932) (lf 16443113504) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3211559) (lf 127554489204768) (lf 3211559) (lf 3211559))) (node (node (lf 13758472325) (lf 1026926274868150312) (lf 13758472325) (lf 13758472325)) (node (lf 9224218816401005428890) (lf 1035930175990972474) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1859683) (lf 134702926594110) (lf 1859683) (lf 1859683)) (node (lf 3277145) (lf 7453340383171314171946) (lf 3277145) (lf 3277145))) (node (node (lf 10330573011789929414664) (lf 9150422824656682041388) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 117111747289283) (lf 8486457149184428113996) (lf 117111747289283) (lf 117111747289283)) (node (lf 7449960551) (lf 101164196823048) (lf 7449960551) (lf 7449960551)) (lf 94564040146955)) (node (node (lf 29139809902597) (lf 105559156588596) (lf 29139809902597) (lf 29139809902597)) (node (lf 1671371) (lf 1130517864806744072) (lf 1671371) (lf 1671371)) (node (lf 2105589) (lf 1071957875780075532) (lf 2105589) (lf 2105589)) (lf 900803493189976088))) (node (node (node (lf 106663500726404) (lf 1026904285038542872) (lf 106663500726404) (lf 106663500726404)) (node (lf 12550824083) (lf 100062672404534) (lf 12550824083) (lf 12550824083)) (node (lf 135254830006422) (lf 138000521789476) (lf 135254830006422) (lf 135254830006422)) (node (lf 3375413) (lf 765702102512386084) (lf 3375413) (lf 3375413))) (node (node (lf 1204243) (lf 112157300195368) (lf 1204243) (lf 1204243)) (node (lf 106115691405495) (lf 954868680159297600) (lf 106115691405495) (lf 106115691405495)) (node (lf 128108474425541) (lf 1130534361105285182) (lf 128108474425541) (lf 128108474425541)) (node (lf 3457383) (lf 127556100948030) (lf 3457383) (lf 3457383))) (node (node (lf 85232590957989897410068490) (lf 918828888023990316) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8412670172895966150788) (lf 1008922871206723668) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 679987) (lf 891809492369981448) (lf 679987) (lf 679987)) (lf 837769590141796359)) (node (node (lf 10847144904496058220550) (lf 1008918473160097844) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912724082829) (lf 134705744805900) (lf 114912724082829) (lf 114912724082829)) (node (lf 3187075) (lf 891809493175287828) (lf 3187075) (lf 3187075)) (lf 8264916047727113371672))) (node (node (node (lf 10000375941) (lf 102258474123304) (lf 10000375941) (lf 10000375941)) (node (lf 101717107957927) (lf 8265006138411358617658) (lf 101717107957927) (lf 101717107957927)) (node (lf 6107586635) (lf 137999850078246) (lf 6107586635) (lf 6107586635)) (node (lf 3350935) (lf 1044949473765752868) (lf 3350935) (lf 3350935))) (node (node (lf 46732801155093) (lf 1035953265466703912) (lf 46732801155093) (lf 46732801155093)) (node (lf 141300197695665) (lf 1035933474525855808) (lf 141300197695665) (lf 141300197695665)) (node (lf 13208400242012120989734) (lf 138004280197194) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3473779) (lf 936857586492899398) (lf 3473779) (lf 3473779))) (node (node (lf 4228112411) (lf 8412724198492798189612) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453641) (lf 123152416637018) (lf 44535120453641) (lf 44535120453641)) (node (lf 1728691) (lf 1044942874816839688) (lf 1728691) (lf 1728691)) (lf 918844280247222283)) (node (node (lf 12550774955) (lf 1026943867054456884) (lf 12550774955) (lf 12550774955)) (node (lf 5302214727) (lf 1130488178931875862) (lf 5302214727) (lf 5302214727)) (node (lf 3195149) (lf 738672808166719510) (lf 3195149) (lf 3195149)) (lf 1116976278525083672))) (node (node (node (lf 79791760605869320014209030) (lf 1008906378532012072) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1116998273120780440) (lf 918836585679126586) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6510338137) (lf 138001461411902) (lf 6510338137) (lf 6510338137)) (node (lf 3293511) (lf 909828290939273254) (lf 3293511) (lf 3293511))) (node (node (lf 100615582834835) (lf 94565113954348) (lf 100615582834835) (lf 100615582834835)) (node (lf 13624729795) (lf 1026930672914874440) (lf 13624729795) (lf 13624729795)) (node (lf 1117020816129425608) (lf 5534689829625983565832) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3473791) (lf 891820484265033796) (lf 3473791) (lf 3473791))) (node (node (lf 2886000675) (lf 1026920777309929524) (lf 2886000675) (lf 2886000675)) (node (lf 128106595131529) (lf 1117019159479009382) (lf 128106595131529) (lf 128106595131529)) (node (lf 2023607) (lf 1044919785340747788) (lf 2023607) (lf 2023607)) (lf 7114276875)) (node (node (lf 130303739125901) (lf 837769593363054646) (lf 130303739125901) (lf 130303739125901)) (node (lf 15034097868) (lf 137999044313114) (lf 15034097868) (lf 15034097868)) (node (lf 3211543) (lf 1044942875756363798) (lf 3211543) (lf 3211543)) (lf 9150422813661565763608)))) (node (node (node (node (lf 155655) (lf 8412670144302153367576) (lf 155655) (lf 155655)) (node (lf 1071961176731369638) (lf 8486421108292781178934) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1098995421161226388) (lf 134703328296992) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3408169) (lf 104465953177632) (lf 3408169) (lf 3408169))) (node (node (lf 139275) (lf 954873077803057192) (lf 139275) (lf 139275)) (node (lf 1548475) (lf 7822320312737077985344) (lf 1548475) (lf 1548475)) (node (lf 7181492323) (lf 134704134553680) (lf 7181492323) (lf 7181492323)) (node (lf 3277151) (lf 104465954111550) (lf 3277151) (lf 3277151))) (node (node (lf 101715094446217) (lf 8265006130714777223212) (lf 101715094446217) (lf 101715094446217)) (node (lf 125907840344261) (lf 1026932871938129996) (lf 125907840344261) (lf 125907840344261)) (node (lf 909391) (lf 127552475889672) (lf 909391) (lf 909391)) (lf 1035922479140667403)) (node (node (lf 55528894341157) (lf 105560230330420) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921925) (lf 138004279656456) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007229) (lf 909804096448970764) (lf 2007229) (lf 2007229)) (lf 1008889885857480728))) (node (node (node (lf 2483101701) (lf 94561490010152) (lf 2483101701) (lf 2483101701)) (node (lf 169328347856916) (lf 1008906379203444790) (lf 169328347856916) (lf 169328347856916)) (node (lf 66526426865737) (lf 134705745002532) (lf 66526426865737) (lf 66526426865737)) (node (lf 3522869) (lf 891809494249029668) (lf 3522869) (lf 3522869))) (node (node (lf 1812127763) (lf 1026937269984591912) (lf 1812127763) (lf 1812127763)) (node (lf 105565935583414) (lf 954868681233039424) (lf 105565935583414) (lf 105565935583414)) (node (lf 130307766132901) (lf 134705745264708) (lf 130307766132901) (lf 130307766132901)) (node (lf 3457387) (lf 127556906254410) (lf 3457387) (lf 3457387))) (node (node (lf 12684845205) (lf 9150503889449974857772) (lf 12684845205) (lf 12684845205)) (node (lf 98531217785703672605851654) (lf 1117009263874228308) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007267) (lf 1071953477465128968) (lf 2007267) (lf 2007267)) (lf 100062672109579)) (node (node (lf 15503646887) (lf 1117004865827602484) (lf 15503646887) (lf 15503646887)) (node (lf 114912724033677) (lf 137998641659924) (lf 114912724033677) (lf 114912724033677)) (node (lf 3318163) (lf 127555698065428) (lf 3318163) (lf 3318163)) (lf 9150359763266782461976))) (node (node (node (lf 13221666949) (lf 116553870114856) (lf 13221666949) (lf 13221666949)) (node (lf 101717107859607) (lf 9150449853951027707962) (lf 101717107859607) (lf 101717107859607)) (node (lf 794715) (lf 134701986955306) (lf 794715) (lf 794715)) (node (lf 3473729) (lf 1071984265669754916) (lf 3473729) (lf 3473729))) (node (node (lf 14295408787) (lf 1117019159478976552) (lf 14295408787) (lf 14295408787)) (node (lf 1153027620231151792) (lf 918844281186779208) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 135805324288199) (lf 134705745363024) (lf 135805324288199) (lf 135805324288199)) (node (lf 3408249) (lf 936859785516154954) (lf 3408249) (lf 3408249))) (node (node (lf 6375858207) (lf 8486529189186280128556) (lf 6375858207) (lf 6375858207)) (node (lf 48933166948361) (lf 1117018059967332442) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007253) (lf 909801897425715208) (lf 2007253) (lf 2007253)) (lf 954875276826345483)) (node (node (lf 1417261) (lf 1035953265466703924) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 1130494776001740822) (lf 7449731143) (lf 7449731143)) (node (lf 3326221) (lf 855780696290476054) (lf 3326221) (lf 3326221)) (lf 7822239225953552613400))) (node (node (node (lf 13422895236) (lf 864793387331960872) (lf 13422895236) (lf 13422895236)) (node (lf 1531963) (lf 8412670162993851039802) (lf 1531963) (lf 1531963)) (node (lf 53332690018337) (lf 138001998282822) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162443) (lf 127555698212902) (lf 3162443) (lf 3162443))) (node (node (lf 100065759912082) (lf 7527091331768779194412) (lf 100065759912082) (lf 100065759912082)) (node (lf 15235375299) (lf 8412724213885960978504) (lf 15235375299) (lf 15235375299)) (node (lf 136355080093896) (lf 666607517547266056) (lf 136355080093896) (lf 136355080093896)) (node (lf 102258474024971) (lf 1044949476047454278) (lf 102258474024971) (lf 102258474024971))) (node (node (lf 12013838499) (lf 864793387331960884) (lf 12013838499) (lf 12013838499)) (node (lf 1044945627757707400) (lf 134699301470216) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 206716307161176) (lf 909804095509102604) (lf 206716307161176) (lf 206716307161176)) (lf 1117015860944044043)) (node (node (lf 103915460010125) (lf 864791190053584950) (lf 103915460010125) (lf 103915460010125)) (node (lf 5704933395) (lf 138000521707546) (lf 5704933395) (lf 5704933395)) (node (lf 3326231) (lf 828753601236353050) (lf 3326231) (lf 3326231)) (lf 864774697379168280)))) (node (node (node (node (lf 548899) (lf 1008889885857890328) (lf 548899) (lf 548899)) (node (lf 3691421747) (lf 8265096208204882935862) (lf 3691421747) (lf 3691421747)) (node (lf 14161600663) (lf 134704133701664) (lf 14161600663) (lf 14161600663)) (node (lf 3195179) (lf 107758045659168) (lf 3195179) (lf 3195179))) (node (node (lf 647199) (lf 1035937872303685672) (lf 647199) (lf 647199)) (node (lf 1564735) (lf 8486403099391829803072) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 1130511271360757822) (lf 15504007363) (lf 15504007363)) (node (lf 3391845) (lf 114361558761552) (lf 3391845) (lf 3391845))) (node (node (lf 828746454143238280) (lf 7527172396562072010796) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 125908377247941) (lf 8412724216084984234060) (lf 125908377247941) (lf 125908377247941)) (node (lf 3014766) (lf 792724803009429512) (lf 3014766) (lf 3014766)) (lf 102258474123275)) (node (node (lf 125355869642914) (lf 109957203165236) (lf 125355869642914) (lf 125355869642914)) (node (lf 42336231399437) (lf 1103472078054785036) (lf 42336231399437) (lf 42336231399437)) (node (lf 210014640652382) (lf 675621313871790100) (lf 210014640652382) (lf 210014640652382)) (lf 1116976278524985368))) (node (node (node (lf 4630618117) (lf 900814488306286632) (lf 4630618117) (lf 4630618117)) (node (lf 1499191) (lf 9150611981338590085174) (lf 1499191) (lf 1499191)) (node (lf 53332287234073) (lf 138000521805862) (lf 53332287234073) (lf 53332287234073)) (node (lf 3522871) (lf 127555161325604) (lf 3522871) (lf 3522871))) (node (node (lf 12013707411) (lf 123151745499176) (lf 12013707411) (lf 12013707411)) (node (lf 175926223028256) (lf 1035933474257322048) (lf 175926223028256) (lf 175926223028256)) (node (lf 9003074085041039229092) (lf 1130517868967493702) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3408241) (lf 130853695766616) (lf 3408241) (lf 3408241))) (node (node (lf 12617728140) (lf 8486457131592242069548) (lf 12617728140) (lf 12617728140)) (node (lf 15503794375) (lf 8486529211176512684116) (lf 15503794375) (lf 15503794375)) (node (lf 2023651) (lf 101164197281800) (lf 2023651) (lf 2023651)) (lf 102260621656075)) (node (node (lf 162730472685576) (lf 1035944469373550644) (lf 162730472685576) (lf 162730472685576)) (node (lf 936861435992506508) (lf 134701986775060) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3547567) (lf 1071984264596013076) (lf 3547567) (lf 3547567)) (lf 900803493190074392))) (node (node (node (lf 319495) (lf 126450682724392) (lf 319495) (lf 319495)) (node (lf 9076626847213796245654) (lf 8265042167208377647162) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 794701) (lf 1130514568553513002) (lf 794701) (lf 794701)) (node (lf 3195205) (lf 882802295128490022) (lf 3195205) (lf 3195205))) (node (node (lf 14295408773) (lf 864785690750517292) (lf 14295408773) (lf 14295408773)) (node (lf 4765294659) (lf 918844282260521032) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394310) (lf 138004682096728) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3539321) (lf 127557308973136) (lf 3539321) (lf 3539321))) (node (node (lf 10625612834976808763408) (lf 9150620983040286703660) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 114912455614661) (lf 8486529217773582450784) (lf 114912455614661) (lf 114912455614661)) (node (lf 974951) (lf 127552476348424) (lf 974951) (lf 974951)) (lf 1117004865827602443)) (node (node (lf 164929764409356) (lf 1117019159478976564) (lf 164929764409356) (lf 164929764409356)) (node (lf 5436448841) (lf 138001058545686) (lf 5436448841) (lf 5436448841)) (node (lf 3260687) (lf 96767090294806) (lf 3260687) (lf 3260687)) (lf 9150404799263056248856))) (node (node (node (lf 221195) (lf 1008908577555300392) (lf 221195) (lf 221195)) (node (lf 1414164371814629418) (lf 1008908577555562554) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510223393) (lf 138002669371472) (lf 6510223393) (lf 6510223393)) (node (lf 3375437) (lf 1044949473899970598) (lf 3375437) (lf 3375437))) (node (node (lf 48929945346069) (lf 8412535047308448284716) (lf 48929945346069) (lf 48929945346069)) (node (lf 55530505183301) (lf 1026930673317609544) (lf 55530505183301) (lf 55530505183301)) (node (lf 1630363545429098538) (lf 792716006916276232) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 136347495235591) (lf 1071984268219891786) (lf 136347495235591) (lf 136347495235591))) (node (node (lf 12013887651) (lf 1008908577555300404) (lf 12013887651) (lf 12013887651)) (node (lf 58829979607107) (lf 1130496974085505032) (lf 58829979607107) (lf 58829979607107)) (node (lf 9445854497302812360888) (lf 828753600296828940) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 126450951569419)) (node (node (lf 8707709974640019669132) (lf 9150449851752004452406) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728707) (lf 1130512368456482842) (lf 1728707) (lf 1728707)) (node (lf 3277083) (lf 127555698114586) (lf 3277083) (lf 3277083)) (lf 7527172385566955733016)))) (node (node (node (node (lf 1597573) (lf 1116976278525394968) (lf 1597573) (lf 1597573)) (node (lf 12550856883) (lf 9150539923744552026166) (lf 12550856883) (lf 12550856883)) (node (lf 135254830104774) (lf 16443572256) (lf 135254830104774) (lf 135254830104774)) (node (lf 3391789) (lf 127558247759904) (lf 3391789) (lf 3391789))) (node (node (lf 5435957261) (lf 112156226453544) (lf 5435957261) (lf 5435957261)) (node (lf 4362592287) (lf 8265060184905422045248) (lf 4362592287) (lf 4362592287)) (node (lf 195719848542276) (lf 138001460691006) (lf 195719848542276) (lf 195719848542276)) (node (lf 3539301) (lf 882809992380973118) (lf 3539301) (lf 3539301))) (node (node (lf 50031738740763) (lf 8486403088396713525292) (lf 50031738740763) (lf 50031738740763)) (node (lf 8412670172896167502018) (lf 9150611993433217990732) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 974947) (lf 765686709349597192) (lf 974947) (lf 974947)) (lf 126450682724363)) (node (node (lf 125355869642884) (lf 109958276907060) (lf 125355869642884) (lf 125355869642884)) (node (lf 5436448781) (lf 1130507969470382092) (lf 5436448781) (lf 5436448781)) (node (lf 17249018081) (lf 792724803814735892) (lf 17249018081) (lf 17249018081)) (lf 7379472332187444281368))) (node (node (node (lf 9463472261) (lf 1026915279751708712) (lf 9463472261) (lf 9463472261)) (node (lf 11437512784544503578662) (lf 7379562422871689527354) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12691792317210304249880) (lf 1130511269750145062) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3473723) (lf 7305793448880598712356) (lf 3473723) (lf 3473723))) (node (node (lf 12013756563) (lf 136347495645224) (lf 12013756563) (lf 12013756563)) (node (lf 106115691389105) (lf 1008911876761583680) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892455) (lf 1130534361642156102) (lf 1892455) (lf 1892455)) (node (lf 3539313) (lf 909834889216999492) (lf 3539313) (lf 3539313))) (node (node (lf 2214846487) (lf 1026915279752085548) (lf 2214846487) (lf 2214846487)) (node (lf 44535120453701) (lf 9150621005030519259220) (lf 44535120453701) (lf 44535120453701)) (node (lf 2056403) (lf 7305793433487435923464) (lf 2056403) (lf 2056403)) (lf 105559156588555)) (node (node (lf 10994520700901422022666) (lf 125351037190196) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 5436465227) (lf 137998642118676) (lf 5436465227) (lf 5436465227)) (node (lf 3227913) (lf 855766396733489174) (lf 3227913) (lf 3227913)) (lf 1008889885857579032))) (node (node (node (lf 40134926082057) (lf 864791188308672552) (lf 40134926082057) (lf 40134926082057)) (node (lf 136901614297241) (lf 9150485882748046737466) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510338139) (lf 138004279935018) (lf 6510338139) (lf 6510338139)) (node (lf 3162439) (lf 127555161341990) (lf 3162439) (lf 3162439))) (node (node (lf 10256524826167014998022) (lf 94564040212524) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 13356277955) (lf 8412670170690432434248) (lf 13356277955) (lf 13356277955)) (node (lf 136904835916005) (lf 138004683096174) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359103) (lf 130857454469230) (lf 3359103) (lf 3359103))) (node (node (lf 10625756967207516176400) (lf 900819985864507444) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 114912455614601) (lf 9150621011627589025888) (lf 114912455614601) (lf 114912455614601)) (node (lf 2040055) (lf 6125012663782550487052) (lf 2040055) (lf 2040055)) (lf 116555346771979)) (node (node (lf 97318390292621) (lf 837769592289312822) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085556937) (lf 137998776336406) (lf 123709085556937) (lf 123709085556937)) (node (lf 3195157) (lf 936849887629803542) (lf 3195157) (lf 3195157)) (lf 837753099614896152))) (node (node (node (lf 9887652990688889487364) (lf 900825483422728232) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015911276699) (lf 1116994970223067194) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101313232) (lf 16443572400) (lf 15101313232) (lf 15101313232)) (node (lf 3473749) (lf 101166882308138) (lf 3473749) (lf 3473749))) (node (node (lf 18143619751945) (lf 7822257251347178405932) (lf 18143619751945) (lf 18143619751945)) (node (lf 97926681079912863791333380) (lf 1117002666804592712) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676909) (lf 675614716802023432) (lf 15906676909) (lf 15906676909)) (node (lf 837764092583575563) (lf 127558247759960) (lf 837764092583575563) (lf 837764092583575563))) (node (node (lf 55528894275619) (lf 1116994970222805044) (lf 55528894275619) (lf 55528894275619)) (node (lf 99740291233317385788735498) (lf 1130507969201946632) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056379) (lf 882806691430170636) (lf 2056379) (lf 2056379)) (lf 774702701744554008)) (node (node (lf 1564849) (lf 8265042165009354391606) (lf 1564849) (lf 1564849)) (node (lf 5973385285) (lf 1130534358689366042) (lf 5973385285) (lf 5973385285)) (node (lf 3244321) (lf 127554354970656) (lf 3244321) (lf 3244321)) (lf 8486403077401597247512))))) (node (node (node (node (node (lf 155653) (lf 9150503878454858579992) (lf 155653) (lf 155653)) (node (lf 1564839) (lf 918834385582129206) (lf 1564839) (lf 1564839)) (node (lf 117112149942421) (lf 16845766688) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227943) (lf 909820588183601184) (lf 3227943) (lf 3227943))) (node (node (lf 112711552835717) (lf 105560230330408) (lf 112711552835717) (lf 112711552835717)) (node (lf 9224227823600260169882) (lf 9150620990736868098106) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6913040483) (lf 138001461477438) (lf 6913040483) (lf 6913040483)) (node (lf 3342681) (lf 7453367404769078444074) (lf 3342681) (lf 3342681))) (node (node (lf 84122774184073) (lf 7379562415175108132908) (lf 84122774184073) (lf 84122774184073)) (node (lf 125907840311491) (lf 954875278302806092) (lf 125907840311491) (lf 125907840311491)) (node (lf 909419) (lf 855758700152094728) (lf 909419) (lf 909419)) (lf 1008900880973791243)) (node (node (lf 55528894308389) (lf 1008911876090232884) (lf 55528894308389) (lf 55528894308389)) (node (lf 13691871426) (lf 137997836812296) (lf 13691871426) (lf 13691871426)) (node (lf 2105581) (lf 7305793435686459179020) (lf 2105581) (lf 2105581)) (lf 918817891967893528))) (node (node (node (lf 1089541) (lf 9150611964845915668504) (lf 1089541) (lf 1089541)) (node (lf 837769598262853778) (lf 1116992771199811638) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53332287332425) (lf 134702523777060) (lf 53332287332425) (lf 53332287332425)) (node (lf 3391797) (lf 101166882258980) (lf 3391797) (lf 3391797))) (node (node (lf 1543675923) (lf 1117004865827602472) (lf 1543675923) (lf 1543675923)) (node (lf 12953575611) (lf 8265096213702441074752) (lf 12953575611) (lf 12953575611)) (node (lf 128108474425509) (lf 1130514570298343492) (lf 128108474425509) (lf 128108474425509)) (node (lf 3359083) (lf 107763951403076) (lf 3359083) (lf 3359083))) (node (node (lf 12550627475) (lf 8265060173910305767468) (lf 12550627475) (lf 12550627475)) (node (lf 8412670172896167501956) (lf 1026937269984641108) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1666396739890462770) (lf 936845488643768328) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 837769590141796363)) (node (node (lf 88859811120682653817520134) (lf 1026932871938015284) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130305886871749) (lf 1130534357749841932) (lf 130305886871749) (lf 130305886871749)) (node (lf 3195139) (lf 936845489449074708) (lf 3195139) (lf 3195139)) (lf 8412490000317058220056))) (node (node (node (lf 11074117765) (lf 105557411659816) (lf 11074117765) (lf 11074117765)) (node (lf 101717107957911) (lf 8412580091001303466042) (lf 101717107957911) (lf 101717107957911)) (node (lf 6107521051) (lf 1130525563401519142) (lf 6107521051) (lf 6107521051)) (node (lf 3375425) (lf 127554355396644) (lf 3375425) (lf 3375425))) (node (node (lf 10182981044251920580612) (lf 125351439925288) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 869299194305118384) (lf 9150620994035402981440) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 128108608643271) (lf 1130534361910591562) (lf 128108608643271) (lf 128108608643271)) (node (lf 3539315) (lf 108863999901766) (lf 3539315) (lf 3539315))) (node (node (lf 6375596059) (lf 8486511174787770613804) (lf 6375596059) (lf 6375596059)) (node (lf 48933166964745) (lf 1117015860944044122) (lf 48933166964745) (lf 48933166964745)) (node (lf 9224480056518695862450) (lf 7674737322161552801800) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 954873077803057159)) (node (node (lf 102815948431523) (lf 1035951066443415604) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989323) (lf 137998775877654) (lf 6375989323) (lf 6375989323)) (node (lf 3244301) (lf 792724803948953622) (lf 3244301) (lf 3244301)) (lf 6863008534118911098904))) (node (node (node (lf 110511187370117) (lf 1026920777309929512) (lf 110511187370117) (lf 110511187370117)) (node (lf 136351858475160) (lf 9150503897146556252218) (lf 136351858475160) (lf 136351858475160)) (node (lf 6510338129) (lf 134703329181764) (lf 6510338129) (lf 6510338129)) (node (lf 3342663) (lf 936849888703545382) (lf 3342663) (lf 3342663))) (node (node (lf 10268893331) (lf 1116987273641361452) (lf 10268893331) (lf 10268893331)) (node (lf 14161600707) (lf 1035937872303833160) (lf 14161600707) (lf 14161600707)) (node (lf 136355080093924) (lf 666607513789169672) (lf 136355080093924) (lf 136355080093924)) (node (lf 3539327) (lf 936856480538820676) (lf 3539327) (lf 3539327))) (node (node (lf 3422904355) (lf 1035927976698888244) (lf 3422904355) (lf 3422904355)) (node (lf 128107132035209) (lf 1130484879457419272) (lf 128107132035209) (lf 128107132035209)) (node (lf 2039929) (lf 8781343810401557757964) (lf 2039929) (lf 2039929)) (lf 136347495645195)) (node (node (lf 97318390243469) (lf 9150422830154240180278) (lf 97318390243469) (lf 97318390243469)) (node (lf 15034097864) (lf 1130493676758532122) (lf 15034097864) (lf 15034097864)) (node (lf 3227927) (lf 1044949472826228758) (lf 3227927) (lf 3227927)) (lf 7379562404179991855128)))) (node (node (node (node (lf 155659) (lf 8486457120597125791768) (lf 155659) (lf 155659)) (node (lf 12953460909) (lf 918834386655871030) (lf 12953460909) (lf 12953460909)) (node (lf 134154714382484) (lf 138001863180320) (lf 134154714382484) (lf 134154714382484)) (node (lf 3424553) (lf 12348751904) (lf 3424553) (lf 3424553))) (node (node (lf 253969) (lf 109957203165224) (lf 253969) (lf 253969)) (node (lf 12953559213) (lf 900825484630753344) (lf 12953559213) (lf 12953559213)) (node (lf 15504023779) (lf 16443179096) (lf 15504023779) (lf 15504023779)) (node (lf 3318163) (lf 107764488994884) (lf 3318163) (lf 3318163))) (node (node (lf 828746454143238280) (lf 8412580083304722071596) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 125908377215173) (lf 1035940071327088716) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449960551) (lf 792723703497785352) (lf 7449960551) (lf 7449960551)) (lf 94565113888779)) (node (node (lf 125905692565667) (lf 1116998268757737524) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436448843) (lf 1130534357481406472) (lf 5436448843) (lf 5436448843)) (node (lf 1941693) (lf 1071984264059142156) (lf 1941693) (lf 1941693)) (lf 1026904284635398168))) (node (node (node (lf 4630585349) (lf 819749693805658152) (lf 4630585349) (lf 4630585349)) (node (lf 1387137825643986964) (lf 9150593966940080570422) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48933972287513) (lf 1130534359360454692) (lf 48933972287513) (lf 48933972287513)) (node (lf 3359031) (lf 909823892758544420) (lf 3359031) (lf 3359031))) (node (node (lf 3422773267) (lf 1035944469373550632) (lf 3422773267) (lf 3422773267)) (node (lf 1581121) (lf 9150539929242110165056) (lf 1581121) (lf 1581121)) (node (lf 128108474179749) (lf 138004280148036) (lf 128108474179749) (lf 128108474179749)) (node (lf 3539307) (lf 127557308907600) (lf 3539307) (lf 3539307))) (node (node (lf 12684796045) (lf 954857685043019820) (lf 12684796045) (lf 12684796045)) (node (lf 12027736546106405347334) (lf 8412724220483030745172) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2007251) (lf 855785093397463048) (lf 2007251) (lf 2007251)) (lf 1116992771199516683)) (node (node (lf 126456052375714) (lf 116554273030196) (lf 126456052375714) (lf 126456052375714)) (node (lf 130306155323533) (lf 1103472078591655956) (lf 130306155323533) (lf 130306155323533)) (node (lf 3350935) (lf 855765298966937620) (lf 3350935) (lf 3350935)) (lf 819738698689445912))) (node (node (node (lf 13221798021) (lf 6040223784) (lf 13221798021) (lf 13221798021)) (node (lf 105015642742935) (lf 7527172404258653405242) (lf 105015642742935) (lf 105015642742935)) (node (lf 745557) (lf 138000521838634) (lf 745557) (lf 745557)) (node (lf 3522881) (lf 828755801064947750) (lf 3522881) (lf 3522881))) (node (node (lf 10268876933) (lf 136347495776296) (lf 10268876933) (lf 10268876933)) (node (lf 1153027620231119024) (lf 8265060189303468556360) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 128108608413863) (lf 1130534362313244752) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424633) (lf 127556906319946) (lf 3424633) (lf 3424633))) (node (node (lf 35736342700049) (lf 1026915280154820652) (lf 35736342700049) (lf 35736342700049)) (node (lf 48933703852041) (lf 126450951569498) (lf 48933703852041) (lf 48933703852041)) (node (lf 991351) (lf 1044946173351772168) (lf 991351) (lf 991351)) (lf 1026932871938015243)) (node (node (lf 24741897609229) (lf 125351439925300) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 1130496975025029142) (lf 7449862223) (lf 7449862223)) (node (lf 3162383) (lf 882802294054748182) (lf 3162383) (lf 3162383)) (lf 819738701105381400))) (node (node (node (lf 109961364447364) (lf 900822184887795752) (lf 109961364447364) (lf 109961364447364)) (node (lf 34638576115755) (lf 8486457139288823463994) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332689952801) (lf 134703731834954) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195211) (lf 1071957877524906022) (lf 3195211) (lf 3195211))) (node (node (lf 1253401) (lf 7822239236948668891180) (lf 1253401) (lf 1253401)) (node (lf 8338874188302428700867) (lf 8486511190180933402696) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136355080077512) (lf 1044916486537379848) (lf 136355080077512) (lf 136355080077512)) (node (lf 105557411561483) (lf 127556637098054) (lf 105557411561483) (lf 105557411561483))) (node (node (lf 15235063971) (lf 900822184887795764) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 137997836353544) (lf 1663051) (lf 1663051)) (node (lf 25233924184) (lf 127552744325132) (lf 25233924184) (lf 25233924184)) (lf 1035953265466703883)) (node (node (lf 130303739076749) (lf 8412580088802280210486) (lf 130303739076749) (lf 130303739076749)) (node (lf 1745107) (lf 138001058578458) (lf 1745107) (lf 1745107)) (node (lf 3424537) (lf 7453250302382673575962) (lf 3424537) (lf 3424537)) (lf 8412580072309605793816)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026904284635807768) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959857203) (lf 8412670160794827784246) (lf 3959857203) (lf 3959857203)) (node (lf 16577716423) (lf 16442392608) (lf 16577716423) (lf 16577716423)) (node (lf 3260715) (lf 127556502716448) (lf 3260715) (lf 3260715))) (node (node (lf 9961593097067841011718) (lf 109958276907048) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 35738356244535) (lf 900825485704495168) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007331) (lf 1130512370872401982) (lf 15504007331) (lf 15504007331)) (node (lf 3424613) (lf 12349472856) (lf 3424613) (lf 3424613))) (node (node (lf 101165338640520) (lf 7822320301741961707564) (lf 101165338640520) (lf 101165338640520)) (node (lf 117111747289221) (lf 1008918473831350348) (lf 117111747289221) (lf 117111747289221)) (node (lf 24696963152) (lf 828753600028393480) (lf 24696963152) (lf 24696963152)) (lf 105557411659787)) (node (node (lf 1026915284114751620) (lf 1008916274136809524) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5167996941) (lf 1130496974353940492) (lf 5167996941) (lf 5167996941)) (node (lf 210014640652350) (lf 7453178241490100633620) (lf 210014640652350) (lf 210014640652350)) (lf 774702702281457688))) (node (node (node (lf 2483200005) (lf 954857684640038952) (lf 2483200005) (lf 2483200005)) (node (lf 34638307680295) (lf 1035927976967716918) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526963769369) (lf 134702523793446) (lf 66526963769369) (lf 66526963769369)) (node (lf 3359035) (lf 1071953479344177188) (lf 3359035) (lf 3359035))) (node (node (lf 14161191059) (lf 125351037190184) (lf 14161191059) (lf 14161191059)) (node (lf 21475368992) (lf 105560230543424) (lf 21475368992) (lf 21475368992)) (node (lf 9003056068993060733092) (lf 138001997561926) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3441009) (lf 130857454403694) (lf 3441009) (lf 3441009))) (node (node (lf 103364428988556) (lf 954857686116761644) (lf 103364428988556) (lf 103364428988556)) (node (lf 15503777987) (lf 1026937270387376212) (lf 15503777987) (lf 15503777987)) (node (lf 2023635) (lf 127555697967112) (lf 2023635) (lf 2023635)) (lf 1035930175722176523)) (node (node (lf 162730472669192) (lf 116555346772020) (lf 162730472669192) (lf 162730472669192)) (node (lf 1062963875027697804) (lf 138000521658388) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3383707) (lf 738672804677025814) (lf 3383707) (lf 3383707)) (lf 918817891967991832))) (node (node (node (lf 581639) (lf 7113965608) (lf 581639) (lf 581639)) (node (lf 9076653868811560468630) (lf 8412616119798322495546) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 696397) (lf 1130517867088445482) (lf 696397) (lf 696397)) (node (lf 3227973) (lf 891809494383247398) (lf 3227973) (lf 3227973))) (node (node (lf 954846693886673028) (lf 900814488306352172) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 5033730115) (lf 9150503904843137646664) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266394278) (lf 134705745477726) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3187075) (lf 15570763864) (lf 3187075) (lf 3187075))) (node (node (lf 10625756950164884619280) (lf 1116987273641803820) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 128106595147973) (lf 1026943867457142880) (lf 128106595147973) (lf 128106595147973)) (node (lf 974903) (lf 1071931485487562760) (lf 974903) (lf 974903)) (lf 116554273030155)) (node (node (lf 1351104630041640972) (lf 136347495776308) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6510223437) (lf 1130507970141470742) (lf 6510223437) (lf 6510223437)) (node (lf 3293455) (lf 127555161210902) (lf 3293455) (lf 3293455)) (lf 7379535382582227583000))) (node (node (node (lf 352267) (lf 1026922976333217832) (lf 352267) (lf 352267)) (node (lf 1414164371814629402) (lf 1026922976333479994) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332287299617) (lf 16443113560) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178833) (lf 1071947978161979430) (lf 3178833) (lf 3178833))) (node (node (lf 18143619768329) (lf 819749697295401004) (lf 18143619768329) (lf 18143619768329)) (node (lf 55531042054213) (lf 9150611991234194735176) (lf 55531042054213) (lf 55531042054213)) (node (lf 1630363545428901930) (lf 828744803935240200) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 136347495235595) (lf 127557308186704) (lf 136347495235595) (lf 136347495235595))) (node (node (lf 15235113123) (lf 1026922976333217844) (lf 15235113123) (lf 15235113123)) (node (lf 99739700883462732043010058) (lf 134701986676744) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1153058410315284664) (lf 7453250294686092181516) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 1117019159478976523)) (node (node (lf 8707709976289488437388) (lf 7527172402059630149686) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728659) (lf 1130514567479771162) (lf 1728659) (lf 1728659)) (node (lf 3326235) (lf 909811793030365210) (lf 3326235) (lf 3326235)) (lf 7822320290746845429784)))) (node (node (node (node (lf 1335443) (lf 8412724187497681911832) (lf 1335443) (lf 1335443)) (node (lf 12282388643) (lf 1008906378532306998) (lf 12282388643) (lf 12282388643)) (node (lf 122059885166742) (lf 138004682096672) (lf 122059885166742) (lf 122059885166742)) (node (lf 3440941) (lf 792724804888477732) (lf 3440941) (lf 3440941))) (node (node (lf 2214731785) (lf 1008918473160097832) (lf 2214731785) (lf 2214731785)) (node (lf 4228341815) (lf 8486421113790339317824) (lf 4228341815) (lf 4228341815)) (node (lf 195719848542244) (lf 1130525565012131902) (lf 195719848542244) (lf 195719848542244)) (node (lf 3359079) (lf 891817191635730494) (lf 3359079) (lf 3359079))) (node (node (lf 10404224882845061103626) (lf 900814490588217388) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 7822338331541218279556) (lf 1035940071595622476) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 974899) (lf 101166882029576) (lf 974899) (lf 974899)) (lf 7113965575)) (node (node (lf 1368103) (lf 1117002666804314164) (lf 1368103) (lf 1368103)) (node (lf 5167947789) (lf 1130512367516958732) (lf 5167947789) (lf 5167947789)) (node (lf 17249018049) (lf 828753600833699860) (lf 17249018049) (lf 17249018049)) (lf 7527046284777389129752))) (node (node (node (lf 10000343173) (lf 94565113888808) (lf 10000343173) (lf 10000343173)) (node (lf 11437512784544503578646) (lf 7527136375461634375738) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6376087635) (lf 1130512369261789222) (lf 6376087635) (lf 6376087635)) (node (lf 3522875) (lf 7453367401470543560740) (lf 3522875) (lf 3522875))) (node (node (lf 14161240211) (lf 1026943867054456872) (lf 14161240211) (lf 14161240211)) (node (lf 141300197744825) (lf 8486529200181396406336) (lf 141300197744825) (lf 141300197744825)) (node (lf 61029808136231) (lf 1130517869235929162) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359091) (lf 936856486981271620) (lf 3359091) (lf 3359091))) (node (node (lf 4228128799) (lf 1035922479141044268) (lf 4228128799) (lf 4228128799)) (node (lf 48933166964805) (lf 1117009263874359380) (lf 48933166964805) (lf 48933166964805)) (node (lf 2056371) (lf 7453367386077380771848) (lf 2056371) (lf 2056371)) (lf 1008911876090232843)) (node (node (lf 10994736873683535806474) (lf 126450683035700) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 5436465223) (lf 134705744871444) (lf 5436465223) (lf 5436465223)) (node (lf 3260681) (lf 882787994900365334) (lf 3260681) (lf 3260681)) (lf 1026904284635496472))) (node (node (node (lf 79790579942186610048679940) (lf 900819985864507432) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 136902151184537) (lf 918836584605384762) (lf 136902151184537) (lf 136902151184537)) (node (lf 12913153249393756454942) (lf 1130534359763107882) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211591) (lf 855785095410728998) (lf 3211591) (lf 3211591))) (node (node (lf 10256632912558071889926) (lf 1008900880973856812) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 13624713411) (lf 954873079279550536) (lf 13624713411) (lf 13624713411)) (node (lf 128108608659657) (lf 792710509358055432) (lf 128108608659657) (lf 128108608659657)) (node (lf 3383707) (lf 1044949475510583358) (lf 3383707) (lf 3383707))) (node (node (lf 1335331) (lf 954863182198259764) (lf 1335331) (lf 1335331)) (node (lf 128106595147913) (lf 1117015860944126048) (lf 128106595147913) (lf 128106595147913)) (node (lf 16712130743) (lf 6272586616372495335436) (lf 16712130743) (lf 16712130743)) (lf 1117009263874179083)) (node (node (lf 130304007577771) (lf 8264979114614571089974) (lf 130304007577771) (lf 130304007577771)) (node (lf 123159329734856) (lf 1130525562327777302) (lf 123159329734856) (lf 123159329734856)) (node (lf 3227925) (lf 101165136805910) (lf 3227925) (lf 3227925)) (lf 8412553050711841521688))) (node (node (node (lf 9887797105876965343236) (lf 954868679756480552) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 102816351084699) (lf 8412724206189379584058) (lf 102816351084699) (lf 102816351084699)) (node (lf 17181712606) (lf 16846225584) (lf 17181712606) (lf 17181712606)) (node (lf 3539285) (lf 127555161374762) (lf 3539285) (lf 3539285))) (node (node (lf 48930482233365) (lf 837764094731173932) (lf 48930482233365) (lf 48930482233365)) (node (lf 97926681115941660810297348) (lf 954875277229064268) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906480301) (lf 7453178234893030866952) (lf 15906480301) (lf 15906480301)) (lf 864785690750451723)) (node (node (lf 29140078370853) (lf 900825483422728244) (lf 29140078370853) (lf 29140078370853)) (node (lf 13691871426) (lf 1130511267736879112) (lf 13691871426) (lf 13691871426)) (node (lf 2105595) (lf 909828289194442764) (lf 2105595) (lf 2105595)) (lf 83566373699608)) (node (node (lf 1958065) (lf 8412616117599299239990) (lf 1958065) (lf 1958065)) (node (lf 5973385237) (lf 134701180551200) (lf 5973385237) (lf 5973385237)) (node (lf 3277089) (lf 96768163627040) (lf 3277089) (lf 3277089)) (lf 900803495471939608))))) (node (node (node (node (node (lf 286725) (lf 954846689926742040) (lf 286725) (lf 286725)) (node (lf 1958055) (lf 8265060179407863906358) (lf 1958055) (lf 1958055)) (node (lf 134154714497220) (lf 16443179040) (lf 134154714497220) (lf 134154714497220)) (node (lf 3260711) (lf 107763951239200) (lf 3260711) (lf 3260711))) (node (node (lf 13758734477) (lf 1116998268757737512) (lf 13758734477) (lf 13758734477)) (node (lf 12953559227) (lf 1116994970223198266) (lf 12953559227) (lf 12953559227)) (node (lf 7181475939) (lf 134703329247300) (lf 7181475939) (lf 7181475939)) (node (lf 3342685) (lf 909820589123387434) (lf 3342685) (lf 3342685))) (node (node (lf 101715094462613) (lf 7822284272944942678060) (lf 101715094462613) (lf 101715094462613)) (node (lf 125908377182403) (lf 9150539935839179931724) (lf 125908377182403) (lf 125908377182403)) (node (lf 7449960527) (lf 882780298318970888) (lf 7449960527) (lf 7449960527)) (lf 1026915279751708679)) (node (node (lf 55528088969221) (lf 1026926274868150324) (lf 55528088969221) (lf 55528088969221)) (node (lf 1663170) (lf 1130525561388253192) (lf 1663170) (lf 1663170)) (node (lf 2105533) (lf 7453367388276404027404) (lf 2105533) (lf 2105533)) (lf 954846689523728408))) (node (node (node (lf 872488965) (lf 9150620972045170425880) (lf 872488965) (lf 872488965)) (node (lf 29140480991253) (lf 8412724203990356328502) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526963769429) (lf 1103496268921569316) (lf 66526963769429) (lf 66526963769429)) (node (lf 3424565) (lf 855780697230000164) (lf 3424565) (lf 3424565))) (node (node (lf 1812111379) (lf 116554273030184) (lf 1812111379) (lf 1812111379)) (node (lf 12953575607) (lf 8412670166292385923136) (lf 12953575607) (lf 12953575607)) (node (lf 125909316706469) (lf 138001863344196) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391851) (lf 127556503601220) (lf 3391851) (lf 3391851))) (node (node (lf 12483518610) (lf 8486421102795223040044) (lf 12483518610) (lf 12483518610)) (node (lf 1630279) (lf 1035944469373599828) (lf 1630279) (lf 1630279)) (node (lf 2023669) (lf 96766150770696) (lf 2023669) (lf 2023669)) (lf 1026920777309929479)) (node (node (lf 10847144912192639614982) (lf 1035940071326974004) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 112713566560397) (lf 1130485979774369812) (lf 112713566560397) (lf 112713566560397)) (node (lf 3252619) (lf 96766956077076) (lf 3252619) (lf 3252619)) (lf 8486276976612030644248))) (node (node (node (lf 13221601413) (lf 109955995041832) (lf 13221601413) (lf 13221601413)) (node (lf 105015777091751) (lf 8486367067296275890234) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909905995) (lf 1103512761730449446) (lf 52232909905995) (lf 52232909905995)) (node (lf 3408193) (lf 1071946878650351652) (lf 3408193) (lf 3408193))) (node (node (lf 10268876947) (lf 1117018059967332392) (lf 10268876947) (lf 10268876947)) (node (lf 9445602264933595545776) (lf 1116998268758081600) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407277777095) (lf 1103503968455868496) (lf 131407277777095) (lf 131407277777095)) (node (lf 3252619) (lf 127556637884486) (lf 3252619) (lf 3252619))) (node (node (lf 4228112407) (lf 1008900881645305900) (lf 4228112407) (lf 4228112407)) (node (lf 48933703852101) (lf 1035953265466703962) (lf 48933703852101) (lf 48933703852101)) (node (lf 2040053) (lf 891787498916200456) (lf 2040053) (lf 2040053)) (lf 954873077803057163)) (node (node (lf 12550758563) (lf 123152416636980) (lf 12550758563) (lf 12550758563)) (node (lf 7449731147) (lf 1103472078725873686) (lf 7449731147) (lf 7449731147)) (node (lf 3260685) (lf 828753600967917590) (lf 3260685) (lf 3260685)) (lf 7379517368183718068248))) (node (node (node (lf 10201669764) (lf 100062672109608) (lf 10201669764) (lf 10201669764)) (node (lf 1116998273120780440) (lf 954865381624414266) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6510338081) (lf 138001864065092) (lf 6510338081) (lf 6510338081)) (node (lf 3457353) (lf 101166210547750) (lf 3457353) (lf 3457353))) (node (node (lf 12282175639) (lf 6863008545114027376684) (lf 12282175639) (lf 12282175639)) (node (lf 15235342531) (lf 109958277054536) (lf 15235342531) (lf 15235342531)) (node (lf 128108541542600) (lf 792714907404632072) (lf 128108541542600) (lf 128108541542600)) (node (lf 774702701744422923) (lf 1044946177512521798) (lf 774702701744422923) (lf 774702701744422923))) (node (node (lf 11208532131) (lf 100062672109620) (lf 11208532131) (lf 11208532131)) (node (lf 1044949476249747652) (lf 1130485978969063432) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 206716307161176) (lf 101164465258508) (lf 206716307161176) (lf 206716307161176)) (lf 1035951066443415563)) (node (node (lf 130304007577765) (lf 7379562420672666271798) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728595) (lf 1130494776270176282) (lf 1728595) (lf 1728595)) (node (lf 3277079) (lf 909811792090497050) (lf 3277079) (lf 3277079)) (lf 7527136356769936703512)))) (node (node (node (node (lf 286739) (lf 954846691000483864) (lf 286739) (lf 286739)) (node (lf 12886352044) (lf 9150503894947532996662) (lf 12886352044) (lf 12886352044)) (node (lf 14967005383) (lf 138001997414432) (lf 14967005383) (lf 14967005383)) (node (lf 3457321) (lf 15570763808) (lf 3457321) (lf 3457321))) (node (node (lf 647185) (lf 1008916274136809512) (lf 647185) (lf 647185)) (node (lf 1581245) (lf 8265042170506912530496) (lf 1581245) (lf 1581245)) (node (lf 15369789635) (lf 16443572408) (lf 15369789635) (lf 15369789635)) (node (lf 3514795) (lf 108864000622662) (lf 3514795) (lf 3514795))) (node (node (lf 84122707067016) (lf 864785693569187884) (lf 84122707067016) (lf 84122707067016)) (node (lf 117111478853765) (lf 112157300310092) (lf 117111478853765) (lf 117111478853765)) (node (lf 1958118) (lf 738665111585325064) (lf 1958118) (lf 1958118)) (lf 1116987273641295879)) (node (node (lf 125905692565637) (lf 918844280247222324) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921869) (lf 1130488178260787212) (lf 44535388921869) (lf 44535388921869)) (node (lf 1153058959936815292) (lf 675621310113693716) (lf 1153058959936815292) (lf 1153058959936815292)) (lf 1035911484024356888))) (node (node (node (lf 1409392645) (lf 837764092583575592) (lf 1409392645) (lf 1409392645)) (node (lf 1387137825643986964) (lf 8486529194683838267446) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526426865689) (lf 1130496976098770982) (lf 66526426865689) (lf 66526426865689)) (node (lf 3408183) (lf 936845490522816548) (lf 3408183) (lf 3408183))) (node (node (lf 10134659219) (lf 116555346772008) (lf 10134659219) (lf 10134659219)) (node (lf 21475369022) (lf 1008911876090445888) (lf 21475369022) (lf 21475369022)) (node (lf 130307497435301) (lf 1130534361507938372) (lf 130307497435301) (lf 130307497435301)) (node (lf 3285391) (lf 122057602613336) (lf 3285391) (lf 3285391))) (node (node (lf 10335977612) (lf 8265096202707324796972) (lf 10335977612) (lf 10335977612)) (node (lf 12027736546106338197510) (lf 1008922871877861460) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2007219) (lf 891813890416492552) (lf 2007219) (lf 2007219)) (lf 864793387331960843)) (node (node (lf 22542605918217) (lf 1008922871206674484) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886822541) (lf 1130493676355878932) (lf 130305886822541) (lf 130305886822541)) (node (lf 3449251) (lf 1044942875622146068) (lf 3449251) (lf 3449251)) (lf 837753097467363352))) (node (node (node (lf 73735) (lf 123151745187880) (lf 73735) (lf 73735)) (node (lf 9076653869361651925158) (lf 7822320309438543102010) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 745549) (lf 1130507971483648042) (lf 745549) (lf 745549)) (node (lf 3547567) (lf 101166882275366) (lf 3547567) (lf 3547567))) (node (node (lf 14295441557) (lf 819749693805723692) (lf 14295441557) (lf 14295441557)) (node (lf 1153027620096901296) (lf 8412634141893413404744) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 127008828350631) (lf 134705073340504) (lf 127008828350631) (lf 127008828350631)) (node (lf 3449251) (lf 1071967774337515594) (lf 3449251) (lf 3449251))) (node (node (lf 53330676293657) (lf 9150611975841031946284) (lf 53330676293657) (lf 53330676293657)) (node (lf 12101460473106039095364) (lf 1117019159478976602) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 8121147495) (lf 936823495189987336) (lf 8121147495) (lf 8121147495)) (lf 1035940071326973963)) (node (node (lf 1351104630041640972) (lf 1117018059967332404) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1712209) (lf 134701986791446) (lf 1712209) (lf 1712209)) (node (lf 3211535) (lf 891809493309505558) (lf 3211535) (lf 3211535)) (lf 8412535036313332006936))) (node (node (node (lf 13423018121) (lf 954865381221548072) (lf 13423018121) (lf 13423018121)) (node (lf 34638576050203) (lf 954865382698156090) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510288977) (lf 138002266718282) (lf 6510288977) (lf 6510288977)) (node (lf 3244363) (lf 1044946175365038118) (lf 3244363) (lf 3244363))) (node (node (lf 18143619768341) (lf 819749696221659180) (lf 18143619768341) (lf 18143619768341)) (node (lf 1613893) (lf 1008916274808094792) (lf 1613893) (lf 1613893)) (node (lf 61030076604459) (lf 675614713043927048) (lf 61030076604459) (lf 61030076604459)) (node (lf 125351036780551) (lf 1071984267951456326) (lf 125351036780551) (lf 125351036780551))) (node (node (lf 12013854883) (lf 954865381221548084) (lf 12013854883) (lf 12013854883)) (node (lf 58829979623499) (lf 1130493675550572552) (lf 58829979623499) (lf 58829979623499)) (node (lf 141303956185273) (lf 792723703766220812) (lf 141303956185273) (lf 141303956185273)) (lf 125351439925259)) (node (node (lf 8707709976289488486564) (lf 8486367065097252634678) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14295916739) (lf 1130507970409906202) (lf 14295916739) (lf 14295916739)) (node (lf 3195163) (lf 7674611231267590848538) (lf 3195163) (lf 3195163)) (lf 8486367048604578218008)))) (node (node (node (node (lf 1204357) (lf 1035911484024766488) (lf 1204357) (lf 1204357)) (node (lf 3557187603) (lf 8486457137089800208438) (lf 3557187603) (lf 3557187603)) (node (lf 14966907031) (lf 16845045792) (lf 14966907031) (lf 14966907031)) (node (lf 3309867) (lf 127557308121120) (lf 3309867) (lf 3309867))) (node (node (lf 1140957193) (lf 1117002666804314152) (lf 1140957193) (lf 1140957193)) (node (lf 4362592315) (lf 7822338327135587500096) (lf 4362592315) (lf 4362592315)) (node (lf 1035953273856082082) (lf 1130514569895690302) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457381) (lf 15570763952) (lf 3457381) (lf 3457381))) (node (node (lf 101165338624136) (lf 900814489514475564) (lf 101165338624136) (lf 101165338624136)) (node (lf 125907840311429) (lf 9150593979034708475980) (lf 125907840311429) (lf 125907840311429)) (node (lf 24696963152) (lf 1044926382142177288) (lf 24696963152) (lf 24696963152)) (lf 125351036878855)) (node (node (lf 125355399856260) (lf 1026930672914726964) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436448837) (lf 134701986709516) (lf 5436448837) (lf 5436448837)) (node (lf 210014640521278) (lf 81369766297620) (lf 210014640521278) (lf 210014640521278)) (lf 6715389545532692463640))) (node (node (node (lf 4630683653) (lf 94564040146984) (lf 4630683653) (lf 4630683653)) (node (lf 34638307581975) (lf 9150620988537844842550) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426767385) (lf 138001058676774) (lf 66526426767385) (lf 66526426767385)) (node (lf 3391803) (lf 855785095276511268) (lf 3391803) (lf 3391803))) (node (node (lf 10403111059) (lf 126450683035688) (lf 10403111059) (lf 10403111059)) (node (lf 106115691421881) (lf 1116998268757950528) (lf 106115691421881) (lf 106115691421881)) (node (lf 9003074083391570215076) (lf 1130525565549002822) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457393) (lf 104465953390654) (lf 3457393) (lf 3457393))) (node (node (lf 12617678988) (lf 9150539918246993887276) (lf 12617678988) (lf 12617678988)) (node (lf 126457260597442) (lf 9150611997831264501844) (lf 126457260597442) (lf 126457260597442)) (node (lf 2023603) (lf 1071957875511640072) (lf 2023603) (lf 2023603)) (lf 102261695397899)) (node (node (lf 1400875) (lf 1117009263874179124) (lf 1400875) (lf 1400875)) (node (lf 1062962225558880396) (lf 1130507970007253012) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3178761) (lf 96767089836054) (lf 3178761) (lf 3178761)) (lf 954846689523826712))) (node (node (node (lf 1122313) (lf 136347495333928) (lf 1122313) (lf 1122313)) (node (lf 106115288719513) (lf 8486403096093294919738) (lf 106115288719513) (lf 106115288719513)) (node (lf 1567305452923551820) (lf 138000118513706) (lf 1567305452923551820) (lf 1567305452923551820)) (node (lf 3260741) (lf 936845490657034278) (lf 3260741) (lf 3260741))) (node (node (lf 1237015) (lf 918828887084269612) (lf 1237015) (lf 1237015)) (node (lf 5570601027) (lf 954873078205808712) (lf 5570601027) (lf 5570601027)) (node (lf 9076843046387410583718) (lf 1130534363252768862) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3219847) (lf 130854232637528) (lf 3219847) (lf 3219847))) (node (node (lf 10625756967207516225560) (lf 837769590141796404) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 110514274869385) (lf 9150612004428334268512) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986798647) (lf 1044957168468213768) (lf 7986798647) (lf 7986798647)) (lf 1026937269984591883)) (node (node (lf 164929764360204) (lf 7379535399074901999670) (lf 164929764360204) (lf 164929764360204)) (node (lf 6510223433) (lf 1130511268676403222) (lf 6510223433) (lf 6510223433)) (node (lf 3326223) (lf 1071953478404653078) (lf 3326223) (lf 3326223)) (lf 7527109335172172431384))) (node (node (node (lf 614411) (lf 102261695397928) (lf 614411) (lf 614411)) (node (lf 1414164371814563866) (lf 1035930175722438714) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 141302345490641) (lf 16845766744) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244369) (lf 1044957170481479718) (lf 3244369) (lf 3244369))) (node (node (lf 48930482233367) (lf 9150404810258172526636) (lf 48930482233367) (lf 48930482233367)) (node (lf 55531042086981) (lf 1035937872572366920) (lf 55531042086981) (lf 55531042086981)) (node (lf 1630361895557480490) (lf 7010438362724686807048) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 94561490010123) (lf 1044957173300052048) (lf 94561490010123) (lf 94561490010123))) (node (node (lf 8338730055520019054755) (lf 1035930175722176564) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291179273090748661770) (lf 138000521560072) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1121531563521933496) (lf 101166882062348) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 136347495776263)) (node (node (lf 1450155) (lf 7822320307239519846454) (lf 1450155) (lf 1450155)) (node (lf 1744981) (lf 137999044771866) (lf 1744981) (lf 1744981)) (node (lf 3178785) (lf 96768029392928) (lf 3178785) (lf 3178785)) (lf 8265042148516679974936)))) (node (node (node (node (lf 1597587) (lf 1008889886529028120) (lf 1597587) (lf 1597587)) (node (lf 12282388627) (lf 1026920777310224438) (lf 12282388627) (lf 12282388627)) (node (lf 135254830104726) (lf 1130496975964553252) (lf 135254830104726) (lf 135254830104726)) (node (lf 3457325) (lf 828753601907441700) (lf 3457325) (lf 3457325))) (node (node (lf 5435957257) (lf 1026932871938015272) (lf 5435957257) (lf 5435957257)) (node (lf 4228341791) (lf 918839884214009920) (lf 4228341791) (lf 4228341791)) (node (lf 1603336999258325028) (lf 134705745215550) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408231) (lf 909831590145245246) (lf 3408231) (lf 3408231))) (node (node (lf 10404368998033136959498) (lf 9150485875051465343020) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 8412634141899923931268) (lf 9150621000632472748108) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 811091) (lf 855780695350951944) (lf 811091) (lf 811091)) (lf 7113965579)) (node (node (lf 56628540153895) (lf 954875276826345524) (lf 56628540153895) (lf 56628540153895)) (node (lf 12248998395249496195084) (lf 1130514566540247052) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 17248821441) (lf 7453250299084138692628) (lf 17248821441) (lf 17248821441)) (lf 7822194189957278826520))) (node (node (node (lf 11074084997) (lf 1116987273641295912) (lf 11074084997) (lf 11074084997)) (node (lf 11437512780695877238806) (lf 7822284280641524072506) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6376087627) (lf 1130514568285077542) (lf 6376087627) (lf 6376087627)) (node (lf 3244351) (lf 1044942876695887908) (lf 3244351) (lf 3244351))) (node (node (lf 7748434236364146507923) (lf 123152416636968) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 141300197744817) (lf 1026926275271098432) (lf 141300197744817) (lf 141300197744817)) (node (lf 13208400242012121219142) (lf 138002265997386) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391859) (lf 107764488273988) (lf 3391859) (lf 3391859))) (node (node (lf 6375612447) (lf 94565114265644) (lf 6375612447) (lf 6375612447)) (node (lf 40136939708425) (lf 1026943867054456922) (lf 40136939708425) (lf 40136939708425)) (node (lf 1859795) (lf 7674728314962298044424) (lf 1859795) (lf 1859795)) (lf 105560230330379)) (node (node (lf 10994736881380117200906) (lf 7114276916) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6376005711) (lf 138004279754772) (lf 6376005711) (lf 6376005711)) (node (lf 3326217) (lf 82469277925398) (lf 3326217) (lf 3326217)) (lf 1035911484024455192))) (node (node (node (lf 79791760533807327459983364) (lf 954863182198259752) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 105565532897432) (lf 8265060181606887161914) (lf 105565532897432) (lf 105565532897432)) (node (lf 1835231) (lf 16443179184) (lf 1835231) (lf 1835231)) (node (lf 3227975) (lf 882806693175001126) (lf 3227975) (lf 3227975))) (node (node (lf 10256632915856673923078) (lf 1026915279751774252) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 14161584323) (lf 9150539933640156676168) (lf 14161584323) (lf 14161584323)) (node (lf 136904835915977) (lf 7453115184498247565320) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408255) (lf 1071984267414585406) (lf 3408255) (lf 3408255))) (node (node (lf 2617548835) (lf 100061598367796) (lf 2617548835) (lf 2617548835)) (node (lf 128107132035269) (lf 1035953265735155812) (lf 128107132035269) (lf 128107132035269)) (node (lf 2023655) (lf 7305604284502109274124) (lf 2023655) (lf 2023655)) (lf 126450683035659)) (node (node (lf 95119232770189) (lf 8412553067204515938358) (lf 95119232770189) (lf 95119232770189)) (node (lf 123159329734856) (lf 134705744887830) (lf 123159329734856) (lf 123159329734856)) (node (lf 3277077) (lf 127555698081814) (lf 3277077) (lf 3277077)) (lf 8486340027006813945880))) (node (node (node (lf 81000834017446539126980612) (lf 105559156588584) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9224227824150620029098) (lf 1008908578226700346) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140752589668560) (lf 134706147754094) (lf 140752589668560) (lf 140752589668560)) (node (lf 3178841) (lf 909828291207708714) (lf 3178841) (lf 3178841))) (node (node (lf 48929945329673) (lf 8412553061706957799468) (lf 48929945329673) (lf 48929945329673)) (node (lf 117111478853827) (lf 8265096220299510841420) (lf 117111478853827) (lf 117111478853827)) (node (lf 130307430383788) (lf 738665108095631368) (lf 130307430383788) (lf 130307430383788)) (lf 918828887084204043)) (node (node (lf 24741763391493) (lf 918839882200645684) (lf 24741763391493) (lf 24741763391493)) (node (lf 13691871426) (lf 1130512367248523272) (lf 13691871426) (lf 13691871426)) (node (lf 2056429) (lf 936849886958714892) (lf 2056429) (lf 2056429)) (lf 819738698689347608)) (node (node (lf 1400999) (lf 900819988146356278) (lf 1400999) (lf 1400999)) (node (lf 48933972254741) (lf 137999849668640) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326241) (lf 101166210138144) (lf 3326241) (lf 3326241)) (lf 9150485864056349065240))))) (node (node (node (node (node (lf 548869) (lf 8265096191712208519192) (lf 548869) (lf 548869)) (node (lf 1958079) (lf 8412634131997808754742) (lf 1958079) (lf 1958079)) (node (lf 134154714497172) (lf 138001460477984) (lf 134154714497172) (lf 134154714497172)) (node (lf 3309863) (lf 15570698272) (lf 3309863) (lf 3309863))) (node (node (lf 112161729912964) (lf 918844280247222312) (lf 112161729912964) (lf 112161729912964)) (node (lf 12685107373) (lf 7527172407557188288576) (lf 12685107373) (lf 12685107373)) (node (lf 6778806307) (lf 134703463465030) (lf 6778806307) (lf 6778806307)) (node (lf 3211615) (lf 936842186887659562) (lf 3211615) (lf 3211615))) (node (node (lf 101715094462601) (lf 864785692495446060) (lf 101715094462601) (lf 101715094462601)) (node (lf 117111747322053) (lf 1008918473160212556) (lf 117111747322053) (lf 117111747322053)) (node (lf 909415) (lf 74772696530952) (lf 909415) (lf 909415)) (lf 1026915279751708683)) (node (node (lf 29140078338053) (lf 1035933474257109044) (lf 29140078338053) (lf 29140078338053)) (node (lf 1679437) (lf 134705744773128) (lf 1679437) (lf 1679437)) (node (lf 2007277) (lf 1044942875085275148) (lf 2007277) (lf 2007277)) (lf 83568923836440))) (node (node (node (lf 1409359877) (lf 1116976278525526040) (lf 1409359877) (lf 1409359877)) (node (lf 169328347856932) (lf 8486511180285328752694) (lf 169328347856932) (lf 169328347856932)) (node (lf 53332287332377) (lf 134701180977188) (lf 53332287332377) (lf 53332287332377)) (node (lf 3473717) (lf 882802294994272292) (lf 3473717) (lf 3473717))) (node (node (lf 5570207763) (lf 1008922871206674472) (lf 5570207763) (lf 5570207763)) (node (lf 12819325111) (lf 8486457142587358347328) (lf 12819325111) (lf 12819325111)) (node (lf 130307766132933) (lf 1130525565414785092) (lf 130307766132933) (lf 130307766132933)) (node (lf 3441003) (lf 1071965574777389126) (lf 3441003) (lf 3441003))) (node (node (lf 10403094669) (lf 918828889097732140) (lf 10403094669) (lf 10403094669)) (node (lf 12027628456416746422278) (lf 116555346821204) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 2056437) (lf 127555161096200) (lf 2056437) (lf 2056437)) (lf 100062672109575)) (node (node (lf 127005875298467) (lf 112157300195380) (lf 127005875298467) (lf 127005875298467)) (node (lf 130306155323589) (lf 1130488178797658132) (lf 130306155323589) (lf 130306155323589)) (node (lf 3260675) (lf 127555161194516) (lf 3260675) (lf 3260675)) (lf 774702705905336344))) (node (node (node (lf 11074183301) (lf 112155286732840) (lf 11074183301) (lf 11074183301)) (node (lf 105015777091735) (lf 864793390150582330) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909840411) (lf 1130534359494672422) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440961) (lf 1044957170347261988) (lf 3440961) (lf 3440961))) (node (node (lf 117108257235091) (lf 126450951569448) (lf 117108257235091) (lf 117108257235091)) (node (lf 1153027620231151800) (lf 7822338331533634011208) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 131407277777063) (lf 1130525566220091472) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375481) (lf 1071965575314260038) (lf 3375481) (lf 3375481))) (node (node (lf 6375596055) (lf 9150593961442522431532) (lf 6375596055) (lf 6375596055)) (node (lf 44535120437257) (lf 125351439925338) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007269) (lf 1044943974328483848) (lf 2007269) (lf 2007269)) (lf 1035937872303685643)) (node (node (lf 102266125508770) (lf 1117015860944044084) (lf 102266125508770) (lf 102266125508770)) (node (lf 6375989319) (lf 1130493676490096662) (lf 6375989319) (lf 6375989319)) (node (lf 3293453) (lf 792727002972241942) (lf 3293453) (lf 3293453)) (lf 7527091320773662916632))) (node (node (node (lf 109961364447364) (lf 1116992771199516712) (lf 109961364447364) (lf 109961364447364)) (node (lf 136352328261784) (lf 8265096210403906191418) (lf 136352328261784) (lf 136352328261784)) (node (lf 53332690018385) (lf 134703463399494) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490121) (lf 999900283486847014) (lf 3490121) (lf 3490121))) (node (node (lf 12282159251) (lf 7379517379178834346028) (lf 12282159251) (lf 12282159251)) (node (lf 14161633475) (lf 1117002666804461640) (lf 14161633475) (lf 14161633475)) (node (lf 1117020816129425608) (lf 7010429355525432049672) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 837753097467133963) (lf 936857580050448454) (lf 837753097467133963) (lf 837753097467133963))) (node (node (lf 11476967587) (lf 1116992771199516724) (lf 11476967587) (lf 11476967587)) (node (lf 936859236700815496) (lf 1130488177992351752) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 25233924214) (lf 882782497342226444) (lf 25233924214) (lf 25233924214)) (lf 123152416636939)) (node (node (lf 130304007577741) (lf 7822284278442500816950) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107603027) (lf 1130496975293464602) (lf 6107603027) (lf 6107603027)) (node (lf 3293463) (lf 792723704705744922) (lf 3293463) (lf 3293463)) (lf 7822284261949826400280)))) (node (node (node (node (lf 548883) (lf 9150539907251877609496) (lf 548883) (lf 548883)) (node (lf 1466419) (lf 954863182601158710) (lf 1466419) (lf 1466419)) (node (lf 14967005335) (lf 138002265882656) (lf 14967005335) (lf 14967005335)) (node (lf 3522857) (lf 104459510726688) (lf 3522857) (lf 3522857))) (node (node (lf 253963) (lf 1026930672914726952) (lf 253963) (lf 253963)) (node (lf 1548461) (lf 8412616123096857378880) (lf 1548461) (lf 1548461)) (node (lf 15369789603) (lf 138004682702958) (lf 15369789603) (lf 15369789603)) (node (lf 3375461) (lf 111063023878218) (lf 3375461) (lf 3375461))) (node (node (lf 101165338640532) (lf 9150449846254446313516) (lf 101165338640532) (lf 101165338640532)) (node (lf 125907571875973) (lf 1117004865827717196) (lf 125907571875973) (lf 125907571875973)) (node (lf 24696963152) (lf 1044925282630533128) (lf 24696963152) (lf 24696963152)) (lf 1116987273641295883)) (node (node (lf 94569074278532) (lf 954873077803057204) (lf 94569074278532) (lf 94569074278532)) (node (lf 5167996997) (lf 137998104789004) (lf 5167996997) (lf 5167996997)) (node (lf 7449862207) (lf 792716007721582612) (lf 7449862207) (lf 7449862207)) (lf 83569997578264))) (node (node (node (lf 2483134469) (lf 864785690750451752) (lf 2483134469) (lf 2483134469)) (node (lf 169328347742228) (lf 1026920777712959542) (lf 169328347742228) (lf 169328347742228)) (node (lf 66526963769417) (lf 134701986922534) (lf 66526963769417) (lf 66526963769417)) (node (lf 3424567) (lf 96768029818916) (lf 3424567) (lf 3424567))) (node (node (lf 10403094675) (lf 1117009263874179112) (lf 10403094675) (lf 10403094675)) (node (lf 175926223028256) (lf 1026926274868363328) (lf 175926223028256) (lf 175926223028256)) (node (lf 9003074085041039229124) (lf 1130514570432561222) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3375473) (lf 15570698328) (lf 3375473) (lf 3375473))) (node (node (lf 12617728148) (lf 8412670155297269645356) (lf 12617728148) (lf 12617728148)) (node (lf 13490512067) (lf 9150593983432754987092) (lf 13490512067) (lf 13490512067)) (node (lf 2056439) (lf 936849886690279432) (lf 2056439) (lf 2056439)) (lf 954865381221548043)) (node (node (lf 162730472685604) (lf 1026937269984591924) (lf 162730472685604) (lf 162730472685604)) (node (lf 1062963875027697860) (lf 1130496974890811412) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 3482023) (lf 127553281654804) (lf 3482023) (lf 3482023)) (lf 864774695634239512))) (node (node (node (lf 188423) (lf 125351036878888) (lf 188423) (lf 188423)) (node (lf 9076653869361651925142) (lf 900822186095870010) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794709) (lf 1130512369530224682) (lf 794709) (lf 794709)) (node (lf 3178821) (lf 855780697364217894) (lf 3178821) (lf 3178821))) (node (node (lf 117108257235077) (lf 837764092583641132) (lf 117108257235077) (lf 117108257235077)) (node (lf 1597507) (lf 8486421118188385828936) (lf 1597507) (lf 1597507)) (node (lf 135805189808295) (lf 16443572312) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473785) (lf 114361558040656) (lf 3473785) (lf 3473785))) (node (node (lf 53330676293649) (lf 1035922479409578028) (lf 53330676293649) (lf 53330676293649)) (node (lf 12101460473106039078920) (lf 136347495776346) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 8121147447) (lf 1044949471886704648) (lf 8121147447) (lf 8121147447)) (lf 112157300195339)) (node (node (lf 164929764409380) (lf 126450951569460) (lf 164929764409380) (lf 164929764409380)) (node (lf 53331750395977) (lf 138000521674774) (lf 53331750395977) (lf 53331750395977)) (node (lf 3244303) (lf 936845489583292438) (lf 3244303) (lf 3244303)) (lf 819738702179123224))) (node (node (node (lf 106507) (lf 102260621656104) (lf 106507) (lf 106507)) (node (lf 32439015923739) (lf 9150539925943575281722) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510288929) (lf 134704134488144) (lf 6510288929) (lf 6510288929)) (node (lf 3342667) (lf 936839987864404006) (lf 3342667) (lf 3342667))) (node (node (lf 13745439023113) (lf 8264961094718503436332) (lf 13745439023113) (lf 13745439023113)) (node (lf 46734412161093) (lf 9150593976835685220424) (lf 46734412161093) (lf 46734412161093)) (node (lf 1630363545429098570) (lf 6051207670890045292552) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 126450682626059) (lf 1044949476315889738) (lf 126450682626059) (lf 126450682626059))) (node (node (lf 15235080355) (lf 102260621656116) (lf 15235080355) (lf 15235080355)) (node (lf 58829979639883) (lf 1130494775062216712) (lf 58829979639883) (lf 58829979639883)) (node (lf 1153058410315284712) (lf 1044925282898968588) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 1117018059967332363)) (node (node (lf 8707709976289488486540) (lf 864791191127326774) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14295916691) (lf 1130511268944838682) (lf 14295916691) (lf 14295916691)) (node (lf 3244315) (lf 8191120065332397817882) (lf 3244315) (lf 3244315)) (lf 864774698452910104)))) (node (node (node (node (lf 1335429) (lf 83569997987864) (lf 1335429) (lf 1335429)) (node (lf 3959873587) (lf 954863183674900534) (lf 3959873587) (lf 3959873587)) (node (lf 16577716375) (lf 134705073340448) (lf 16577716375) (lf 16577716375)) (node (lf 3375405) (lf 15569977376) (lf 3375405) (lf 3375405))) (node (node (lf 2214731789) (lf 954875276826345512) (lf 2214731789) (lf 2214731789)) (node (lf 4362592311) (lf 918839883140268096) (lf 4362592311) (lf 4362592311)) (node (lf 1876069) (lf 1130517868430622782) (lf 1876069) (lf 1876069)) (node (lf 3506533) (lf 130854233178222) (lf 3506533) (lf 3506533))) (node (node (lf 1269787) (lf 8265042159511796252716) (lf 1269787) (lf 1269787)) (node (lf 125908377182341) (lf 1026932872340865100) (lf 125908377182341) (lf 125908377182341)) (node (lf 3014736) (lf 7453250292487068925960) (lf 3014736) (lf 3014736)) (lf 125351036878859)) (node (node (lf 1026915284114751620) (lf 1035937872303685684) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388872717) (lf 138000521592844) (lf 44535388872717) (lf 44535388872717)) (node (lf 210014103650366) (lf 792723704303091732) (lf 210014103650366) (lf 210014103650366)) (lf 6862963498122637312024))) (node (node (node (lf 4630814725) (lf 1008900880973791272) (lf 4630814725) (lf 4630814725)) (node (lf 65425170161703) (lf 1116992771199942710) (lf 65425170161703) (lf 65425170161703)) (node (lf 12691900407449987481672) (lf 1130507971215212582) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3440955) (lf 127555698196516) (lf 3440955) (lf 3440955))) (node (node (lf 12013723795) (lf 7114276904) (lf 12013723795) (lf 12013723795)) (node (lf 106115691421873) (lf 8412724209487914467392) (lf 106115691421873) (lf 106115691421873)) (node (lf 9003074085041038983332) (lf 134705745281094) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3482023) (lf 127556101013566) (lf 3482023) (lf 3482023))) (node (node (lf 2214846491) (lf 1008900880974168108) (lf 2214846491) (lf 2214846491)) (node (lf 1646665) (lf 1035944469642133588) (lf 1646665) (lf 1646665)) (node (lf 2056419) (lf 855758701897170952) (lf 2056419) (lf 2056419)) (lf 1116994970222805003)) (node (node (lf 58827831877675) (lf 123151745499188) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062963875027648652) (lf 1130514567077117972) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3211529) (lf 101165136347158) (lf 3211529) (lf 3211529)) (lf 83568923934744))) (node (node (node (lf 40134926016521) (lf 837769590141796392) (lf 40134926016521) (lf 40134926016521)) (node (lf 136902151184567) (lf 900822187169611834) (lf 136902151184567) (lf 136902151184567)) (node (lf 1826911) (lf 1130525563669954602) (lf 1826911) (lf 1826911)) (node (lf 3342661) (lf 96768164036646) (lf 3342661) (lf 3342661))) (node (node (lf 84022336846697872777953286) (lf 954857684640104492) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 5033746499) (lf 8265096218100487585864) (lf 5033746499) (lf 5033746499)) (node (lf 9076870067985174806694) (lf 134706148212846) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3416479) (lf 127558248497246) (lf 3416479) (lf 3416479))) (node (node (lf 87046201075363972919787536) (lf 864791188308672564) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 128107132035271) (lf 1035951066711900256) (lf 128107132035271) (lf 128107132035271)) (node (lf 16712130791) (lf 1071984263790706696) (lf 16712130791) (lf 16712130791)) (lf 1035944469373550603)) (node (node (lf 97318390292645) (lf 7822257256844736544822) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553310987325458780586000) (lf 1130514567211335702) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3178773) (lf 855785094336987158) (lf 3178773) (lf 3178773)) (lf 7822257240352062128152))) (node (node (node (lf 1155085) (lf 1116994970222805032) (lf 1155085) (lf 1155085)) (node (lf 1414162721943142426) (lf 102261695660090) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 140752589668560) (lf 138003608895582) (lf 140752589668560) (lf 140752589668560)) (node (lf 3342673) (lf 1071984265803972646) (lf 3342673) (lf 3342673))) (node (node (lf 48929945346057) (lf 7379535393577343860780) (lf 48929945346057) (lf 48929945346057)) (node (lf 97926090784102505085681668) (lf 9150620998433449492552) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676941) (lf 7231799291609604079624) (lf 15906676941) (lf 15906676941)) (node (lf 819749693805658123) (lf 1071984268622544976) (lf 819749693805658123) (lf 819749693805658123))) (node (node (lf 1351717) (lf 102261695397940) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385855918090) (lf 138001058430984) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1153058410180968632) (lf 909823891147931660) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 136347495776267)) (node (node (lf 1450151) (lf 900819987072614454) (lf 1450151) (lf 1450151)) (node (lf 5704933445) (lf 138004279803930) (lf 5704933445) (lf 5704933445)) (node (lf 3211553) (lf 90165859352608) (lf 3211553) (lf 3211553)) (lf 8412616101106624823320)))) (node (node (node (node (lf 1597603) (lf 9150593950447406153752) (lf 1597603) (lf 1597603)) (node (lf 12550824099) (lf 1035927976699183158) (lf 12550824099) (lf 12550824099)) (node (lf 135254024700054) (lf 134701986906148) (lf 135254024700054) (lf 135254024700054)) (node (lf 3522861) (lf 747687704002871332) (lf 3522861) (lf 3522861))) (node (node (lf 5436088337) (lf 1035940071326973992) (lf 5436088337) (lf 5436088337)) (node (lf 11732417495893935570974) (lf 9150503900445091135552) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 195719848296484) (lf 138004280098878) (lf 195719848296484) (lf 195719848296484)) (node (lf 3424615) (lf 104465416519742) (lf 3424615) (lf 3424615))) (node (node (lf 10404369013426501148682) (lf 7822338316140471222316) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8412670170696942895236) (lf 1117004865827848268) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 811059) (lf 882802293115224072) (lf 811059) (lf 811059)) (lf 136347495333899)) (node (node (lf 10846928731713944436742) (lf 112156226453556) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 114912724082885) (lf 1130525561656688652) (lf 114912724082885) (lf 114912724082885)) (node (lf 141303889002688) (lf 882802293920530452) (lf 141303889002688) (lf 141303889002688)) (lf 774702704831594520))) (node (node (node (lf 13221568645) (lf 100059182432296) (lf 13221568645) (lf 13221568645)) (node (lf 105015777091763) (lf 864793389076840506) (lf 105015777091763) (lf 105015777091763)) (node (lf 6376087579) (lf 1130517866820010022) (lf 6376087579) (lf 6376087579)) (node (lf 3277119) (lf 909817290588504100) (lf 3277119) (lf 3277119))) (node (node (lf 1220629) (lf 1117015860944044072) (lf 1220629) (lf 1220629)) (node (lf 106115557171377) (lf 9150611986836148224064) (lf 106115557171377) (lf 106115557171377)) (node (lf 13208400242012121219110) (lf 1130525565817438282) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3424627) (lf 127556503666756) (lf 3424627) (lf 3424627))) (node (node (lf 2080595991) (lf 1116987273641672748) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852103) (lf 1035951066443415642) (lf 48933703852103) (lf 48933703852103)) (node (lf 1859763) (lf 882780299661443080) (lf 1859763) (lf 1859763)) (lf 918844280247222279)) (node (node (lf 11611234467) (lf 136347495645236) (lf 11611234467) (lf 11611234467)) (node (lf 7449747535) (lf 1130534358286712852) (lf 7449747535) (lf 7449747535)) (node (lf 3178765) (lf 792723704437309462) (lf 3178765) (lf 3178765)) (lf 83569997676568))) (node (node (node (lf 79791760605864921497911300) (lf 100061598367784) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 136352328261814) (lf 8486421110491804434490) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843297) (lf 16845832368) (lf 1843297) (lf 1843297)) (node (lf 3260743) (lf 891813892429758502) (lf 3260743) (lf 3260743))) (node (node (lf 10256632915856606773254) (lf 1035922479140732972) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 15235326147) (lf 1008916274136957000) (lf 15235326147) (lf 15235326147)) (node (lf 136904835899593) (lf 630578720528236552) (lf 136904835899593) (lf 136904835899593)) (node (lf 3441023) (lf 7674737355146901635140) (lf 3441023) (lf 3441023))) (node (node (lf 2885984291) (lf 1008906378532012084) (lf 2885984291) (lf 2885984291)) (node (lf 114912455598217) (lf 9150621013826612281444) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781943) (lf 7453178237092054122508) (lf 16577781943) (lf 16577781943)) (lf 7114276871)) (node (node (lf 130303739125925) (lf 8486340043499488362550) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027423944) (lf 1130534358420930582) (lf 14027423944) (lf 14027423944)) (node (lf 3162391) (lf 855766398478565398) (lf 3162391) (lf 3162391)) (lf 837753100688637976))) (node (node (node (lf 11610988677) (lf 1008911876090232872) (lf 11610988677) (lf 11610988677)) (node (lf 9224227824150620029082) (lf 1026922976736215098) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17181712592) (lf 138004682637422) (lf 17181712592) (lf 17181712592)) (node (lf 3227993) (lf 127555698245674) (lf 3227993) (lf 3227993))) (node (node (lf 48930482233353) (lf 837764095804915756) (lf 48930482233353) (lf 48930482233353)) (node (lf 125907571876035) (lf 8412670172889455689804) (lf 125907571876035) (lf 125907571876035)) (node (lf 1957999) (lf 96766150311944) (lf 1957999) (lf 1957999)) (lf 954857684640038923)) (node (node (lf 55528357437477) (lf 954868679756480564) (lf 55528357437477) (lf 55528357437477)) (node (lf 13691871426) (lf 1130514566271811592) (lf 13691871426) (lf 13691871426)) (node (lf 2056381) (lf 127555697999884) (lf 2056381) (lf 2056381)) (lf 837753097467265048)) (node (node (lf 1564843) (lf 9150485880549023481910) (lf 1564843) (lf 1564843)) (node (lf 5704818709) (lf 138000118136864) (lf 5704818709) (lf 5704818709)) (node (lf 3162407) (lf 91265370996768) (lf 3162407) (lf 3162407)) (lf 918817892907712536))))))
set_option maxRecDepth 524288 in
private def p30675 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d4022819900ca2d92820c2550f1e214c8258f7120a940be2bc88751efe0a6c432857f0af60a4414a8883058e214c12a8be103322f0c817902b175140be3c785270a7202fc06080ef115a2dac204803f20813dfe2bc887520922f840cc902b1f162f0c5d4801520823dfc81750418f1e01940778b6a9eff413481488cb0a963dfc8205049a09a15ec824878f20ba40a4465854b208218cc31d86db0c9a1b1c37185691ee611a422b9058a05f40bc82d504981d641248268bd1209e03e482f824717822d947c5801500c9417e2bc887510ca085c2a9823b0c5a1b5c31a8272a09f413c0cc824701d202b45d3504f978240ac5d24bd197a206645f5502f8dba1b5c31a902ea09341248268883209e417682d86dd0dae18d4820505b916e15ec82b88cb1ee6115c22c905988f622f282bc5270a5e15ec2b9505581da08a2827c57910ea4104319904f0db6232c31090290f1e214c0769053842608a2827d04f10a541362bc88750afe15ec5f68c0703322f4c8248883058e413412d88531196413c828c21304e5413e2bc88750c661b6c363904b10ca3e062a98f80a09b1e3c07980ed16f23f4c5da504b84ae0954465878f0a9603d42b450498af221d47b1902ea08315e48178874a07f0aac2bc9041207d411e2bc9041148d41165f28bed0a7614bc2bc8bc104a608d482089e0a0870ae45f5504185360a544f74f63855a3d8c319503f852e278281ec213044d40ee64a83c5194140e62bc81c7206f006c7c55035815e0492819c217053609ca818c0f301de2ea2817c2730426214a7c0c2131f0140b65f384ed17e53c867908b66a05702bc7c550298af2096c12c82a8a04f010c0985025848e03a2811c213201540168028bc1026e2f0a810c4ed181d3ef60498fbd0c21407e6288f41189d231e28188c6a03b0e045cd8387004a01ea80dc1610976069280cc6c50c05405e07780d6a02b17e42dcc6c50b71404e5bf8f4116f9404602780d8a01f03cc0a8500d878a0f2461e8f4118753f360278fcca017089c7ac8272a0131b6c3194b9b9e820e045cd83a11961401e7b88566a00b04e409f8be0a007188c1135001987a12ec65745c18daa17027ffcbe517e612ec7a08bf09ffb3c043474fa98936148c7d4868e9ff701cc02881611fd206ec3008ff98daa18427fbc0511fd13fd62bc850315013fce2bf8ff100ce040c0974ff18afe00e401d81329fdf0f141e48cae8b57198c04985ab0ba916962d28fed8b9e024a7f5c6c50cb93fa60b081a09fcf31a47f2c4bb05ae0cb27f1c0731fc307fc6254fdf826e04e45f48fdd83322f3a7edc3c507923f666368f4118d13f5e7a08cb49fab00f47964fd3807601927e7cfcf01253f4636285e29f9f178c36285ce9f9b024c2e785a50bc6037a7e5c07100e62f9a0c2cbe9027e2f3a0c0c6d30bbd05f60be8185030223727dac04f1f693e760498f9d0b693f2635685f09f5b041c20f45ff9f5a17fa7e3c4db03293f1636985fe9f871b542f64f27870e3d041d283a1197232b4665805307760b4419c8fbf19aa117422f8f269f831b4c32c4fbf8776014c0a180930b9e169432e83269f7b1b542e645a18b423eee2fa81529f7315fc2bd857905523ede0fc82cc9f6b02a404985cf1f6716942f180d89f6315fc0974faf8bbe3eb636985b49f5717dc2ecc6d50bb13ea636d86ba9f4f027c6654fa587420e022d4c5a90c0d3e8e01c80649f431b74352c6d70d4906662bc8f9e8323064400b81989f3f02d40924f9d8da6172a7cdc3c707863e6665c8f4119853e5e29c84208d6b14442d7c5af0d693e562be85370a4e00f401f84b49f27152c7b685929f23006400f818e9f1f00fc78c4f8d889624fa7c5c57902493c0e2a58f028b671b642d986c71f13152c2b34f878a7214bc20f4f8583f231fa7c1c56104aa039410d824e8c63152418384048b6316c43184f8184e63dfe31985b30d8e159a7accf590c653df62a4857282db05b40b785429ef7151426e856e9ef33d847b6cf6d0db13dde07282509eeb1b1c2d986d91ee7152c2ca4f718d923dbe36b86228b5b1b2c2d6864705593db62d986c70ad13dae05f82289ed3156c2a2859b04ae15ca7b3c54b0ad13d9679880209ec716cc3214f618aa616527afc14d055d18ae36d862a9ebb15241f580cd080d3d6e36c8f598db618827abc21104511afe35f85229eab011c0c94f538b5a18bc11d46258d9a18927a8c5370a523c327a7c14b05653d3627b8311075d3d2e2c8850f0db21b6c3574f498a8e10127a3c015003a0c6a7a2c16902ce3cf27a1c27f03fe3cf21bec2e106f93d0617083848987130c2a145778b3215da79fc59909d50a062bc828705013cf62bc82809e7715642ba4f398516163279bc33f1a8d3cd632f8f338d5a1792264c4c30992150a798c16902d6150a797c5590add3cb61b180689e5715142bb4f2986c201a2793c32707ae19643698672884314bc20e441b884214cc20d4f258af611fa791c4750b193c865bf844717093c7e20e841b0aba3c7278ac2db1e293c761a88f1b85b20cd278cc35f00d13c5e1af80669e2b0e7c1be4f1389f614e42958f11851e1632787c5390a563c36146858c9e17159c24d8f098d921a4636b86909e0f13ec2c64f05816602ec0974f038ace164c3638f018db61b6277fc54f0ad13bf61f683ef00413bee1e883d51629) (ReplayFast.packedGroup 6 0x18b6054813f00e609b411a811b0c5a3f442f74bf797ee2fe20ebc16703ad2fde1368c5a8ca71b143294bf582ce07ba5f0c0ad2049198e320866283bb010c0ee8bd182ce063a5e3c5cd01252f06625826d18c1075e2bc81d7038d2ed6026809500f2017436cc5b90b8518b605480d68c2b01cc0dc460d9f12051e0d78bd90d9d042e2e3814708420154316861503920664026857f0a7614bc7c59055015e04d40ee810b04a60a447818c311806312c0b08fbc82173dfc08586151f121b3c35b860d033606ba0a3c5c7033218b421080550afe14ec297857d028e2ed412981fd0db207c25dac57f0afa07fc5d4c1f903d918b608585c7084218b45d481f918412ea60cc853b0a5e094c0fb8c20974f1b5c80146cb9f1602bc09a462d8b8e18b481b818e8c5b15fc112c047008604d2085c6150b8e108402a85791f121b2c3668647028e0894085825512ee2624311c295055918562e3842100aa051c30a810b04b2274a30ac421028e171c02a810b04b209542bc8ac5150a0a5482442259efe05ec0bb8421028e171c02a810b04aa06642bf853b0a5e15f42bc8f890c2a1b2c10982250d9a291c47f8647055a0a4412981fd0c5a07c40938bae8c2b171c02a81471f121b2436b862303321852316c57d0afe18b236cc127021918b60da81f703d9185611480bf0219042e0cc902b0215051e21086150db2095c155804d0b8e08c42bc8f8b014202bc31687df102e1efc4138213174e05445d48147176a035a0a3c147028a3dcc1398bb98dba18d636b8634976b009c2ef86d30bae112c0614151809a026c09c815101ae2eb67e885f8974f185436c85c703322f3c2e38199084214ec29782b903ee094a5c6c6ad0c251b6630a857f0af60b3429d852f0b8e066436c84208c2b171c31686150fde0ab440b85790fbe15ec322864b0dae193431a86e304e6146c2ca845708b211ec40e462d80aa06645ea45c797d218b45d384210a7614bc2e3803b00ca042408186d983f2093a2e3cb670b8e410c2e3862d084214ec29785790db22f04127825504ae2f8407987df104e3d8c3df46d98b8e18b45d38bb903ee1b645f080ff17e91b662bc87df0c5a10847bf853b0a5e09345f28257035a209c3df8f89042608b67b8822c8c2b15e436c45c783f22fdc3168ba708423dfc293853b0a5e14e40fb824d17ca41140d680ad020a2f8c02380d3080a12ac0c881950392078c0eb815b171a2f9c7e58095004a06ec03c86150d16171a5b1d0410c8d1b663ef82950fdd18b605f8fb0884315fc5e8812f0af615fc210903f208e0a441638bd10c5a3dfc14d8bc70db23e545da8bad20622d8a7cac25b1f711b667ca8f8b01423dfc210862d0db22f1c14d8727207e04ec07680d70bbe1b4c2fa81551f2f117c22e4bc785362f1c2bd857f207e411c148905505912f1e0cc857b0afe40fc823829105922f1c4b2817b041623ca7cac1991f2d30563138bd98d6e183236cc4210c5a0a6c36c4bad8a4e14e45da8065007a00fc7ca8409145e259450b818301822eb236ccbd1084240fc82382910afe15ec1638be1175206645e18bd916d61b640328beb807204d236ccba90a4e15ec29c825b146e101c60a8a1707fa10942148c0b14521b644fe4bd997a20154077810d0f9d2f468158bd097ab2f545b2cbd9178603fc5b24bd981ee03d45b54bd597b230540798b8297a3108481f904717a202fc5f5825b0c5a2f547dcc965146e3d8e1098229192318a432686d11f112f56316829b08412f463168421174a2f045da8bd11fa62d9a5e8c0f717e92ed614d87ce974b02b4074462d884240fc82382910c5a2e945e08bb5015a03a45dcc57f0af604141634bb59f622e9681585270a72101c0cc862d174a15e4210903f208e15ec5368bd112ee03043ef825b150a2f64212842907fa043453e8a5717aa1b661af847e8c5b15e453b862d1eba112c536462d8af21f7c3168be101ea2fd2316d02b0c5a15e43ef8ba901ea2ee2316c57912ee1f7c2938539017e03047b144218af218b4210902f17da40ac5da86d91fbe1f7a36cc57901aa40ac5da8125002a149c2bd85391932101c53683fd19221b6453e810d1e3211fa36cc5270a5e15ec2bc8539084a108c5428a570ade0d4c20f44219f7215e431682a90db23ec40cc842120961f7a210c5790a72096c2108a849ec7101c53646d9a0562fac5f486338af20ae415444219f121b1c36d86d91ee6115c210462d8c5a18cc0bb902312c918ce7f18f630c5a18cc0ff89ef05723dfc2bf857d03da2594479821302f6402a319c62d12ca18b410982730c661b6c3638f8920ae28da7f1cc830c5a25948178f630c5a27bc10982730c661b6c31086c704523e2451b825b0f9e3f7e0788c989f7b3f8c7ef8c4b1fb62dd40dd809b1f79416623f845ca0ab15e4092857f00360054057818f209b078c09a462da09a4154316504d842e154c11d80d5209a3d8436e90558dae18d4819504f86ae0f7a825c19905723e2c00a8065209640c45ba504b9786413c07c8b649ec7412c10b8f62a09b14bc29c84570839412e4b2904984263d8e7b18272a0831b3436545d38ba6024a817cbed03322f4a7bfc57910ea15fc2bd8f7f05220a5414d888310ca0b1c12b82551196214c2a58213205e41048249007a00e08a2824c78f0afe149c29c80bf018203e44568409025e)) (q (ReplayFast.packedGroup 6 0x1686038804d07760d040fd85a51936050c2d045a583f60d041dd8071009a05042d0c0930b9e1b1432e837b864a0c9c19582cf05ae0e148008cc282a305441bd809b180e07e4601437b86f6169408b8bfd0b4231a420a90051fb630fa620c5f502ad30fe038804d0126173c36285e318062f3c607c0a920b516860fc85a097fb054465082070b412e6e1038ca08b4316940a8845d06f6117c02a8c931932301c20a8b65026e2f4c054905b0b42177a5c7cf2508b90dee0a88c0f17fa303c0a88071009a0dec65083c90ce6197436285cf012604dc601437b86f62e3c1e08151022e15fc1038c97187232525c7c151171e0d0c1038c98971f303c038804d171e024c2e786c50cba0c9c16782d7070a31b25c7c151026e081c603437b981e05445fe83410776303c2d2845d08be0544038804d20c632845c7811901262e6c1bd4b8f8a5e0c9429b84d7171d303e0fb815100e201340fd8ca1079219cc32e86c50b9e024c09b81f9180d19ce1e48325009a19cc16782d7070a400462a832a8ce70f240268327065a0d0c25d8c4086f70f2419285cb0b9e1b4c36286730cba0f5c193832b070e0b3c1bd900097fb080c6304ba38a0e3fd25cdc5cf0d8a19741a0804d05ae0c9a5c7cff5097630c20a8c5a50a7614bc2bc829102a2026c04a809d180632941368b8f03ee2e6c6078c0d17fa10540fd82531786306c11a84ed13c12e3e0a8809b012a02745c78c03194a09b402a85370a5e15e419281f703f6329c5d184d71f4a0e0461f83a5097616ac1b38a54994f0c9429b852f0af207ec26b8c0f18362ff4276906e994b07d45ff4c5383ea314a0a8c151194a329c7a08f9903f631a27ccc36b022e15fc7cc83bf173601dc0984ca7994a05441e483bb194e3c9e0fd8c711f4a15fc08b8130994f0e0403881170afe3c9c0984ca582a216941c282db1e8211741c08387059e01c40a0804d0126172c36986730b9e1b1432e8ca50b7e117c80e8cb306960f5a652c04d064e16ae1a1833d194905460a8826d02821694038804d0b56407c6538caf082a2f5c65e80a901ee3eca82fc5e30d8a17bc08d4ca78b4a05442d5901f04da0f141b78ca7040a07dc63f4ca78af20a4429d852f20be07ec7f78ca7188e105411a825313c1417e148857f0a7614bc2bd857918d21054129903f0592291a80fc3250782419c7f745ab82821694038804d0126173c36285e30b56110c657841517ae02a406c80f719793f960268ca70152036407b8cd0998f410c2864ca7997210545ef4b9f828201c45cf45ab82a201c40a0804d0126173c362865d0b9a1b54136844318aa16ac1934c55868632f22d5c5ed00e2003c08d4151828201c40a88f410b56315410081f518d20f2463f4c5586d6045c2bf901f0776314c61ccfa5026116ae1c282db059e3d0402685ab03fa08040fa80930b9e1b1432e8c7f18d20134193832d067a12ec61c45ab870a0b3c1b5804d203e16ac7f24151998e054462a83c9078a417c0fa8c6c98ab05042d28071009a024c2e786c50cba178c65381fd18a241b46278415179602a406c80f718a941b60fe82d71fcb0134193834318a9329e0a880710282013404985cf0d8a178c2d28ca703ea3f9461d8443195e10545cf8bd69877013461d8415179202a406c80f718813dc60268f7118ea2f3c07b80dc9fcb05046368071009a024c2e786c50cba0b5c7f28327068631027f2c2d7009a024c2e786c50cba41b2653c0710282013404985cf0d8a19746288c2d1fca313c20a8ca69fcb01347f241518b4a331c148853b0a5e316c66181fd188e41c47f7836f082a094c5ef903f015208d40a88c1aa0e3316c0fe8c47028201c402680930b9e1b1432e9071197210545cf8bdea0e30b5c838907386863342838c04d064d3f360fa8c5a998f07ec65fc2011895329e5e58b9f815208d47e645a58b4a10fc65f8b9f193607e463b4b9f973e01c40a08ca6973f025404e8b9e994f31dc7a08ca719aa32d41e4804d0126173c362865d03ee335465a83c9009a310c25d832a994f3d0465a833d0682329c78a8cc6a0df12ec5404cbf887e110c65f506d89760cb2650cf85194141ae012807c8b4b16940fd8c769f7f0ee402682d71f7d41a60268fbf86820ca22d2cfbf03f6111c0a1807120ce3d041c08fa5073e0e14167906b0a1a12e4634804d078e1694834506b812a2e5a834c04d0cba0ca419e8c64a0cf07ec6364fbf83f6111c6368f41070a0b3c6388fbf18d141960078326a0c7081c6304fbf80e202741a08fbe973f2e7c7d28cc697472e8c7d28ccaa09306f41bc4f7f989a3dfc62b4fb98b1e3ee22eac5d501252f6e8248bdb088e2f5a830cbdf078a2f5a82fd01f078a316a82ecc9319363d042238c94a0b7013407980d8a0af042c816d02d17f10de62768378a097163c62b43718afe04c20dec26d001e0044090837103794126054811aa08f3d0465f4fef9fde32e41e08cc2a08b172c049504398f6131463450319e82324a7ebcfd7197d40be27683792017003c08e46bd8dae1af429150038c0e1a2c2f380de9fc70a5442b4fb1852e3ec27efc57913d20a6c51f415181e605427dec04d035a00a402d45058a0a28827d9c11b1f6617ba7dcc4ed197d3e6e04d8c0287970f2c7cd4fb18af20a544ec4f95809a03cc06e4f7f8b1e316a31fc6ad0c7d3dc66308235179d) (ReplayFast.packedGroup 6 0x42a0c2c1d7046606641f481d7046e3f641e581d7046609bc03a8579024a02bc0508f9b0332013404985cf0d8a178c0268bcf17660614618437786ee2f7a2d5cc6d189613b463f43e9828a04ec5e143cb8a1a08dc0eb9042846f0c9411b81991f0d08de0eb823382422fa20ebc121021615e40fd81d717da3284092801d046613b41c28c948467329c0ebc1f7024215e40eb82331e820e145f8801d024908ce0eb81fb0242042c026857904660664092801d014202bc0fa83cb046e13b461e8caf17ae2edc0b08235004e03bc65e80db0bbe179436986ad0bae181406181a507fa12e4651833506a6330211bc19918a22f2c0a28236879701345ef8bbf18b6311c65c8145046a009c0778161079633442ef85e50da61ab42eb8605018606941fe84b9195a0cd41a98cd8846f15e409280af01420664090810b009a01d41e284ed185a2ebc5e580ef046a035c2f286ad0ba2024c04d8bfe846707d42d541d783f6048402681d706d60e041c28387003a0b3c16d8f8b17de2fe45f28fff00560cf41e4832d0cb2196c33086d30daa1a2c32785a30c0e0be417b81f50242042c242804d1f962f9c0b08fe92036004c0d6823704660fa47d441d7864a07ec297853903ae066420f41d7864a3fbc090804d17f22f945f985ab09760b5c0eb832d17c619840ae81ad0d16181c0d045ab8242415a1e5c04d17be2efc0c28c4686ef13b45e54185846a405a0abcc5b097630b20a8cfc10b690486090809b180607e4090809b180607dc1bb81510242025404e8157030a0f2c5cc8ca11f4a32542768505116e0ddc0ab8ca102a2048404a809d030a2e647d28c9509da015c5728357193d141661b8ca10a6e14bc26b8c9309762d2a1e5c37702a2048404d857904da29dc1e58f4120420f2c2bc815106ee09b4282886e8b4b1ae42d0c64d0c960aca282c151024202740ab81850af2015c527835719b10f2e2bc815106ee09b40ab85370a5e135c53a815702a215e453b850b0242026c60d43778242026c6018121013632920c2c5370a5e15e46388c971996314c1368a7709da142c65d8a751e8207dc26b415783f63e6c090c157024209bc1bb812102ae09bc102815718c204840a8857f0a7614bc2bd818518d23f641e18c77082a0b2412983799f623f7a0c2c121030a055c1e08f2718d909be7ed8c7e824306140ab81510af231c4090837918fe080c61883cb18d23f640ff8c4b09da29dc45b826f035a31ec62f835715ca016440b9029137a2d3c64882268797080c6188c7f0afe14dc297857d0af20c9425d84d7169629d47f081b509da06dc636893b1f4a07ba1bcc12106ef0a4427f8b9a8243055c0a88071009a31840a0837718fe024c2e685cf0daa1b142f686110cd6178c0908c691fb20de40fe904918950de66308c7f02821684618412182ae31840a08071009a0ddc04985cf0d8a19741bc81fd02410de63398c7e86ef055c630814102a201c402680930b9a1b542f682011782047a090cc4b02420d0c63a418582ae06141dd83b91fb1061628281570b4a0f2c7c28c6900e2045c02683770126050c0c2841518ed0dde2e686d50cd63f847a08c6d02a201c4276837906ee0b4c1e88c6518f60d4c57243cb82ae1694282815100e201346308c6918fe0f2c0a081fd012630c42e786c50bc616862d084151ee116962828157198d14160ab81510a6e14bc19285050b4a080c7c284d7196a30c22d2c1570a0a05442d281fd079516960ab850500e201342d28093028231822d2c5cf0d8a19745fe45a18b1e31da282c20702ae14140a090628a0b0d04282812180e201340ab80930b9e1b1432e85cd0daa17b40da815117820482282c157197d0f2e2bc8bc1079631fa0abc1f702ad0f2e2818a7686f705040a18c9a82af07e40a88157079607ec81d837b20610f2e0ab815100e201341e58c9b180e04dc0fd837b0126324c2e784150d8a2f4c2f18c0e8797055c0a88071009a050c0fd8ca10126173436a85ed0cd60dec6498f41192a07d48178c4c86f732847cc8c3682af16840a8853b0a5e05040ab837b08ba07ec22f83cb0b4a3d0420a825320c23ec42d5900d046a14122d5c0551fca33442ef8b6518361b4c62045a5822e15fc7f78c3919610f2e22e8151022e15e419283c91fde332c1c08f1507b207d42d58bf7149d0dee0fd83cb19aa0f241e290470b49055e0a08071009a310c0fd80930b9e1b1432e85e306f619cc61d8c43028201c4026815103f6024c2e786c50cba178c1bd86730b961b4c2fa845d08be015429d852f173e315c20a825317862f547d8815698af30346598c5581fe054a1bdc04d1fca41cc1bd4c4383f6310c0a08071009a07ec04981510af232647a08c5518ae09b47dc8a7698ab0504038804d0126173436a85ed02a2315264cc1510a6e14bc26b85a5193232d625d8cb49f3314dc29783250976135c65ac503169530fe36a866a8b4316841e68b8e97fb01341a0837a8243419409045a182a201c402685a11f3230fc64d8c9302863d0464a81fb1942024c2e686d50bda19ac5fe8cb49f330ef41dc8fd6987f07ec0388141009a024c2e686d50bda05040a88071187e3f3462bc58f18ad32d61bc8ca783ea313262bc1f518ad310e621858f188d32662e686d50bda05040a8807118ab3f3461fc26d023d2ff60a880712015169665a858f1971))) (q (q (ReplayFast.packedGroup 6 0x169e35d852288ab1a1422a40138b4e004a2d1c5a30025046e09b811a8c07155c7bd45f18ab23df22bbc5450aed17b60258f288963151c258427f8af209fa2b7c5450add101e2a48406895f151c25744b78a8e12da259c547096512d62a384b48817152420544058a921012204c549081115c62a285708aeb15142ba45738a8a15ca141c579050509f62bc827c8bcb0dac0a245e38216404a2efc10517c117760858b8a8baf042c5c145d182162dfa2e7c10b16f517360858b708b57042c5b6450582162d9a210c10b16f10fa627b858c823701c408d437b8c4e0cb635b861c859716741458f0685872e342f841d78c061b1431e418585961614161414583f2024a06fc6410cdd036601e806481af00ec0eb409381be024c08f8f8b033202bc087832c8127024c630809318da035c06f902b01be024c0dc832d01d606140a2804f0b8e15e409280a100d20cdc1bd842101b2179435685d10cbe0fa478c835918163034169832686f708141bd83591fdd108604981b9030a051406f85c700d2013c04981fd0332045c2978539176608142d5842104620de42f2841f0d5a0d642e883e8830b024c7ee80de81af024c630809318da037c04981990a7614bc129857b0afe0b240dc902b065a03ac2e3852700d2035c1b1856f04bd035e0cc81851fba05141f480d701462eca1f4c07507d1035e0a285cf0d8a178c06b823518610de605180ed01ad024e0fb8092823f042c5bb409381be024c64a81f5022e066429d852f04a6108462684ed03f63282049c1f501be066429d852f04a6047c0fd857f0af6024c16383790a09171e01d85cc8a0b06642bf857d0a0a08321bcc579206a171a049c11f065a042404983790b9b15fc5f54379833214bc29c806906ef0d6420f4093823e0cb40848199022e1084293852f0af614e482a83790072024c12f856f06e3046420f4093865a03ac084819904b600e42e68cc106ee051462c84ed177e0dc405180928b9b01a429385370a5e15f408c836109ae12d427145c78afe41341064093830a01d41bb837b0126173c36285e301ae08d461684ed188d14160f881270072043c032447d83063c2a1bcc57f02690cb62bf80651f4600ec09a4185809e01445e4411f822e10840858b7f03f62e2c27681f516e1037e06f81fd023e08142e3411f830a047c6304185823e31b408f81b9065a3fc40c280df023e06e41bc832d08fa3fc428245cb82ca0652282c26d0a6e14bc034836309a22e8c63f447d83fa312a1bdc3b9078a332a196c0df023e15ec0fe837920b2312c1968c7686f3081406f43719f4e306a1b7c331083d0b160858b8884df024c2e886ad0d12116a08fc1f701bf047c06f8be8837b00fc78b411f823e037c6304141807a01a208fc0df18da037c08f857b02162dd46188c0304de31fc2c78c77028200e422e847f030a14bc29c841f02162dd401c82c518bd0506028814100e22e5c04b80930b9e1b1432e8b9f179e10547f3411f8402047a0c2c35900d1047e06f8c6d01be30c406f811f00a206142bd857f059211741b88c4b04da042c5ba8c0318ea00e41bc836f037a0dec0a58c5f0c5a0b145e7437b8af2291c1b68a3b07520f64632850d14720cec821436f8a7614bc2bc83c106de31a4523841504a640fa0dec10b16ea01440a0807101262e7c2e685cf179e1b5436284150bda184432e8c69037a172c1934379807214ec297837904a6039403241858af615fc06f82c903720dc401c853b0a5e31dc223818506f2094c162c10700c906e60858b74823f047c06f8c30830b15fc29d852f0af609341628378823f037c0c2857b06e24164028814100e2312c136816107d2173436a85ed0c2206e40e4837b17b6047a1f4cc710772024c04f8c0286f700e4297857d0a72021c7f983af06aa10620c2c10b030a2dc208dc0a502350616136857b20b20612196c4470b1e0cb20c2c57b08fa042c2bc8f21170a2e045b5846b14e1037e0fa80de82af005c08cc35b00d1037e29b852f0af2037c0fd85c7028204fc1bd8c95186e31346508bd3082a13b426b8c930a0a12ec08c8a8081bf3f2c085857b030a07ec2e381570bae037c5bc8c95194213b41f4845d0bba11fa1f4c10b16f20c9482e83e90bbb0d647f8806881bf14ec29782530af209b406f8c3d17ae330c0288161015208d44f0850b2006069206fc26d0a7614bc129857901be110c53b837709da08d462340df84da15e439089e106ee02a482f80de8baf06147c3415783f6171c29d852f030a094c0858b71189a31446168bcb18b608d41e2815720962e7c5c7835917fe025c5c98233807201a20abc5370a5e313c26b81570886287a0c2c18503f608cc2e343e99936301c2bd847d192e11ac5a0432d99aa15ec1f44233865a15fc7f8823287d311f41f48cca8b8f40b42e345cb866e3fca1f4c57904da163c538846b18350cb608585370a5e15e45b78b7916fe2e2c13684ed14ee3c8420a84d720de2df20c2cc5103f6316c1e28c2d00a2042c5b88fcb0afe2ffc0c28093012e2e4c01c8233825e075e0818064830b316c1e28c2d00a2173c362865d1efe105462782d702ae0cb2090c6ad0bb9042e0858579079608ca085c1210216075c0c281ff040e16aa119c23303af07e40c2c1d718c2075c0c2857904660f2e0928237803a0e120c2c3cb030a07f40eb81210b56) (ReplayFast.packedGroup 6 0x1aa33dc55b09ca15ba28ec2f30cf6100428e8521093a330c114467b8cf219ec32c862918793e8628f822a9f370bcc7ccc48509313e1e2b0841c845b3e1c32c849b0a32147c11685669f0f189c367822b0a36159a7bfc4ef1f4216427bec2071f093de635885169ee3162c098812f0082021a78cc48b1e313d4e2b08418985b18943398c2d04513d462818c41890a31042774f458a0212242774f43851e13ec04281ee861f0bfc18780209e7b0a5c1574f3b9c9639842768e6a9e6f19cc3594f2f8b361a02794c48b1e4f0cc426a4f218b3615c278cc4db095d3c5e0bf849e9d7b0f442874cd99e02164a66ac22919a318a436885689997151c27c858c998f126c661c6590c4d0dbe2ae836e9983189481e4cbf85363c0a65ec6c91ede40f265dd0410acd32d6242849a99670db427a4cb18cd618e2657c48b0a8516c62d88566995b3d4c36f46d9847616c62d886d08d13009402e86d90d11329e1468130994b0a341634ca38b1604c264fc5590ae5326e2ac859b0ae532660228086992f22a444b82f1111132560b881730a85324e147808698ff03dc06e4c7b83b2021a63bc5510b2531d675e83471d9d31c624f8c6d9e12159a634c32f00413196242849c98c3144462fc5af0d9d05460a8832698b7166462cc55904ba15ca62bc025071a01ea629c04701a529d601a8a74989f0d241fe8438989b02e40924c4b80960082623c4910abe150a621c1391f9e037261cc4f1186f0a440da827c981b14642c84be98c4a191a5efc2a1043209f25e7c29b1ef12f0604281348ee7141c28847718a0e0f547a5476b8906126a3b2c4bf0c821a3a3aec0f91a6d1d5e2cd858c8e9b140c2c9432386461dac3ae807500e61dc427984850d4e19cc24c844b05da311a3a3c5990d010c8e5ef8765181a1dcc2cc83230e67137c3404719880a14f4257470987b211fa1cec25b0ae50c8e6068773064616641ce46ef85c20cd21cecbdf0ec90c8e19187190e110c8e377839d181a1dcc2a283230ed613e42c68c370a7210143ab43238e8e1bbc60687730a8a01d403787330b1a13ec3a6877105e20c8a399c39d0e8e14e4621840505e61d5a38cc07500de01cc0e886170cae2fa2377cc39017e01bc03986ef0e321ccc3138621065a40245e0870902f6074a399d053045e1ccc0bd8bce988f2e043ab439d873a30dc3ab83110ed60bb4621c771090a2ecc620c4990ce61a9a61ec22b0ce3147c24e439d8e9a11343ae432387a22ecc338839c86330c6400c8322987716bc28b4c3997ee1d5c61bc44b0eb930c631c832d03a130b628f8498981b3e2436486a51819306e14a8274981f01bc03981d0981b01d40398be8981715841274c078616102a601c59d08ed2ffe22b859097fb084414b823a97ef0fac2034bef8cae185a5f6c31109692fae31b862520a52fa63b884f38a0613ca338c6570ce12f8e2b080e508392f86247802087d3151c1f44bdf88921d725edc0d108112f5e247848d00412f060388073050e2f025e9c2870b192f3e143870897972d8c1574bc9819a101a5e1c30b08092f063998719176f084c13b4bb380ea01cc5d94bb5a0821a9a5d9c48509e92ebe00a818e97470e041c282db076d2e7e02381949737170432d4b998a8e06525cbc02b067a0ca40a8c15100b92e4e27d83b496e301e45b88152971f00fc7944b8d820a03a25c5c09900620e5c03e4b89810a04c25c2c02900bd0b9624a854285c70b94171854297070b7418d4b8187d61012369c1e70da5067e0ae8fbd0bfe067a5bfc4ab09d50afe15f858c96fb1b6403d46db80761b6a15ec2bd0b192dee1f5863096f311cc1eb4b7785a20c9a5bac15300f62dc62e085f696df176c2e14b6d842609c25b5c39700f52d9e1138b659ede191415641eb88e6054a0f4c1eb03d2163215dc2bb0b192d2e00f831c950318441c382f893c3027c4f04a7587fa030a51dcf45031d278623987218cd23eea36dc10900c9004e0908012832f3cc40cb46d78b4e188205bc247016d1b5616883288da70eac04346cd827e02a480846c5805a01e2361c2d906a60c7a360c30909ee3d4425746bf8956064235dc3a9010d1ade16c831e8d5b3f4480846a98c960aba16ec2df05ba150a351c04303d60eb404340b7a04a02dc79e82a88d430d6c0a0469f8ac2094a31fc5610499184e309863f053d1a6e0378bb48d2b151479d46938af23d0a1bcc13906f11a3609c905a8d170eec834468980de41aa342c047031d1a0e1a58f3680bf013402f405b809a016a02ec04d00b901860268060833f01440cf407d80de01f20ddc07303750476038811c8653014c194407980de01e21bac07506e90c9e02983268657014c19541a380a2068a0d2c0510349068602881a081b7013c06d40dd809e03721b9c07506e501ee037807a8d031514797467f8d9a1afa33bc6cd0d3d18be366862e8c171b3430545eb8d9a17aa339c6cd0d25186636b86188cdf1b1433f45db8d8a176a334c6d32089193636986688c971934325463b8c9a18ea314c64d0c51187e326861e8c1f193430746678d1a199a335c6b70d51199635b86a08cbb1adc33246598d6e1a522d3c6db0b4d195e36d86a28c831b6c34d44558c821152328c6410d0518f632086768c5b190432b461d8d5a1a022fdc6ad0bf5168e36a85a28c231b5432845238d86148a303c6c10a45)) (q (ReplayFast.packedGroup 6 0x157c2498542a2fb2d242248b54a2f706240c1883ca2f326848bbc44d136d45be29e853322dd45d64dc844913812a668ba8a99089a2ab28bac44908a22a5a8b9cb11089a2cf28b8c189106945be0d384d6a2db08645f9422b8c4a19cc1159159093945ae202916985da31b28b3cf090ac94596024831c997732ec7a25163817e3d5a8b0c2ed017e45728afc17b117545768918c64a2b7157483c515985da02fc2044cc7998e08ba8abc21922ab0a9c13e51538abe41e28a8c04b008e10228a7cb25089a2c028a6c5450af208642ad8542a297189488a5149941e1124508514792561124496514582f6073a2d6c5ad0acd450e0c49141852e2d9a636cc6d1f3144fe0c488f2905f06240c1882ea27b112c2298b08a277112c229899e8ce319c411351398896113c5a051378a1615442c8513582fe3c2a899c44b089e26da898c44b08a6113c583512f82f622a2896c42b0a3944ae10c8bdf0542156c12b81fd049944a62ad82570499190632086c6a24f120c2a68f0a97c312dc258831517c144960c18832a247330c11751219fd243b2809c53f0d2532be2b08cae87ef12141088553222a189c31086590b4e0fdc6324eff8312404c77f511f8ad21b243488f6f18ca0ffc117511d97d208ba88dcc370b2544662a68566a22f062488ac211044d444e1e68476a223060c3b546a98d521b8a887c297141d404e1089012a21b122c885c55d0a850b9e1738384a2130e7c20283ed0709441e829822904222772882d0c90ad1440e77e8405080e0b6c06480208fef1fdc40dcae9086a206a3fbc42f08661fda880c31317b543fe1458756a03f407c25b4bb7822e2eda87ec01d0032034a87dc449154543e61488238a1ef084411550f58612405a879c0c1045143c62a285990b1943be072841aa1db154c14b8592a1d702fc08b8132a1d3157426b502d8912153481650e79eb22db2872c17302ce12c2871c01f07094386212842915d9437e1848f18a1bb0a5c4b250db81aa106a65dc54b19761a9a86cc449137d435e1748384a09b136482650d58d4a434e358850ea1a30f542874ff18aa23fc2867c485213543362ac841889a3155c26850cb8a0e2cda2c7c58f1d3d432680d86c8a18f008411090c587e6150a861cbe905654306242847c98eb31d469850bf8032065285ec5250b1942ee0fa82c88eaf15143ab50b9976e3d6481e4f759eea15a285bc5031f2542d63148228a05f40bc77f50b389e6140c858c66b0dc2164a857c315215b063425a50a38a0e31da834c54b1e15417e2ae84e8976b2ed42794ccd86ae135c2714c179772164a609cc1308ce11cc60b4c13982611ac6664fdd884610944cd4fb98af23ee25e7c553179d2dc604b8b709f4f025c83444bd8aa212f262ac09d1fb919b6169866c97f3026c62a4bf38a923e9a5b5c09916d51a6e012869a97e300b482f4be7852e3d825c6c0b517190de6027837897cb01c403a8bf31e822fc40398be703fa2f941008bf90a6e14bc85150ab8b32327a854c25b1935429e0388073176d42962c18476a14712ec26b8322a1431c2c27c876ca13f13642b7509d8432093284dc18309354266281850ea1271c7428190930dea01d40378073212f074430b90958cae13ca849c4f90e2e1c745d990918d4a423e3588510a11b05fc3b5508b803600540ca41ab82ca06aa844c2e30669421e29f84d4a10b145c62f856aa08715041284faf9f5e0172775c16103493b2e7658ed909da39fa57ac5070a062bd2341ceeb1a9e1a0c6a84eeba0863baa841c2f505e6221a840c49f20ff3cdc288507d8176049283dc0391e59064e0b38192a0f3150c16e9077892600827b6c54b1ed941d62628334a0e702d48125071815a090c5c6506f8aba1342836c5070b261b7c31786770472147c25f476589061dac2838764a0d700fc1b080669f6315342418fb10acd40b681685669edb3db42c85069805a2dd2833c0bf17ed41962d6856aa0c7166423f50618272028c808505f812e01ea82ec02d0185416e2ed85eea0b300b404b8b6ea0af14f4204505598be143a826c48b095d412e367856a857f0b0415f44bd8a0e12f2824c507052e31da823c59d08f541161a08ece9d830d2c760504386860d04779503f831240ee11790359986127a0cfc1ad033d40c67ba8f888ba317942e8502f8d923dbc7ab4eeb9dd20d2c775502d8b4e1b1a815c48b0961408629e8531083d407e27584e9091612d280ec4830931406e7b7822e9887152c2c84235846a310a80bc4fb010a0eda7dac13f1f69404e5d386c8a01b062424f4b6f80f62dbc061500b8056017417c86110b6d2e6e5cd807a9e43156c12b8f2096cf08445b34b9785a22e5a36bc6d7044d40160d68d24a0071dac800ccc3044d3ffe6e08d0d01e637da7fac0fd1b2d3fce1f5841e99e734c407a8cf297a715e45e94ff18a0e16427f7c2971ec23fa6156864b0dc52f061478bc09fcf06b47114fe589f212da7f0c1ad1a9d3f7e24584d49fbb16ec32f8341064e001c02e4fdb8a7a15040ba4fd9817202c40974fd784320a1c13f4fcf85a20cec1934fcd880a034a7e5c03900cd19b61dc838906e60bdc329866c9f7b0e947ddc2db06fd3ee6144858c85d30fc417485429f670a3c098903502692f7e1428bde9f631b2434884989f5315e4142858c9f4f0fac2b085429e73167479c4c3d8076) (ReplayFast.packedGroup 6 0xbae1f8832f05d539be28886b11cde1aba907c3f10a8547268e48cbaa2070dac17683ae9cdf1a947808c7682b7056c88186799cde100622784491355056e0ad867908013ab68f988ea9bff3ab44024811808a04ca200c811220610046ff8afca38b2a8428191c4a41b0c3c2574ef98a0643b2200c40110221434281820d1d6510062009103235537fe0ad855709160a2427b82bf096212bc18191ed243a059410384d296cf07f4122827c902337fc0ad8fb90ada204426c850d16cd3ac628b851107aa2bd261cc5030a212d9e10685031d2d20462009103102211442278b0290231004881815b09b23ee42b6844f0a1a083459b85071d2d19e62cd8fb91bfd10060ad91030802166c7dc8afc8803440c57e815b051213dc15f8fb91872112c89c8aad0a06484c33c84af09620c0c0bb8ef90802479c13e8a1b05222d9a200c2bf242613dc7dc8679095e0c2456f855b080215d412c842b102119e626c856d041a143474b4401857e484c75884010d6a19e2200c55b04320afc27b914d07ca12bc25882ed060610048f680c102ca204412c8f769d631364106850d1d6130e61449103165a2a8c28185110d5e3c048769149043248342cbc6b10d5e1a9478085910b2e146461c520d8432440c59682890a062c8421e851124131ac435786a51e0213cc61b91baa40f160c16652018a06154c2c851fd8a0616ce2d98c429edb122c7b64f278aba3c9a8e9d11502f622e2898c20520dd404e2c184b69fbb05ec45b4f83891612ca7b6c33120dd3ab60a682b29cdf483c4d6469f81ca1a7a712cbdf03fa0a848e94e1f802e007c18d415b82b637fe8818afda2622bf4228844915f532be2a38cae958f2b1c2288ad683af075c40f4a3b884a10a421687f48b1f112c2278a1a84ff154c2c9415b89ee0a240ad9013057e28ec25a920d06060afc151827e82b7483427b82bf02b6484c25882890546487215fc4f70032020418a83b482b74844909921f09560c2488184e902b63f7489989ab136626d44d6850308b23db20add10302b60a7e90591fa83af109c2158aee82b7484c14483032402151c27b920d0aba048c8fe845d0a8209f48f681b509720c24881858f02b6075c8e090e083af0a7c90b8f890d9218647b781d7085e44544fa429f8a8215741298f830822135c27f8f890d921b1c30c8f0103ae310c21984591009056e0ad91c12271056e091815b0ad61b247b791490422481c11341d7925a48240e7415b82b60aac144857904d208c484e8f83057e034c09a83a91d5a05240eb8e6f1c3e37fc235920883af06940eb829e8b1f151c27b920d0612440c2bc92190b1e485c71a82bf1c49485e904842f242d163e2bc8eb5057e3c0c2c79030a43f13dc14484b5243b2f440c7821f04f941b62a9906ca43728ac21189fea433486c90c90e0a43742dc89c52198a063c0a90bc88902f6244a90ac2110a9e08e2909c48f091a47b2908c2a32419483e22589b6a41b167c7dc520b889e112c5a15209914e05ec4965207a28e05ec4528449114d09fe14491e704fd47ee8fd8b2e9fbb3f744cd89c7084626d27eed2071fba10bc4c75207932610a44d65205942210a44fc5203855e19147b791151446112451550e5889e112c556481f903e1ff4211880e9df343948f64e179de6385c2358ef8a40307f48ffd1e704f947f62a391a6a3f7112459451f987a60f544c651f7a3de45e28fac4890a0213c28f9c5030aa63d2a8f8c3d30a1d417e82f8542a3df1144224899ea3db0a248f391eb804247a60918692a3cf087c1108020a3cb123c0ba51e387aa145a8efc4510892280a1dac385076947568de89369f57030c7d58152a397140c6215103a206477c5c091e32396463c8c1830b23a9472e8e5910323be2e048f191c12305478e18b830507d6156420380c9004247862a38579043e123c2a151df9e9a47765bd83e2a3b73d7440c51d5889211448ea8ac90a060f5482ad0551ecd31de244850b187231da3f8cf5d0fe14766219842f1eba1fea8ebc4d90ae947562198f5d0ffd474e2b0909c9ed7033409a452187ca14847b551d19fd2164a8e7c17b044d473628186c90d8e1a9478084f3087a310a8e5cb4117020c4433851c99f121b1c780843d226d471e245916ca38b283c8879120a1bf13dc86f4fb98a8e13dc7dc51c3a1da0a5c7f44afd9642113457e5103a32a440a8e0c503237f31847c44f6b9ed61022502ca1b089a28128dec44d1245191e144861b0c8e0ab4148827d026a06d403b81d0a377140c27791b98a32164a8dbc2890c3646d60ea80770269440e1c1801f0032440a8d9c183107546c60c4919307fe08b28d7c17b222946b627f8510a35346a48d5c44f08922c9a8d4d1391659469e2bc8021043e41e28d2c59b1f51468e4a28b53234306248cfc54b174d46761888404a33711245a750cd87d643328cccab3127a2d1c510919783122d9a8cac31117012e9e7c48f0b0d92147c5d35193831231c480691918a364002864d0c90ad5207640e918f88a2462e2248b0c903b2d04338c44d162515a64a28b53031215a42038631019a2bb421a881c8ad3462c2b480bf0d9210243488f6f05da19c28c6c0cd0815462e5ad9105138945b62bc916ca31311442248b08a30f06240c18836a30b06248ae5183a30611342248b14a3072d0c2288b0ea303288c14b8ab4a2ff)))) (q (q (q (ReplayFast.packedGroup 6 0x88661b82ac843f087c11089c502e62d6c0ad91a2844347040b9821f0802271c1108947043208aa23ec3010809088611091fb043e11f2110d1fb043e100410c88db12be153c632421f8802088410f854102e612742b487a1080e101406680d11246476417e91e69247209c010843105fa2be23d0c49d080208643d089230892250e5108eff1279248e24e817323351e8624e86d7889226f22b4d1ab093b47042b48401043205cc24e8189089248f4511456982e6436224ec449127d08ae515855303122d0c2428211093a08ac21d9200893b121436b4401a23e4614200817302b612745a08b5b07d61134589854b0ad1127624e911f230a10042a4857907d63d742a59191126e1e848de821111de113449191012392454c4a151bd87d646f2901c1891e1546f6901891716f646f2901c43518da456466a5191893a12148c281891e16464424d449da30a10040b989470312447c2a4918f051215e41f5849d23061a9c36f910118ee2d6483bc55d0a8612462489076a23f4614200911f128a06248cf91faa23f10048c291fb08fb12142a5847d230e447c45351858802271420088db230a152c632cc65109946162008173138d10062248400a26b3d743d34f75836a1a949274c65890a44d2338c54b1ee9100663284011eba0fac338920308662fdc202879f102e02fc1769184a40719c46329203234224f2901c67118ca12148b891eda096126a338c4011eba319446c89bd0f6e10cc425817f0ce1476e22788a488033194200854b2356113c242847d1149454e623917f23d92e9e0c48ba6a28f145c23882b298cb1124632449d8ce618941178227017e147c24e840898cb47ec2a481730af231941f589bf127e2d3c0c4923d14462f7c2b088b9192a2fdc49f81890a9215e405f80d1045e47b43138c470cb2451a632d1fb0a9205cc8c782890af2476c1f589bf127e2d3c0c49203017e10241768c650d1e3c0432b8c7723062d348809152a4070fac905422b8dba1b7c11586bca3b747ec0b989bf127e2ad48ed918103120534901520b880a0bb48ae41978096065a8fdc173241647ea33fc2110aa619fa92dc50309e1496630c8644a4ab0fc4248910aa3f705cc8fd52438a7e41ba91fc9d3158a465c51b504b8cb2412a338c6710ad5451e8468b4ca23f447c784c3f907f645726ffc5650ce33c2465a41738ce237fc0ad8173247e451c595523f8ce237fc0ad917882e719c46ff815b02e645ca8bcc44b167905ce6ff815b0ce22d4c2a282890af22cf48bc8a250432463c281844b16560fac8b68b8122020b7c8a991ed16a205cc2a8827d0a220a4466cccd90d5d45e63388dff02b62adc5a9911d852e140c8904b5780b206ca338cdff223a2d043388dff223a25144e281890a8a44e4596855907d62e045fb910105da0c0406491a716ae141c840511da47e37fc57e91d5223a45e2896c0c1225948fe2ac8dff0a8a48fc46d89370a06112c49683eb1702440420382ed060202fc06491a7128630b47a885510dbe10f42c8523f8ab212146ff854502b6490c7ae83eb17022dec880840705da0c04064923f024e469c281922301d219ec2c18f990d1e1a4432b86b109de143c1b583cd0765490e921844b0a0626b40c491e8a48726dc0c4850323d147be49b844b125947a683f8cb48daf084436b518f851247a28a5c89b089a22c2895c081026937fe895815b1bfe491c8a3c59b0a8a056c7d4925509f944ae6ff912b0b36056c8f79147235649548c751478892451c8b88eb0a28f1124227859b2292451c8a5821103121acc281900321a22c943019242a1e70844879514b9256452c50751ef82b637fc2cd91ef24aa1002115c3e5045545c60c19170a29706248a552258312489292bc117025d49562a2855916f60fac5c091010ade2fdc18084e50192469a922c1832489199e02c86671e2d48ee425855302fe48ea922c5532477140c2c891619ffa32d26ffc15b1bfe45848c44c0d981a13c28b0c4491bfe11448c791ef15fa248488ec1891d6137fe6ff815b223a3d74923511d9bfe056c91d844910262d1c281814d056619242d792470a262dec1ea8ae09d632e048b08bf69bff11246ff88d9127a140c758844f12553ac65bd8b8117ee245417680bf21a230b43594dff9bfe3d7422789ab164e140c28892450d6137fe92b844f1bfe26f440b8b27031205345fb82b3017e44726ffc5590a8a37fc5bd83eb17022fdc06480d105da0c048d392551d6137fe4d58dff248a191292bc4491566140c92b844f1541495e5bd8b8115160bb486892559e6e3e6291fc2891702034491f8692893b0bb424e5253889e451a928cbe71eb73d6c88a50b1a162493e24284f0a493492465a524d84b215ca925c189201a074c924c61f0d31491e2278449164549163488189196a46aa921c44f08922b523bdc17f0ef54906880923f8602479a91ed115198632d291dc449155d48e60c49001a00232d22d2c5a50a2d48de28b9235a4320ab2919cf370a2d3d7e7af8be9045146de5a3893d093e19cc8db523189121554280922f833a12fa916c307231948ae1768b80a4533d743df469795ca205c49e80c103121472333c6970cce0d3a913c183244b0844801522388ba1072910c12f02620104069521f8a063b5290ec43115b948662d78648a42f10ac4c95213829a1e7a908c507237d) (ReplayFast.packedGroup 6 0x9644068191041a22b459b860315b601640d98d0b0c1630f43234b378a1a2cdc2838e32a3230fe48c95175a34225fa632cc65045a0fe48b5cf9922bb1a443588c38a26b145c722c3cd08fd3196291821918c9331e0c48cc697472e8c1d94523845a056c2918e450c62457488f891b086a44d28aec22d0a4639140ad8631223e152c5d38999086a48a288fc54b1ef70fac8b54e458a4608b47bd91431c8a140c482911f11d53dee291822d02b645747bd8429234245d44cc845707b211e28bad1c91311457672284850a96480c4bf895b22b7140c88fc2971e05444e36e8f098d223e62722c54b134f0fe4636459788961fa2291c9a71c8a0a24291920b2226165c8ba49a7934e3c240ad49a7934e447c8a1d1b71265447e0ad84012286112c88f514391ae23ac1089190934f056c4d38f099eba316a4d3c15b0b3208b44d38f0922864762784c15b0b3246640c48f08934f056c1448f7b238a464410785968f4f157426943f788561e9a116c15b051215e41fb8549045a16742c689a709f942ee81a8226934f0fdc11687a18af2056c2a482890b3a47ec2c6467f874e2e02116c3f7217619fc2a08405080e269c3d0822ca09703a420f49a787ee42ec33f8541080a1e84176856b0d921a447cc89a6a0832b442268ae4845b02fc825822d0312249c226893c8cff42ec1fb867f2082102c176856b0d921a447cc849f201a46ca820c3f701a2410414485490af20fac2b08bf3080a454c16f9154a0830fdc85d867f0ad6412c3648f6f20ce44fa7b3d22b1f3119fe85d83f71ece19fa4d3c9bd089a269a7b3d04b131223847b386cf208216bc2888507139e191c2a480d107d6454a825c48507d61014176904b093119fe85d867f12ca26242a785650da2192c86e82ac8cff19fc85d4631860e0f6431883ed08fe160c1c283aea27f08a41178211227d13d60da84f4a1770fdc2a482890af242ec10c918f17ee0fac2b08bf301a2101416e91a722ab125464a9154a17748241fb915b17ee0fac05f840505da391490f917522ba113485d521f937e11344d4515b9c8a15242bc920b231e2fdc1f58f5d01a21014130915b0a1a487a905c54124821012904c15b051215e487884fd0b320fdc8fdcb81074e11fa8ecc98919aa25928dec819089a200a722ca37158a0a5c72244f586d613d28a9c57922a5444e2cb89be9c8b48fc4a94e3f84ce0942710ce211c7e13b472250bba22624a27c9c48509dd3bfe0ad89438b3a0a245ef82a121750fde1fb8f93043246f44a191d908963bfa8ecc44b136547267f78964a37b199c1fb51978896114c5864943928626f277fc9331dfe285a7c9c3f7232e19fc7c951b7889624f28d8c44b137919fe144867ea32f199c4d991a112653e4e22589bd236224f27bfc5af18713dd614b82ac8cff140c7c98f6705221b247ba827c8ccf140c6308f6682e70bd40b943f787ee199c10f8219232e10ec49190d302b510ee59d89b514322ca424285530a0619fc220843b1efd19fe281867f0d4e1b7c277843d2401465e10c85238a461a5c2259175956a24fc5119181232d1a5e22589be8a4724d459d89b514322aac59484850a45199e0ad82890af243c427e815b043245d433391b7215210040c8806d237a112c34b51bd95b624cc40688ad0312016468651b7a2863dea333c599136623844b28cd5131242a4200847f0f7e214c4cc83cd0ccd45d60ad82190b320a242bc90f1041e100423f847b079a0eac22b8135017e468c756923922e93ab691c8eaca347466c22588d9247625728cdd1f312b5447e476911f122a140c7cd8ffd21d94666225898119aa25728c8c59923224004892c189224946464bf8cd512b5450e2258ab314420a5c8cc4f7b955224cc4d99143142d0fde1fb8f7b043d444e0bf88a29ef7056c144857909fa43c21fbcf7b07ed435e4918b3a8a3b030428e50d38896140c7c683cd07b22b9c7cd90818d22434a7c6c59d08fd0fde889892322263e34889844b2226056c4df81890a060fdc511856121022b9c1ec90d6a1030bcc84050d7937e062486b80772492075286bc15b0af211fc2c1858121ae0eca889c9351676140c5a188ae8a4706242a9911724a20844314843b0a453dee144815b0b323dec15190d9a17609f27bdc15b0af20a248788f7b041a436488983d9074e3a8c179918588962b92889d06302b543660ad8579051208342cc90f121b20f641d583a7026a02fc88991758896236448a91710a39447e2258906a227112c75182f316a2222a86cc47f02b5199e17986669ef73194499820d032222b40bf8e2e99ab0a5c7f7923708ae444a632c28918ca165e2cb8c3898cb24ac4528b518a062d0e0bf91e89247112c5a7481b8dbe16522cbc5030b2e10f49044569927a46dc0c489bc893b155c2cc8f7a88031664384439d8b320e7210fc21f08961134582421f9652114c587417385e62b4a0adc15b02e6087c2008b550ad212748b98f5d16f6206a2b4c21f02b610040b98b55093a15a42a0820f04322704512854f19aa02fc20491730f4315049204569893a152410f815b08022d4c0b98b550af2463c59e844d16220fac88091c920ee2d4224ec21f02b610048bc8b2a8803087c0b9815b080211248c4893922ea0fac7ae8b7b2202204c0c888b309d601ac570817b00b2343a200c21f02b6491a115c4511631)) (q (ReplayFast.packedGroup 6 0xa6c53752c78f8206244114825904a03044e852c58abe094a961c213036e09da3d3c7a721d24b0619884eaa2c345843a652bf8306191a917c555245d4af660a918ea493492490152bb8a923c4295cc17f19694ade0e182809697005c5a552b58306467a959c4f909614ac61e88516a1b343640105233a466127a957c45721994ab669392ab9cb206b47184ea787760efc75352a987d61584072841ea54f11646214fab814604e47d552a58072021a467c043010d20b647e88cf030620b2951d19905b6024a950cbf70092101294fc29b042e09c2778c54f0acd3b9627b84b6948b141c2a88f4a93db291414d89ec8bab04ec04f85d49cdb39b477284bb1de14a764628855031220f24e6c17b02fe273262fcc5f0a2d2336466896102f623c2466c18302fe23326edc02900b933ce67980ff01e6376a6e0cdc101fe03cc6e84dc1a53a33c2677ccef01fe370294ec0f51a4933be68680f519dd4a6e7988b9ea53316ec30e8438a52f0b5c1e08328a52b009402e4273842e09ca949c1f517be098a948c07300e2356a5d3c01f003a2e9a947cf8f08fd18b631685c8a51b00f40ca818f251713e425741eb813e07aa944c48b09b212c2943c03b01a54a161cc81d49fd33fa48514b79867e2de2941c04f00a208f2940c0e502253f0e071841e8d0f150429a841c88b7116c08e8fc30d0d49fe281908119693cde1e882f10a1e3cdc24c527d9dfa101230ac6650dc1184e1f9841e84d709540c2416384d6058c3098614a1ab4354277527b87420f8293cc5990add49de25d8ec4995b154c6568f60a4eb0f1c7e7527387820b5c1935271814a04dc08e526f88d204f45fc526d87fa0bda6e0c0f31b810abe14b8be70dc6192c23782ae98bf317c2b345219ede084c29085a6a4d7344c25d8d2c8d6b1ad4370526989f2415c25a47658aa21d9262ac3bb18a941860769060972702145c950af89f642ba5f6c4f717d9499e2cc847a8d8b025c362522989f248a2926c55b0b32493265cccb91f0a427e7a080928d5b03c4356423580a208d27fac1ad1fe92dbe0168b6e9e67155c84f468d87fa0bea0a8c34700560172001c0f318aa0d04799868d001e000c0a84fb580e23ed2861d0c320a549962258a20a4c7012418d4bcb9796159a870d0e115b610bc5965261807e01aa92fc29523a14976073919aa4a3039c12850d990d243625f1c0e517c649162a08c0a817b479c01080c502460fcc05e51c9a3922a5c2298aa0a4830a544b5523f851a04d291ec50b13612b1e563844f08a62b2a8c8c55f09a932f68c88cbc87df0fbc092523b8706024a914c48f031612c290fc135026202bc629521d843a049290dcb390a162cea05ec0e301793d6e10c8f5aa41f1584907520b819a04b483e8406a413063c0b28f5aa40b06dc60d5203836e073a8fdc45708f539fe71b8d7f039639fa89dd13b23b326ac226899ca393112c2268a9487270e4c277519382f6464a52dca5b14e2113452e4a5b8892114452d510187d64402862c55d2189471614a9192a36f0a4415651b3824a04c28d8c24d0d3e099a8c2c6cb0b1936f602584ae96d700c45b54d9582ce071a05ac0b501d12ebe00d8bae8d971b2c0984d9185b60082683cd0714a210a45334d07884a461267cc383091a0b6c25a4ce999f2365467480f31b2133e60778cf901f236f2077c0ed01de341a89fd13f11c5468e27681baa3370cd420f5199870a024a8c8d205085e46425fec55317f9464e1568be9207946464fa89f9084a27fa3d0c1b70f4116562af88690a8502ce05985949fc70a544ea4859804e017240fc81f1fc621628c7c17b035d46162178a4ca2ab05ec81e515395560a5453751438486107a89fc979036e274a86cc5612189435e48b8425122521a610d88688d77011435d4bb9923a251c211893495af3d7413349f181c20432434c21d0041207e14b829b10d11fce40f87f308662b5a40fc42d084a1fd22caca49053627c20ebc1d7103e48745974275852a16545dc8274a1a70c3c7f3c56107e608742a14f779dfa008406484069eb715847bb4ead810a0eca65ed21b143131967268fe71a352e9e11182dc966f01240694923947a0a6c4f340b3852e0a544f140b1816202cc2a1480d84b209323d0d03d052a439a323ccbd1f11148e7ad90ec87f3406c35843f792ae0a6c4b4422d87f23bfc0ad822d07f2167423f83d90f420fdc291854b0ad210a44d98ba71265148e0ad859d08f6115c23f83cd0f420a24291842923360a8c86c820f1d59148e0ad859d08f6115c23f83d9079a1e84144843b21b2083c8d192390a4515ce2818f4a88770a4481843f7845a0fe43d0843b21ae056c2ce847f07b21e84144857921e242a41d58135017e15a42b9864707ee24ca323c189227e189c32c8bd9201a0bcc1a481b3115915ce4d9842b0f7d15a68c28ada8877056c11683f90f4215a4869843a8ad3056c2ce847b08ae11fc1ec83cd0f420a2485482a3059207d413e820f23463ab491c852308561e5492287788a4747cc47343f98a460fe42a48289043215e45fb83eb0ac22fcc068840522a60c048aa43f998ca450c1168c6507f215a48c891b08ad3152c5d389b287f3148c2b08c650c8e248c10c918f045a056c2cc857304b2064410683f9089615a44de80d30312012471346478ac208640ad8b3b13662aa42cc85730312) (ReplayFast.packedGroup 6 0x6b46fd4e75807a01aa724c50720fe4232723cbd7096539063488f6f1f42126a700ce771c9206b46ab4d559aaa37e4723846b1c8135567f08d55035a38042358e749aab34242358d549fc33f847384147828e159a90cc55b0ae946b617a8498a30f0a3c0974111808e00f4088516fa46a14428b3c28904f9457e90c85109617114c585510b87b20eda884c219243932962ce8ca49a8b0cf41a38d449a0313ec1ef4cf399e63402874c1cd06f6089a161c4f9096906ee2998bc2823b4a7c81981bb058604727e7c2ed06d62e4a7e4c1b7253d3ab627d815a8be70a242bc83bd8a9216321b9c4fb1d59037e14682c8800f0ef404c838d088e04742f98fc901be17141b9800700f5312e09c8fce984f059462542cb87be0b2c1f145ff86ba41720d1c1a3005217fa403c03f00c91b566138068899f0eec19c86d4899b0b6440340b9817202ec2664005800a0692266c4cd099e150a141c1fd050542d610d916f22fd42b61df8feca10f026c07f805c96ef0ce45bb505d873e0f7a195c5e90cc60caa82bc3b9202b0b4c1ba45ff8bfe017a625c2dd1895403e1b1806c9fc70f241954e0b86aa33226dbc289026929a65f590509477078c35d480786a641d23f9c2ad17d2473a19ec33d1a7e0d04771433d86720cf46a641d783ae1fcc51d8435085e201a521caa5052a29a24f6c9ed13d60a6c52149ed852e0a544ee49df93da0a5c14a89de9a03382c68080f71b6d363607b80fd01fe36327e7c09b201d172e2a385ca984f006419a4bab984e04645d54fad827203727b9c04b06411a2604a86889ea301142a3854905b64b2a788c119199d302e1338c0a99a738dc73481ad1a6523be4af88ef03122892666c2971fc52206421882f1101332601f8068998b0fac8854cb786a212ba644c30b1701321e27d8f10990b151c27c8f38988b14d48434be189ee2f82612c4f7095d304e188905717d930467cc8c6d0d32146c85a4c09a2ce3e621d9c3b707660bb41b58f50980b11842368f4a97f703345e04bc58af229da5d0c4f9062e42b25b7c48f03162fb25b4c311202e44245c942b188d20ac250cc9b505ea26a2508c35b083d26ce04e8c6e928307dc26941a382ba06b40d145b1909a27040bf88da88df461c8af894082330fec08c44198a3e089a1bbc05d202a056208ccb69017e04640868377083203942a4885d0a8e284c0c1854514323e243648691196a285a20cc54901ca256a1bbca110a52149429685890a8a15242958377136a10642a784570ace1b1c780846f1ee60a6c2d9896d09fe09f40fe90e9247a26ca237c5490a8a10ec4da437796d202fc08c810d022a28441bb852b0a4a106422b8545042208c412f80d508de0a44656446f8a56149420c84570a8a152445782310a5214b42c48581059207ec65692c904fa07f4874921b16720674622437784222da405f8119021a04541bb8a110b6203542a785670d9e1b1c2d7862b047a066c294852508de2cbc8d684d6965f151c2a284e288df11bc60c45b181aa151c2c485810a8a15245978b2b135a03942d8825e94230ddc5b480bf0232043406a81150a8e16242c085450a922dbc072825f17422cbc59589ad0b6328442a782110b6208ec14882c9041646844964ba18a8e15146088ba1172230625d0cc110a8e15142348cd317230d5c2754b6f96d202fc08c841502190dde5b480bf023204342c0847b08be151c2a2841506ee13ac08c8b6901d630645c38cb7004e026c1a186c3a53201721bbcb69017e046408680e50a8a045412f858108f6105423f845f01d60cdc21c861d0b760ddc60c8b87004e026c02e43778a8e14a42c485810a8a138c1bb82c903ee19460fd90e886ef151c29485250a8a081c1018ccc82332da4075811907fa0ddc3288c8d1952041c7c78bdd1992418409c8fd10bf207aa328cb6902320ff4292852b06e20d6c1b08fad19090dde2a385250a9214ac6028c191812041c01f86c3083d04665b485470a4a15142958119180a3064083841f06b613aa08ccc13023233145b4847306ee041c6468c8906c60dc21bbccc508e62da407585250a56107c1bb823306e22e846648bdd012e0f74051838716dd0dde1ad835919910dc62a3854509d504665b480eb06e204646148c23020e2f1405190610bc217a42ec865106ee08cc82e8b9086ef0cdc1b1843908e6309208ccb6901d614942958141066e0464646810717ba41842f48651087211cc1bb8cc88233050401e8fd502322da4075833706c22fec0838c851912321c23983bb08723f3c967cfc10cf92fee292852b083d0dc6292852b180a30645fd8107007a0dc2609c58108be11fc60992cf18323f545fd52cf96d203ac9678141046601a46118b910046041c04b8fab1789304e2c0847f08be2da42a385450066304c967823309d603ac6468ba1020e025c7d58bdca59f2da4075833706c610e4646867d020e06048308bdc9827151c2a28c1906c613aa5b4cb69182533162a385491656229c0c189ac96d303f407d80bf0a8a2da41338c0496d348fc7d18b689827304c2a2854907f6203a609c54918260fec3da4c138a92304c1fd92b50f09304e2a3854907f62022327c64f05f52fc62e08bf09823304c6628c10a59b3f043274cc588d211cc66252cb874a0c825cdc09924e60e345cd4151813a05425e5c54f17954b262a285491432))) (q (q (ReplayFast.packedGroup 6 0xf402780689abf0e5c018833905a2133c96682f886570cac06e46a180de01d46af41aba21203868b3812481b73cd47d640a1850e09f2027c16501c208140fe81ab007a01940ca80eb046207dc02780d520de172c0c784f91ae61a841ac924501423d0406d85e1187e3acc73d8eab1d523a9427690569ae7158420f90210a72150436a4d3d80e601bc03a8d728dab483c86c40e182ca00f47e39304809f41bc0b280d9009e1b549518165007a06ac070819517ae4a3236ac04f03ee374a327c0c70811013e86981ab01b2039401e81651a7a065424b8205040607f40fb86d506c641bc19b8db51b9e013c6e68dc91ba2363c6e38dcb1d4e027c09d803500e60b441fe86690c9d36d60fb8db485f70ff401a82fa8d1b00d4168868c9a7b434c0d580d90daa040c0848d3ca1a700f48695305a0de0594951c03d032a122c94650d382ca3f1a5cdc02d173541be1b0906e809f013c0298dcca0df081401e85cb02ca41bc10192a3032a1294869506f82ca06ac1aa803d032a1294837432b87920caa7becf7d01254c0e02181948dab0d6c26586d4a6030e2427752ff850a09f297ec429084a245a97cd2f91c2a119c70b52fb939a21da97cc4691c2d4bde76c92771cd121864308867084a217260acc1503651aa635490a2a5eb08dc7c552f3810a13ec1da52f182ee40f2977c1832175485e8ce853d17d926b697892ef242e26b2978c7b10f72108c3da52ef8862109c4c752eb87d64baa976c54f200d4bae2028f1b25514b9e1e98516a5c70fac5fb92a9018e0b6420252d5a56a21ea815c4db2055338607a8ce096c72d8c7c45245a48a12ba69ec5611a794aee19a9020a48b2f5c0c684b6a41b48a49064cb786ae32da69ec41f248a080c69e4f1f87d63c7c2024955852e0a544aa529583064002948c53f043a483292bc2951fd13d860719020960f0a6c7b040cf87aa0f4458340c7818e033c0104d43826e350a90cc55125a93eb607a8fac9f2b04e47ca4cc58a923312116c4970459415e1c49056a2ff096490c4b7787762dda86ec0952529410e03792909ecb0fac9504ee19f1600740fc91988d5b028c35640b7a0e602da365c57f0d9503be07880ee9dbf086c8bf4d45808e3d926a1c09702a50ebe23f8583075d0af602282db074a0c7215bc2b7057934f62999042867b350c19e8343067e0cec69e4d439a8a3b7c1a483451a853b7e76f834b1a7135166a28ee09877166423b49d381a2032424849cf89ee0f6418483ae93970d8c1b09016938b0f3428b499988da17c24c4d2e102b525de188918c8daf125c271439d873a1b5c4e249658a0e3362470c32d03a9214e18684088f7f069c0ba439d90a617544e990dd139e12744cc855725ce115c92b83cd0b3215bc26c897712ca30ec4c4839d0f7e01644e585450a2e1acc357860b1e0206cc7b0817f0536238261dcbe718761b824bbd0dd139e17544e985570b32495c2b784d913960f34429849d133215149268f690f7e262402c85170d661ae4305864b0366188c0bf88e192ee23846808bd2a4af175483189d2a1bb17544e990dd079a418a86ed2e708ae29127dbc5071e9531862ce828d1f6e32924dec4fb25751c7663085668e3702fc92b45d59f121b3c2d792e708ae16cc81885170da2192c5ec82910a12158c38d871d25d2262414c90dd052a0acc4bb85d5013e18f433485f5137a027c429845f25c60f5a974cf890d9e16bc28b83cd1f194b9e23d859913a6152c2b386cf0b5e145c972c3cd08f14b8e10c815301d60164133863f033606c2970c4fb17a53b9e241922e937b11344de4d459a8a3b9a790c4d91e414b7e1ef8476a5bb3ec417691190d92148436352db8312400a96cc5030a0e2d8296bc55d083d4b56244850b097d19c609e813b0ce118562418ff10c2a12f2840c50321023e6266cccd90a1d02b620f80ad209546962a291a4a4a724442268914a247448c3b552098306448c84d424f849e46b61018250a0e3392c1368e5a980b129c2724be3890646b2236c3eb17ee1014024831d003a0b7c16d82d9083e041481280e920e2024c5f942b1889e2f8c158891309be137449788331262120c23686b10d22426c46b446d88da145a5f1cbe3084a235c5f1854b056210944898c051262136c41992b5125d30162838c049eb7117c9294be3889e24d228ac29b120104460728f91022221a490442b18846117c2178337177210c43ce90a9120a0f5428a8be3126220cc10685170d661abc35c860b1e02192c15888eb0c4623e47ad819b099606c41a18e8c85630a5c1588be68a2b096447588d71066145426c892f0306445428b85af0c4d145641988eb126215540ce85070a2a1acc305867703620d0c2604be3a15224142a885070a2a1abc78085930b2243b4148845717c623aa316c03105ee18b403d52d383123902968c1890d223dbc20c849aa59f414c6618f98a597096464f52c9a56a21aa001c3bb00054a6609c8152a47b03ec0f5523581f629d285dc2132175420e2ce859904c13e1e1848ee498d33e1c7a980e718d1223e841888f113948764c68c9785ea263a447cc9721060bbc4475083a106325a90dc59d1f5119be281924e811b10e433e866f1f8217e41938091011a054a7f0c3c708d20c9c96784389f4304c4020812e9cef06dc8fa4cb189e232c41384dfb803e071a67fcdf519fe) (ReplayFast.packedGroup 6 0x20747cc918922e5100e2a182dd0806498a932c33309ad46ae509844f14490fc600e833307e144e69328a1695cb3d6c5729139036e29c2572cae5036e4526532844914cd163e2c791489657491c5954ae5a3562cb24f6c9ed15c94d5e91f80af194d4d5663093539eba098a9a8c29b0e99226e44d88a708a2225a9a7c9a508a626c29a6c847089a212a9a5c1e3010d4d262ce8708a633257c212895aa2630cc424591311e51375e6eb80f71a550c1e18383b6945b153c2a68a2ca27b44f457f844d16453fee7fd931916214d1e553842d0fd9289e513842514294d167ae93438aba0cc41f580ad17ed28a6514844f142d0fc61f8904a9d6f0a1475b4f298aba3ca2139c56304e54d0605f8406a67f13ec1de533d891615741f58f6517020c146e8502fa0ce40ba996c48b26594b9622b92e4a677045c03b8ca6a6730ea43658f0c940311fc35d923e88c3283c2268a00855f11841575337886a10a44045335860a3dda999d10904a54cc6229844d125547be1478cca9eb73d6c8f7532f86063092907c02117ae483a94fc305253d4cb61888c24a657113c4464f0d8b3a3c32994c21918ed48361f980e7083d0aee27c920c856b0ad415d529f89160c5c94f49f192e20a544c140c5818a27c27efc355009e3f7a92ec56124b94c9e4348bf2a64b39d493084b6a577123495d532385fa3dda990c015010d3dae1468f6aa633114c595530b9f42021c6534113821e044c0658068a613112c980c4531131226e227845311354b768b8884aa59b17440dc52c98c462a6294fc5491dfa165290acfa306270a3c0f840c787da3bf40638313081547c629e89d3080d29c6225844f14e146467b2831d1701458e29e8411232141de0738d7297d32fa4311503384aa31827fdc451089e2bfa572c74d157917561f8907684e71754139811d25d2056a563cf5d0f3119b64c7844b132117567c486cf0b5e1b2435286911906175456383f50cda2bb42248ae48cdb152c28191fd18da32d42878f93006e19b27d5caed08a22b42563cac726022bb42278ada8bab47042ea92b511253e061318ed29e23140c8f84eb7854647fa641cf890d9e16bc61c8af084e709cc21f8a930a063c42528c0ed1f5527d67b7881ba2c62fda21fc297261109ce2a5871d0a0627f2130cf5712f508e61318c60827f0a3c5c4411d93ea047457989ff027e266c5738a590536154c2248aef17ee2e0405f904705da30b422b881a827f27d47ae811d055229644ff829b04c23adc64184e113ea0fac2ae811d13362bcc2a48bf71eca2e0405f80c9263241e4176903f044605a4989891c823b04fc139843f259a0a6c10b854f1f1240c436486c70c6a3c04315929f206608ec11c8143023910fe14689fb132a0a6c7c0871b1ec509ce9648a5282c329442288a4a827f33349858f890d921b1c31a8f010c563fec90a854f042e09cc138823b047204fc08ec0a902c240c4139854f0e9a10fc4c891a1023948567c486c90c6a25648d08f6320a2239c05f8117230d3fee66689d5261228e26bec59d01bd32fe0bb8d7c93eb27d45e7cae708962b72526c59d059927d65268bcf15b227d44c7829b1f123e048cf91a11ec632fc81886c9028610fc0bc80a50a0618d408e4ec99ff648525e7ca4d1d92085c2a58bcf08960fec80389909d933b2452692cd92b24afc42d4ec9949a27ec4ca829b1ec63e0498580bf022e0a340974a4d94a629344ea896b0aa608448d0900711ee114c05f8bc11495377e4fa842d0f892f3e6ef92cd0536153c2b286c90c6a09cc7648ad5087e2f3a764c54f0aca1b1c780844b0e9a2b92707cf751511377e4fa844b13ed333666689e5199a0a6c51c4d379bbe34dc0798e0e9d7732540e34eb98a923c326fbc4830a9a4b726d9c68f0cae493a6bec2ed18e10eb61d68b8099df33bc67e8df701ee36ca67eccef19f935ee1099238871b35f46bd838d071235e26bdceb9072e35ea6becd7d1d920e4475d48319062211298fc125194d2b8e567844d15c52b262248ac8a63b02fc5e04acd88a22b3298dc1b70a0242448fa53198a92101c20280d1262f2e9c18e4831831220c298ac44d15bd4c4e64a9304922b245c2248914a623264c228898ca60b0a3c982530b94a62bcc547930b13f5482e4c6844d132119b621e866c825b482c5e480cd081611fc02283a920fa04b2987c4eb199d1a76352869ca6033e641769300a61b4b84116530b85264c262a785aca5934b244b553078896222a982c4fb010a07c2980c3e3202d4bb62258ae098830db462052cd949a112c527417395ba05cc579515fa2be0aca951c289051e23da922c211017e401a836c59d051a0b320acc19d20d905560929220811705640458154a487167423f854f079a317a67fcdc119fd478626f8746a1b3140428850d387760c9a649c38b188104b60978c930259415e2a6905688331a447b78419213541be22b8feea0af140438e501384224bb27e3c28f010a13ec0f94f35851e13e48784e89852e3a22788c54f0e393bd6280850e902301244084edda5b23b72754c53f0a6a135410292428e33137c185856f0b061c6273dc4df2026137c2b7853109653866980850e9ba3151c2bc91e1218d235e2a480b1080635122d8c42511ad11be23785b09b9f38642398ef49b93042409a4db5821236d26e3cf11177536d62c48134809f)) (q (ReplayFast.packedGroup 6 0x46ac6ff848511de47b221fc50b0026029c2b1843f1eba46ac98c92b510c110fe7ae856b0d921a9434891ab090a47b49ac8f9881e3477c5024013887e004c1ce82110a9e159c3648f6f01e224348e788828f8f465c9ad47afa6c2114c3d740f1887e03c23d7c44f162503c6009854f01e2004c0538f5d1552114c54e423b9552113c55c40f181e22f02009d15b002505e61198d1280271ebc0538f5d0026153c2b386c91ede05e42278983047624220bcc54f0ace1b247b78905047625fa009c7af0f8e004c8ca90e50a9e25fc108931d200d004e3d780a71eba1f1c2a780eb0ace1b2435280130f92269c604401392fe08442a785670d8e18ac94186c91ede25fc5528aa3200e445400981788f9f1214636935919691f262278ab68f8f142c3d7c54f0ace1b1c78086cf0b5e140c90086d9a5ca143a2cbc3cd21a9142e0538f5d15f91186595924722f10f9e2749228869f25b42278970818f2dbc063919c861b140c75e42d58b0a0a240964293853642da11dd1af10fd05e62a785650d921a947b78c09089e4d72053c34f014e05e43e78435085a27f450b8b81268632241768a331f6228ba0bcc0a70fde0d3c219842d086a029c0bc8aa915b62cb414b8b272062115c23c83d9089a2c0a0bcc0a70a9e0fac20380f1a48a0e72053c0a701e205e43e4844b0f9505e605380f102f246543e3844d0f9505e605380f10f9a0fac5fb840502f21eaa078c34f085a10d405380f10476377c14982d5142a437c23042d59f121b1c78086c90d4a142c7a291371e0610f48874293814e284c4ad92b510b908ee1a780a7086a08ec644919504c327cc22689f684770d3c053843517020bb411d89fb16f6281c2268a1c8477152c6364179817e0bb460840f193ca279c5c0854b05da0c2c63689ea814f153c1f380f1014e165c3f340f1869e10b421a80a70a9e159c368864b1c1e05e41a7830d014e10b4219823b05aa09842a785670d8e18ac3648f6f069e10b407884f706120f644e7910b1e823e8c1b340f181e24762130c34f061a029c21681790476098436c834f085a08ec2a785670da2192c363862b0d923dbc149822d135e3cf407d8f56852710b414946d9a27a46848ec42d582b6299a130c92f11f208b4998891e82f30d3c21680a7061a153c48285670d923dbc9b7897e814f05e4053854f069e1b642b386c90d9e3dbc2d78261232a2fdc05f8f570f664ac43d84261980e18c405f8f570f6e11343d94179814e153c2b386c90d223dbc1f58bf7080a02fc1768f570f5d029e2a783e7014e0d3c21a854f17ee322405f85670d923dbc13040a78a9e029c2b386c71e021b247b78691069e10d45c08bf705da02fc7cc8f57132a4d0c876850b1391029e2a785670d923dbc3488b8117ee0bb405f8f991eae2612009c0330ace1b243528485176631b40bc86bd014e0b540098a748fcb3bf42a092bb0386066c87c80a08db3153c2b386c90d221b643dc842f07d61ec4202830b05da1ebe7cc87ba8db3153c4fa8566852703c44b6423b8a9e159c363862b042e0a4c11d80f5179503c67ab80f117f90c362a7830d07cf159c3638f011df10c3618687af0422153c1a786d90fce46243f483e71f1240b436487ed0d7a121489887ea8db30c342a785670d9e16bc36c8b690fca140c75e8c890fc51b665c091690fd50c362a7834f085a0c344b4886512fe28f48038567053603c436c4865861a0d3c21a854f10ca159c2a786c71e023224666874c90cb0c344b4854f0ace21943638f0113d925a61088968861b0d3c216854f061a28844bf91890ace1b3c33290c1154a44c4918934694430c341a784350a9e28842b386cf0cca3224918933d15212886147854f14410c361a7842d10f60d3c21a828f0a9e21e4421821119120c32510c273061a08447bd8984861b159c432830d170121962b386c9090a31b435e82ed25f90d3e333834f10ca27bc3e78a2111e64dcc1ce4a218cce0d3c1ce91390cce0d3c7ba8b69141611345104f758cce0d3c43292b5145d0d3e333834f0fdf10fc3f7434f869e153c2b286d10c963dd21a7c54f0aca1b247b7866711060d3c48691af07390d3e33388830a9e1594367865d0d923dbc9bb839d21e63d5c88a8aa9017e05dc9348c1305da0c2c54e834f15254dde441854f0aca1b247b78abd073a4dd60c19114a6e715ac368864b0d9e2f64159817b036603e486453718916331243fc87f089e21ea9b7d1af10f544c626d9130a6db0164698531187a24c424fac9f50d910d3e02c83d1069d4dae0f881f503e54da67e59367987a04d29b2c0d101922f5a9b1c19d130d2aee80b8d9106e50c363638f010d921a949a282fd061a2aec8f38c76905f20bc440817f11a123be22788eea6c32c0c2288b2ca6bf143476a4969842e25a29aecaa5120a445c4bf4ef59e8a0e2c77a535b960611345934dff92b6284c8d088ea981337fc2428c0926b305dc997c2ed09e94bf61f28404a5773bf4931c1c31fb5435e24592ba96f3027c5bc40038136000a5f0d0c717c13db626d8f6c9e53136c79450c7891a4cba350c0710d4126662bc90c688b715644cc41438286116a0d1c1ad0345001e0a1800697730fbc5e44b7987762de2496c92d177113d698284f5172524b686b92fd085e24b28c4d189085a10a43f151898fce10d454440838032020c02483b4a2e7) (ReplayFast.packedGroup 6 0x462c589415587d6193a03fc07f1912055229ec53d26ca10220aac81d02aa0ae463087ae82ab055436c881d82aa13e43d78547103a3c320aac0f1054a226c078856103ee05543df8f9f2665226e6be87afa3821eba36cc4f905160ade0ff81ec82ab07d45ef407f80fe082c0aa807f0ac61fc4078854703ea0adc44d8b810ac22fdc18b8305019221a47bb8bd70822100a15bd1c121c109ae1f5830524ba05d618b83050db101fe078826b051a24b427c81f3056e01fc65e83051eee21a424789d91f9605d24ecc0cd1772461a496c0f111362e045fb8317060a032436c92610371226e12a80cd1ed64a9408a429391361012135c15501e2158c13584f9051607cc4ec807f00d20a4a135c15501e2158c4ec90e103ae24b40ad8d0704aa09ac0db81ff1cf127666be9047059b0a440d5c457206105560aa820b0fe20b340aa80f10356326404380d1081506ae0ad81f50356329c7cf91090ac2093a0d5c28d0572329c09a80c90355248699087e4859b0b343f8c3df1f191efe146930a859b199c3d7415581e21fc4245828d02aa13e40f681f3058601fc1198171060a21a40bac1b917e505c62af831b05b207f44ec4155851a158c0b88155240e407a0aac0f10fe20554166815b11360b340ad828d019a04d495287be82e303c43f88155059a056c2b1854704aa226c80f857d0b0605c4146855f0916151c164823f048a05d244dd2610f7f122c2a381b9253e05c420842cd851a157c245854720da35f411f82a1048a07fc3f292a50f7e15f40bac175195e0fbc7d04155851a158c490901f0b060b342b180f10fe2248480f81550b06226c12a828d0592091448f92a526cd05562be828d20da35f4319823f054232bc782815492431fc4078855f0a8e24840ad8c991e8e4c7a490cf47051a41b46be8633244208fc59b8f8b026a01145c147bf8b3a151c0dc858c8823086c3df41718abe07fc0fe81c704023aec0b890b508224b1240eccf901251fc62b184e91d5d1f969ab931e8c670954526429383ae095494040f18c66004c2b1829326aa03c215bc4f9051a151c2bc82b68c670a4c8e08a0a856f32f418283171eee070c0f682b723fd0a4e149863313ad1f1e453844b116119065d093348c67004c630856304c615967ae8433a3821f1a149c54f0ac633641088d0319ea0a4c2b284f919f2159c363862b0c6632f418587e50c8210cc21784510fe119062a785670d8e3c043208a5d26a22c4a320c5670d9e16bc226881d061a2b7a2b2c54f0aca491460345658a9e159c3648f6f235e4754219842f158d0a4e67a8d0319b208442a785630aca1b3c36385af0c56248427c8cf90c6632f43f28b2108a21904149881c964333646818cf5124213e467c854f0aca1b1c31586330ac6084465e87e506162c8265ec2c326ca49a23f2c54706160c1418b91e70fca32f4250905e997b48a47bb4921997a24848ea4b21964229741498b129643421438e83d115db140c576492188a211244904a5f96423c4459346338a6e024c16192b3171e047c31981b88c83298452e86410a06434452f902b1495340e57e8cf5a486004a4a2c933089e2512668c30b19a133668e0839c99a3136c7c148e191c2189a65ec54f19a246ba609c4630a1d26662ae8998982315842a1841f048e024a604d1c11551100e2748c3d058a100a5fec85d106621b47e488ac954704d40218aa282eb150c0ba8efc9797076c6be4b6f839e496415641cda4b20732595cdb319690b9679882e495b707dc06f4a1780864d2a4ebc9d72295282e50b845314151a767a2869d2461190677886412461275e22484511131172656d813482e7275c0b9445580f611542e44b0ba29e112c58545ad879a16b256dc04515452906520844f14792ae655c80ff01ea33d255ccd0301ee36e255bc35d08fd2a8e043813494cf3b4c70680f51bb928ce28190ca9453138476e49d7945228cc59a492392460a5414b89d69443288459d4a3385de0bcc58c4a2985e20bcc58249db9df6276a513cdd71d69288617a8b1e940b03fc70649658aa225924fbcb8105b246424fac4eb058927ce2868af51db127be1998ea893db0f7c23f42379e8208dc82547ed8fda232a261c55d098602b22ead0c50baa00824f5c10f1f95276e56983d315dd276610084d690cb21944ec49a7934e344a4eccec3208a34c24d3ce5f0682398a4b4c1f704060b2248fce57200a38ba486c049063d242604a809b1ac923e670e8d710396392a276cd191aa613b46a448ef8a063362432c8651a5e0cfc696486586863b02430c31107b50ef627b83bc8fdf34cc76883411d891fb6451836d11711fae96c935e8f9318240d947298e8e1c9e1f58bf70ab22e041a980ac8db32f5c99345ad8d221a947cc91031f2510fe62384910b29031e7e381f52609029e8f8916c8027004c06380a70b5a152c22f87270e5227bc0758f890d9e1b442d7864b0a22145c1598509087d16b600980c7014e3d7451440c7818e3e2436786c70b5e3c0428186d92395142e1ec90f4887f027c3e485ac818f10fc2858013014e158c0638f5d197a437c82b8a26818f004c285843f018e163a3e4c13b0e41031e009856b0d923dbc05380c7019a056c60981770f9211244af903d13b51f264ae903d13b110fe00980a7087e1f247ae91ab263237fc477919e8f9310fc00980a71eba))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20821bbc09b06ed3bf62a384b50afa150a6d9cbfd1f3620c252ed08b044a29746d9819494bb29740c849cd852e216a4a6c8a3135205ec49448c597ae30922f2c5e525391fb60688efc8bcb17944e6917b11c51b8e138863b0dc646e465845e5918a27344a645e388661fb22e8cf11003201a400e801f1e2e17442f285e29e2f006403481b88bc736442f185cf0676175a788c01900d215fc2bd85791e22080c210896919993c462bf857b0af23c441038421199a07ec1644f118a6e14bc2ee926515e927be4f785d49e1f155c8eb4f0b8a8e483a782d0e720a53c0e10780a08ae3155c2b84efb84220a5c7af4ef987d61564779cb81080e0c1419a80ac9de313643a34ee782ee10ca772c19d257a46ba76fd2d1211d3b76289838b09dd305e7e4829b182d36ae0c181cf0c36189433991cf0a3e426a1bdc17b24060dec8aa4d9582f601646854c27984e4a226c6d24112f534de0c6818b004133e612e855b04cd145628a88f48daf026c03042f9872e0ce42e186531fd60b4426782f909721b5a485c135026202bc9434881905e22044c2817b1215339e2cd80de8ebb339c3ae8daa99cf03ec07f8ce69403280478c4ced89b24aca674c92f225e26ba0d3c5791dbe069c93145c98b92102a418ccf91061338e0ad8d9495bf2b7c7f8439b8d22186478b839b03a933860bf8866917f16741f442d5819a0b5409a430787b20c1a209c3eb080a0bb48ca8bf716aa22fc05f89c7030640ea206c413081a3cc2077cce91b1a338407780fb19d933866c68ce119c52ae655c8d369123403c83146a990f21aa44484ec98a0e457a761c1f901413b061888ee49d7b4b1c3d44ea989c60b122b8c4d90ae110460e184109cf30a3c27d80852309093e246824e97c348a4010818d17c1093e2b08869049e008272bc4f9091e062c25a4e4188ae3d2a5c6c561171938662298b389c1f0f8c7794cbd862232f26ffc55b0b3215c26fbcb8107d63c6c7a94caf995e4baa6efc4a10a79375e4c2814d0f7536e625784b100961b526d9d0372441359622c8ae09a9313dc8c2431586060c544344d318a1a4b647594d2d89c638c2683c20d09d638c2681d22d230533e60c1817f11a51f1e3e3844923b5282e57e8679235213ec042818314160eca67ac4850a063cda668d0811f9e4352595c50316552ff61ce818317f932be1f58edf25c5304e96e917102fe2362603c541043618aa5fec39d031220ea3c9c78305ea1e123bdc77b0ef2060c3c94bcb8c4e1884196900903aa4cec8284bb987b63b8a5c6c21d24a12e0e17483828c57214c3154b2d81a22044204485381a2214a590cb5908a22c72589c2f313392c4628191130b252c2623e91011eed032e14680ca95bf3ff480e490d87aa49fa3bdc1890ef523fe34892d322b24032160d0e5058120be24b882e903b140c1ce46318abe2fdc19880d113a613540d3862ba64649f218fc31f121a44aa2d6c6dd1ede18d4315449381e2004a160d0fb154104b6281874d11de16b436e40f1851a158c24b881d01e215240968bfb09f623fc1608631092523fe40e80f1025a3e243648691051a2f0416080bf019223fc17683011f3200847b7839d2036060c8298177260a070c43a48ff81e2207409691dd202d23ce1d3933889273c3403389f4825b158c249859d01e2152440e930d025a08e2249c0f102b62b7c7c482ed0d921a447cc849f073a4b440c188ff092623ca56fcb8101e10b06068912a81e3207407882c103fe082c7a14945a1fa2cdc1da42c1903a03c497484970582082c0c242c1810a329c5e084fb051a2e344a282c11e1e2b1c91149459e863f1c0b38b9e884b07fc7a140f1a5d2251433380f10d923e22078c15b092e1a4431a8cb508de03c42128bfc958f14bc85e40cb819644aa40ecac7103a10ca563c43302ee152c52fcf0b090a0e7238dc01f217d18ae829871b20a1124e7c486c70c561b2431a854b0536124c6fb8ec916d929760f4921e9243177c839812e8f7f1efc4908124928b0e748d08944949b06442194a0b879a49fa40ec177233d124e2b38c6d090a2072208c493082111f61f6847c837706ec38c41459e820512500c3611fbd27662ce8a00914f115c97c489b84364a4242bc2110426215a40ec6c90d8e0bb4290464f8a06304c8e54433a5d23e24364869119b2011444d88a7086620740c18cb50c9d10ce7c486cf0b5e1b24352854b0b6211447c486c9086622f2453cf890d8e3c044538b11162e140c9538b08914f47042288b5291374ba466c89d91f121b24348889b103a060c65a8b030896229a44dcf890d921a44229889b0d9e16bc2248a5e93b301147fd492d889a2292453cb0d219e226244dcb2d219e229a40ed1c1114116c624285b118d917ce2ce85f305422f2c5ef47af9ece0e722d8c5031c3115968e08b328867060c8338e408807268c22889c08637141c75e4293998640320b8c5071dcd03c6237817f030616c203fc207059101162b180f100fe100c149804509162e84161830510d24acc9b88b8f15ae047a022c40309160a4c16184f9205603c4147855f26d601140b8831b03da0b640fd81a909ad0a4e201843319a201fc0788403086615948e3820d07d60a4a127c0e7049d100e3d78c890ac603c43d78f5d17022fdc7b280c9060a15842a3886917ae100a3d7d21116151b66283871c8c9f) (ReplayFast.packedGroup 6 0x12403447c79cd20cdc73286e31cc60fd411d83eb0f8e397c5e48b8120d6344c62a861d087220362398dfc8f8f0d4c5c046e3a3ba0f82366c10303791b063668de8847708ec6fe46bd96ee397a11dc0eb0476344c35e8dc501da3f4c6cd462d872e18b235ec6bd1b3603ec73246bd847619e606b8d128c8702a46e24513a10e16ec2fd8bf8899b0ee47304461882a37121a7cfbb1cc10c1e7f58fe2853f0d241a18e5d1cd2133472f423b81fe39920f8cbbd17761632065c485010a0ecc1e68cd081570a541098460800f2bf406581c902b607c41c387c7000e290414f85030a220ba41a74007819607c411d887f052a0ab432286490c86186431a86a50b5e3c0418381b70a0648148dd846103a2303428980ab000d08ee11d867901960a548c9839c8cf3032c16ac1b70a060a54230851b23a108ee065823b06f60b5211dc1f1047518fe32286228c4b05ec8e242d583e20b5210ac17b0d921b4430c8f6f042a075230dc555052e141c8e8459f836e118628186e2860f22f422788ac857f480c660861a853f032c0e4815b14da113c53e41f183e211843e341f18f8e19e406581c902f607c4183829e83e3032c0e4859f03222bf4146875703e2056c6718ae5057e01a42e6459f8cf2032c0bd828d0392167c14f875702b62b9460e8dfb03fe46622cfc679019605ec0e483078c8e056c183446195fa032c27b8ead23521184183859382fe49220f8c59b09be1b02065cf5b15fa07c4065846114161f1a099c133036a2eda2c7c28f04d909de82986212012084c1479305036a09dc08b8b888a17156c40644e9855a19242d7851708c63fba160ce572452137c70f41f195fa3d6c1608185051e11840f884e905220a5c2c7821904fa46a40da866f0d4e19cc33c90cf0f8d13a68d484759efe192415641f185823d6c57e8307052a0614230828f010a13ec8d4850308ea06d40f8817723d111d624290b10a3632c2220c1fb04023d0a183ca7122910b9e0c8820d1c6108568e7822f042a192c30782ad05660b9c0d942e982f61ac435986b90c323dbc305864b03aa473c11781b3055a0acc10a82e781f204ec82c844f1f4d0b564bf844f130509ee70081fb255909c6434863e830b151c14780851a922f041478b89015e032c04283870392125c138827b260a3d0c0c6818b1a6e2f5c55d82cf218e0c0c0fb81fb024a3f545c98f4109ae2da48ab8c53002603ac16a83e3066e137c12f8217030a49ac484900b0d3635e216ac57b04f63d0c982828f171206345e080af03ee09c45eb8d3706062e4c0fd8f4109ae431c2858f3509d109ee138857b17820a3c5c480af0a8e0b5469b830317260ba413d8c4c85ab2f041478b89015e0afc5eb8307058509c65e0828f171202bc09281c10a6a2f041478b89015e3d0c7618124830b34d434d8d808197032c13884ab172606341478bc1171202bc1738fcd01962f041478b89015e34dc13884ab1726151c16a850b08ba082c1708bc11e8607fc0c2810508350b561478b89178202bc80b8f8b0595032e14784f9260a32f45e08b89015e0b540658bd7096a0c1e18180210386049216acbc1051e2e24057808509f22512138d0c7051e2f845e080af1711085e2208a8304e2056c10b827116b21104541857911c2113c59c859f137909c64e8844115060a2410b8ac304e20a445a68297146a086413e844d08962c7459c919516be2c240e1822c84e30b544a88593163a0c1c1388b38860f085c56182ad0c8a46541f588ff16bd0b562c98b1d09f602142208a830af22d342258b3916d226f416a830709c22d7c5b0850d25b20ecc5148ed908ea3c7c12390828b2711345a64505978202fc5b290528883274410b8ac3052a0ab48e286451ede18d48298b6d017e06d40bb8441260a25440db8b6088832c742298f3c84db0a5404286230c8a3dbc31a905321d6414210bc21704da082c6be8b6e842f11045af8217150615e42a3826d09f23aa2220c625146a154c14889d116c21d3436e86911049085e3128a35053609b410b84f90a8e4b642868ca11d5109c62258b4c842f2d7c5b084850c4a28d410b92d90aa60a6c2c986dd0d4a1af47c98441169909b64e88af712a22c84138862120122bdc2ce895116c214141368a8284e309c45af8625222e28d2590cb1d1c322bdc312935495ef25443128a3516c2056c54192d90aa6305a464cbcb239d1896312825511922d6457b8b21245a113c59c4af796b22bdc27483d507c63b42464d0330c4b2d3478b862516dd209686788c88c4b2744412862516be2d842429209119118964e88b610c4a254427c8bbe8c4b189454190531eb209b25dfc5491e1a143496c85dd177e1b6c6474825817e209479ecbf716713c6e2718ed88c4b2f7c0e086249d533c345b7cb4d08922d62470cb4d089a2c72312cb6117be06d44a888c913a205ec0e7861b0c2e189432b91cf0a3e496a31bc29516dd09c64e8859d16c23ee4541821304da18dc31291cf119109b610981b7258609c408b829104d914167dc822d16bd09b66be8ca5051a04bc36d80bf026201dc7d0859d1d522544043826d16be0624470822e84db3ee41f48a830a0a07d413685cc9d5335f4652828d025e1b6c098859d010a078c0f38ea923de3c661c080929d5323245af84e31d52060c6148f0c9e2f112c59c4f1181361c82410c7cd23e6)) (q (ReplayFast.packedGroup 6 0x3f5404c86c4801b002472e8e651cce30cc61a800d066e0484689808d1cc61aec1d4810282430d2c1a18e631cbe0ea42e2400d8c9a396c09d8e6500ba398403a80311b360034689804d004e026c048cf9d210d00360048e5d0c9a396c7328e67006230cc61a800d1cbe014c0488e630d760ea41af8103851e340479183dc812304ec02e8e6100ea08ec4f0400d86aa10544f540098c9a396c09d8e6500ba398403a80311b3608ec17683fd00f6344c006800900a6397c0548d710122040c1c48e6308160d643a1410380ba398416980311b3600d411d82f70caa048406140a987224162006c05d1cc201d4732864d1cb604ec03d8d130062366c00680911ae2025c1c88bf1178d024619b8232801b017473080751cca193472d813b00f6344c006809f012e398c6b8907b1cd1003602e8e6100ea04ec03d8d1305a600c46cd83fd006a08ec7f68bc70bb6194c7fc82f7070e0e446b88039254a072453a8e4d001a31ec8d18e4a80f701341a4809b1f3a01ea046ce6500620cdc19f8fcb0286397a02ec05d1ae237f47de8e5d0122398c732808d070e0e141a280311b360ff401a82cf05c20bdc72f86530cea2de2046c05d1ae239940488e631bfa11cc7de8e5d068a00c46cd83fd04760dfc1be82cf011a397a048c05d1f4a35c202ece650062366c03b802d1bfa025c02e800f1cce02446f48f151cba0ff409b8dc51f2e2942048cdfd001e040c2ed80a880bb0dac02e80311b3600b4732823b012e04f42348b75001e054c1c38f150bf239747f592751cbe0d641ef405d9a2602547328e610062366c689802704760244731834b00ba16ec30e84670062366c11d83fb087102467328d1301220f840188d9b004e08ec0af40919cca00c46cd8d13004e08ec048815f870e0e841cf8d711cba0d24406409188be39940188d9b1a26009c11d809100b616ec30e815f189e39720afc5ff1cd10246689815f0bfe417474a8cd306a2285c72f80911ae1057e22f8e650062366c013823b1cba0d241fe86c2801f057c193815f1a26003c731834f1bf9057e007815f0bda39a20afce6902be2e3c007415f8132344c11d83270d35026603b8e4d03ea23e2007ce631cba003c1a28e64801f398c72e823b0062366c7328b6b0b86176c04c83fd14ea003c3164143882a043a09bcdb71f3d046e8308dc4815300c46cd80a50476399453a80a8820700c46cd85ef023639340fa81f920e102a678a8e5c8123117c6fe806f078e014c11d813d012e1c8203dc02b210d00c673286e3006235c4054823b00f639740488e631bfa049c6f4813708be027c0a985f90bfa18f47f583450d7a040c1be83d707123982081c3b911c102a611d807b0122398c0188d711bfa049c6f481370dc6117c04f81530bfa18f41c38e65075e2de47a08e5e812301ec72e80311ae237f40938de9026e1b8c22f823b0122344c015809b02a617e42dc805d06923992048c0311ae2049c6f4812b00821b8c048835900ce040c6e283df0152117c6198c3507420eac7308f231cce111c1e18142812300c46b8812b00821b8c6198c351cbe02441ec83ab00ce3c8c081841a812301ec72e82d11cca014c0188d71024e37a4038812b00821b8c6198c35010e393436981e318f63c8c70e8e4b1cce00dc0af92750cb6168c06b864280f700c46b88dfd024e37a409b86e300f60ea42e2809102273e3c68940919cbe117c11d809b02a617e42dc80911c3a376c1a18e64812328ec726407b806235c46fe81271bd204dc371845f0476398c04f81530bf217f42dc863d00f6044c68989a71bb6024470e8a171c99044e731807b1cbe0eec6fe86e308be08ec04f8e65067e16fa03dc07b1c16344a03dc0311ae237f40938de9026e1b8c22f823b1cc6027c0a985fd0c7a17e42dc812b186a01ec6ed8e1d0d4643c40488a171d2a0d4c5bf4091870e0e9426683d680f7044c7314031806239740488d131bfa01ec7318113069d01ee2fa8de9025237f40488d13006239743718e65012a117c11d807b0b8a397c1a190dd0b7617ec0a9813b1cb619360fc8e4c8b8b0d441ef407b804a02546198c35070e0e9c03d8f230b8a399c2fd926e8beb37f40488d13004a025403b86e308be08ec08b8d43026217e42fb85850b72170486e807b066e0e1c4f643279cc6344c089c34b1cc902466fe83271cc61b8c0188e5d0122399403b845f047611e423f85850262044c72f833f077616fe2df80d71b8916fe09c92990f8e17d2089c04906aa105408980cd00cd0c9e37180311cba024422f823b06be1b340de8dc5019a37f494c85f91fa2044c36040318062024604b8dfc806339941938dc50122397c19d8031070e0e441c08e60806300c411d880d0cf102466fe83271b8a00c4371845f047602441c3807b0b8a17ec0a9813d0fe902466fe80310dc6117c11d88ff00f616fc2e2864d0bf6054c048813b1cb60df40ff82071cc23cec80a4327806221fc32f85c5064e01ec72f838711ff0e44470c37d1cc121fe371845f047617ec94c8dfc864f0b4419d83270792209673581fb1c99203686e809516f91fd620a8e668f8f3f040c08327001e40421a7c09f0476009486e85b70b8201ec62b8387069d1b8e371800682270124057811301a51b8e11d86e31cc639943e38825101a03343fa480d8dc6398c4068e64904b0d141a58e5d1a26) (ReplayFast.packedGroup 6 0xb446ba865b15024a92019c05b09d60d840298191041a042408380331b7e363c6e583fd081633a2019c20d00b613ac1ad810906c60d8427184b900a6064405483790bd2198c0198e271c5a133c714403386f217842ec80a301d6014c01980988153367c6d08da301b6133a02dc053000a06441068e311d2a099c12f823101b2016c0618dd3019a04240548da6819b064474a80c31ba604e4718817d046203ac693810d0136033467484291f5e31fa061c249020e4ab2054c17d01d6028c1bc85e10bb202661fd80c280b708c474a81911c6220e4427818700b6349c08481071b4e374c1bc81391fa217e42a580a880b708c40758e950136026402d8dd301c716d40c08f9481b3083470340a9a47a317a04cc2310492067c72c4053841a014c1338e9280a70014029888101d615ac368864b0566419409d86cf0b5e2f643648619210a144423883bf0132303c08180510e2a463c3764099813e1c14383872080a706441068e2e800b08340c885e51a0e34b404c80a9041a388c717825f04620cdc25c80d911c620f4487870f0e1a106430486450d6206cc0d782b3055a144428b809b0276142485680532032001206cc20d1c46097c118826701d60cdc25c80d9110a262c96880e30c121ac47e281b30a2e16d404e815110b240fa06cc45f01d6036437888550de64b4476f86450d620acc15685170a1204ec081c09f0e41038e9688dab0c123bac0d740d988be03ac07192d11b5618240d98073009a0362071cf5d0d2e26d206cd2d11dbe182432286b103660acc1568517013a04ec1df8720815306442f2820d1c46099c7ae8b3508962d2204cc20d0322179471182671a0e340c003409190ae08a2021c0991d2a010c00b801f03f209c2021c099171a0244021818d049e0aea021ce950122063c1068043008e48fa048cf87008a00c4644821e811b4ab41028eb2806b00d4046809106aa0c2c0548107204212c42c1928f000d02a64038091811a00c40488267006a3e1c7f284b7254a162c6e4808c812300d464484b3011a0244083902106b2043a048c035096e32247c38fe50b164a94485408d806a0244031808d096e12c41aa8f6117ad02360488063006a3e1c022803109f24a9404684b31c8e14c424680e30c260dfc1ac838d129a38da046c031006a3e1c02280991e52085c00483550a1a023204cc1f71d2902467d1803500ca201c7f2803b1d2a48fc106404f914e373c70b403581320bfc185830901b200d40278f2900620c3c69b8103066e0d7c1aa81690122013c58580a9009e4bdc08489d9000d02a6054869f059a43ba048cc9925b2013c04881091db1024696c821701223eec736411188f2001a081c10301320c2c1af810f9f1a001a081c04f0132036417f80351a6e0c3c0b480310152081c34f40a9841a097c74a4099809e3ca428680d9006a013c794803d00622f5c46282bb095e02642c58f91007a2f441ac92a5009e02a46e48110815302a4009825f25ee085a054ceb70f7d02662a3803d006a2f5c2578c8906ca0cbc2c1857d007a00842068477000d00d62a38031009e3ca401a809901520d5401e80a50a1a097c97b40a9807a0d540528013042d02662a3803d006a12b4185809900c9029600d9076812302447768db11736362a04cc35501c6184c2978baf1e72001a048ce711dee12ec774408da4ee3b6201fc0b31c1100d601f80e3003a006c0aa804f006a3ca4946902106b214340758ed91da63b446ee8ebf14660efc1fe8da9015e38346f8809f1f69017628388c6807f3e8c5d7828f1912487a01ac3f3003a006c0278f29007a00c401a856101ce21a46348253052207e40d58d30806b00c401a80e304c500d61f98035083a115c00e801b009e3ca40188baf04be098c0aa8109041634c4757803f146616ca01fcea507fa369a01ac01b0a624a32018c5590e321d1c003400f83f62502004cdfd007e003c6b88031001201340bc4009801200fc731846b013e017473083c3027a01d411d87208063002401f8e6308d6027c02e8e61078600c46cd8337011a397401a82d307120f5c33a865324da3992046c08d1cbe0cdc01f80091cc611ac09e80311b360d54732800d1a25023619b803f0012398c09e805d1cc208ec16b8e6521a6197c2fd81ea80f70eac6808086807f399401f8e5d00ba39840188d9b001202446f4809900ea0f0c09e807b1a2602347cf8e69051241ec09a409980ba398403a803f1cba00241e1813d00f6344c0188d9b07fa0b4c11d833706b23f8472f4091814a111c91a905b24e100fe7c78d131cca013402e8e6100120f0c09e8075047611a4788400d804e144a004c05d1cc200c46cd8e671cca00241e083c51cbe39ac01f800d1a26009c84385b50302105408d400d9cce017473080090782397c1dc8e6300620d640068e5d082a02360188d9b1cca0ff402e8e610476371408780a31f9602a46b8403f9cca00c419b829f1a2639a483a84150032043c033400d828606f2004c8250c9a396c09d8e6500ba398403a80311b36002472e800d1ae200b404b800f007e044c029c04d012100fe0188d9b001a35c404b864d1cb604ec7328e6700ba398403a803f1a2601341a18fed1cbe1ab4230403f866e00346b8800f0062366c04b80091cba193472d813b1cce01747308075007e019c08784151cbe014c5e38e690b82))) (q (q (ReplayFast.packedGroup 6 0x2bc20b8c1c302e215e414f85990ab6151410c92ed15b219ec8f883eb0a85070e0b881c315e505c60b88a52853f2ba42248ae08387152c2b386c71e0208640e182910e9a2bc20e1c28904fa2b840da91cd15e105c614a847515e1003e1ce800f02e2070c7b489c68387070c16989c0838705c400781c31e42271c15d82f683870bdc27c8171001e270c28081c3138e095c2868c8f21fd070e4e1854d05c105c617b8171138245dc0c289a082e3003c07889c7092e257c85481711326070c4d0931107b60bc414f8319135a3b8a14fc00f0b36116a0e1c00f0b36151417b84fb000e3ea45c081ab05da0a6c2a98b1082e3003c07889c70b36257c301884d13861a7414f83091341003e00789c1073a070c166400f873a47044e3803102e2270c1ce91c1138e13642ab848b0386268498883db001e3aaa184cb7b000d070e4c181c312be0bfe88e839c83870e7428182f709f6260c0b889c3238214448b789c70d620a444f885450d4a15e4143821904fa06d40e1924f24b6270424084d91b7105c60b889c70612004a0b8c00713060c244af90490dbe19dc17f8993037627040b8884c85ff1b842d782ff063627048ca89a08613141c4c182f71fd21ad428889f10d620a1c10c839d0d4a31da17fc4830a0e1b7436f86e10d2219dc2d7901d097a0ce428742fb832238c217bc15b05f633644e382f71306236c426839d0356164c4e0859b1e650bee42689c319b2271c17b8983103a0e747b4895f246219dc359851085ef236c1ce82f713864c6c0ad81aa85ef0e7446d881d109a2d0c4e08cd9138e1364155820d000e4cb40dd89a107b6264c1e88eaa85773e2436785af0abe122c27c8547030a2684022839d061a264c26d8a0105760b147f342e18db2270a169cf890d921a443d78006859b268428182cc859f0fac31542cd890a144435886a509de0a7e1b689b6849f3b6497b88c6847707d48ab4205982a40f20f5c17b182a473a0e2d067000d06ae003817d82fa465452d417d94f625c40be8971000e3ac453e41a580b2068e0c181b3083218220cfc18325a21f220c7c2f1030640d49ba4187a03a060634886b10ee505f60c1887082f33e3478686d31af9057e13391ac82a32b44525891106f6263202dc05b11e9053e5f68044826f1b1c78086cf0b5e193a099cba722c9048614685c8823704cc09b81510f72166409087bb1c8a046a090c1510f7204dc0dd8121232a053c3d841518ab204dc1f581510f660f4c08d87bb02aa1ef42a88fb708b21eda0aac54909b23c3c245856f1e9215ec2cd8317060a165412e4151826e2dec8ca87b10f760f5408d414f87a21eca09ccf8d208e0f34720403189be00c209bc7b508961eda099ccd90f8104860dd855907d62e043a38f65060a128426c8dd10f7a1eb44b285511f6e0a6c22b8df70f55046e5c082ed21020e7208ac2872651044e20d8687098a4222081cdbd0961038e0db863681b715448e840d9891a12d2066c901052a243a065c5612361030e0e291568153151c88640a3919a20fc415818910c500263bd8008813f0a8c97f40998bca38da03dc58d0a5a09f202dcce11461014e28184fb019501060988fa100f500de7e5890a8057140c82a4011851e02140999304800708340c8802b1c46099c1068191005600dc00280031a0e34b4008854b18e100468d08011090e41a2008c0eb1c46097c1188e311842307c52f851909361a4435885110a2e13fc0088d0b06b6018c08390b51ae500de0158191041a010400280030056467c0c88005000600ac01b9127041a237c7118d0704be18348df833101ca066c27f90210f4d01061338e22806f467c41440339eba001a015c005000647045fe401189720efc04e8b9702a238a42da84cb1f8a069470d4003832208340018df5000a000c4408b630565000e02d84eb00a600140c8820d0006099c7118009085a03fc6748d1b06c22e02004c7a30f7605ec3c5400380b613ac19b84e30972014c0028191041a00cc01b800904be01046858003210e16d42db8fc11f8a18440158dbf0492041470d8d97034a004417d8e2706ba0d4c716868b1c5100ae19b80e3210d000e01580271c4e365c1ae8353020a38b471480031b7d0106440804102fa20e40c3884e80830cdc00484b90082043412482470132026c84381a30b6e16ec6cc8e4f0c2217ec09d809f1caa0d741ab8e510d1a394a04fc0eb03d502660758ce51a2234740ae813b034a180430286110bf602640f58d2281330cdc1ae83571a3e1a3469040418132027c04b809b029e348c66d846f00820f640434099866e002408284b90132028c6788d29098e3eb468885e702ba16a40d240a38972421c0d185b50302028c2638fad1ba9028e7d68dc281330cdc004810501d612e404c8cf102720cac1988d208133041407583370972421c0d185b50302026405480a309963e546e140a987923eb45cb8dca8147421c2da8181014502660c08337020a0d4c04c80a39f2a373204ccfc109723f8a004c4b90322388c68d80290136421c0d185b500123f0426384cb1d2e3f8c7464037832208c42a7825f0ace388c08a8d1b0d9e1b4444080bf009a00a404d90870b5e192c80985b9055a1c5c09d871d215a145a019c05b09d60cdc27184b9032208341b0836306b600dc12f8231006500de7118e8b1d223a3401b8d5f099e) (ReplayFast.packedGroup 6 0xc343ed825722ba04da186c47d09ee0c448ce840b076a14e409583e884af095c081429f817e40fa13dc7d5089a1f6209bd2b9034d040e09b87d504f6040c04686cf0b5e0c343ef4103826e1f5408187db1912114c3eb427b9f121f8209bc1030fb61f843ef8137035609ec86f89cf0fba0dac65d427b8fbe1f8413d87d7011a10a4333427b820646543ed41038fc2040c08d4137826e3e2212bc25709f60a3c8788497034e01b40c185ab0e360e1496642578b3202343bd827b053e0bb41798256853f151485d930d0f2d09ee046877b0f360bc41e8923284af2e043ce4103a56a069a046c7fb02061f1428181a7011a1e6428886b11ede46bc08d41038a06069c0468799069e144435886910c323dbc35292b902e2040c3fc8f210fc6046c0bd91cf05d2075428f8392820702343cc85110d72192c35886a5069e39dc8fa87d3036a3da410c87e3055a02e61489166811b0d3c046859b051602e4281810304ae3c842868c8f1995040e281827b0f8a023405c811b034e0d3c36e86df1ede19dc91887f902060c9c97887d284f71f1404680b909f20d3c13f91a50fa5040e26c829e8173046c1a781a702e2433c34c86291ed24dd43e2408d834e02340b8850306c10236147808d069e13643fc87e30a02144435886a51e8a0dac8b78291012613e48788345000d02360d387e301721fe424485010a221ac43488f6f0d4a13c40da811b219e45bc0b8829109f24c940468177207a089c78187d2811b09ec0fb808c8173069c3f180b909fe0d943f1811b069e0c9c0bb91c5053e1f4a05cc34f0aae1514281836d09a613441928cb906f205c427c9229064e4134081817702360b640108523238a02e43e287d304063f5a1bcc50306c2069a1b6c503034e122c1b2c17106c347a41adc18302350d6622f815a869f47043fe427f853609fa195c45f000d05562cc81550aae180c93c84d908b505560aa8899113e0cac0dd889d0906141c450834f08ae10f42cb8c3a869f2b7c522861505da0f34192840b1fa60d9a195c89f0b322e047dd832b08b505562cc855907d60d3c301815508b50d3e5c08fbb05da2fdc05f844d269a22d419588b3185a22dc35386b31de90cae2ac834f0a0e3df20d3c359034e0ce43c5878f090a140c1ad878308a20cac79b87890f1a1274020435b834e0d6c2cc878f0a8a046c19c878b261a1dfc6bd80530ef10d6e3c484490f0d069e3c883390f16069c3c691271f620024176835b080a1e1c1f6844d25e61e0a1adc79106721e2c88c86c90d4a1a4489380091f6215343c987cf0f1d069e3c8811b06721e2c3c78493090a467c0bb80090a963e2463686c90d8e0bb435281a709ea1e4a0d3c11b0a921484202840b0efe069c3f6433986720d6464483eb232a2e047b280410f060c141e8835b0f2215643a384d909421e346e885070aa225943bf8f4b0536115c6fb877c86b72e0418291950f063d94644806b00822fdc02284ab094a3e2416286cf11ae16bc2ae831b0f190d663c2844b0f0d0ce619c8006869f0fac0aa834583762e041358ef886731e248ca84510f050cbe90b804486571e3c2808b8105da31043c340a5802a0292193c48b19d909ae185826a861f2f7c0fa8d7c8613096c63042a7851a167407585491eca2e0423f8c6100ca2e94479826317aa15643a3872921e23fcc25389f6853f15e4245854709f248a408189ef133109ce26c8f82848f0a242bc930d07d205c2020c29f10f2091c020829104c215642a2829510d615e41448219111609f41398b8107d6101c06882dd192a3dda14fc2471ed20982123c85b0082091c4e68878848f091c44684491115091e7c69047079a154c22b8573112504c62cd89ec8083010409880330f0104c6020888d04c2211409882a711120fac2038f69017e21e47af814d042621ac05386a88263091c0988041111a211442d821104c215641f5841d01aa0a7c65642a780824caa123c45d00830984855804110f2095c42d85531f1a0f344778892808301043c08f5d02634c1c4444041855609848558747108a03ac448825d00820a244358131048e07e415380bf1b82430a153c2610e8e03ac44880ee82630104144886b04c203ac3a38891108a0c2405f8be920a5010613080eb0e8e2244020842121e22ae4153888b1f3e113409890630756221a184cbf70eba222406090c2854f0aac13090ab01d609743a3889100822ae4121842122ce222c13085990ab2151423d840f0896325422688891612221a020c2ab04c242ac075825d0e8e22444228247061202fc153886b14d2045c5ea9063008243c2184c88b17ee09ca170c2a9059b174491d42bb8af632ba14fc459111509ce225888884c322548e088928023414c0bb80bf0021071614491ea838709840b8885b232a0614473817b09ee070c4f291c513aa15e4144801313fe43c400341c3830a239c0bd84f70a8e070c4ff8647000e486c4ea41c38b3613dc2a38fa913aa0614473837b13f905c60b88a8f038627ec6418f6915e5070e0b88a8f046209cc579859b0386115c6b2847b15d1070e118827315e605c45478995051a070c57481c5053e294c14d85ad160d0a7e7c6859b0a8a486c33f845a838b4bb456c41c38462265422f81c314a62c1c36e8f6f038a441a0e1c45f02e22a3c118827315e6166c2a28989159905c60b889fb223a)) (q (ReplayFast.packedGroup 6 0x15bc64d825b1ed2117c074859b0ab215bc64d825b00363da422780910262136477c832a8263326c12d81a7008210c422f859b08b60c644478897079e2ee2048c44f1936096c146801b034e010421883d708be03d42cd8f690a8a26241f48c8707aa024405f8bf7115a22a44368d7b106502462ac80910c4e001c32e8b8107d62fdc17680ad064a0d3207ac01b01ea211c1e18c9b1ed2166c2ac856f04b6069c1da82a7022f212c225884881eb006c7b4883f073a043c07a85530711043e2cd85590ade137c26c823681eb326c2a2859b13122104007839d051a156412d81a71ed203d4428860300824da41ea84310bae321c3ab8829036e113c4248b8107d60e7c75d8e8681eb15642b784b909ca03a6393800681c3014433440df85360562040c4a909c9007693083608037043c64d80f5030204c400d82b9084a151464d828d0ab2166c2b7860304b64da415c8921003a3da40dc87570102037c82582a320f9037e64d825b051a15142ac859b0ade136430193690572248400e819103721d5c04081170522132c67f800920460a8c09b401d87e63f6430981b90991006e2cd85590ade136409883f9193606447b4828d04b60fc42a280df003646643ab801d002e02040708b8101a604d40fa817903ee3f6c1c840e18ab20fc4301856f09b2151418f83eb234e0492040d221075a328a00ec55907e215142b7801b01d2180c9b484d9161207d40109221063e02040708191041e1a1c1118457070a091c98683b1079a208402c8cfd03d623348f9894a8037006c00a801d07e63f648cc84c30baa132409780b5204104c62cd85590ade1364301845b0262001a0c0c10f04fe3da464d825b0b3615642b784e51df20604585427f830209fa177c453141109fe7b48c9b04b6166c2ac856f0e4e2c2a0c0c181046f166c2ac856f051a13941dc853907d106062cd85590ade326c12d8f690e4e100400340f58b3615642b7828d1936096c7b48545030209fc39989c901ea4c341ce89750b26237c6438f13139608dc96640f5993606047b4825b0b3615642b7828d04fe1c9c4d887331392046c4d282f505de109c00783b5156e3f4c5d280f506c90bbe17a8f691936096c2cd85590ade1c9c39983a502360a3417783dd0bae113c00790f11afa082c27e42ef9936096c83583631f1a3b8c1e9800e84ff046c2ac856f132e139477c89b108560f5c1f4934e8303166c2ac856f09b2180c64d825b02360a340c0817100b209fc9b483a305de3e346a683d5001d0e8e64d825b02363da42158431135e003c1538bf685df326c146825b26d2046c0b880590b3615141eb8c870eae064446e83ab1a1a337c69281cb03ea346213fc5590ade136430181710236116c4d18319135e0f4421582ef1a7e403c77141818b36180c64d825b04fe0e8c3f885590ade1364301845b06320f6c4d693110302325c77143a38b3615642b784d90c0609fc22d83191936096c08d828d131a0e9c02c842b05e64da469f427f8b36180c64d825b023615642b7828d1ed21514986936904fe3e341da8ba50fca2f541d5875684ff003c0038c9b073a12147b4859b0a8a4c342ac856f0c06096c08d8b8107d62fdc8f882ed015a1264262868f1e020e8c218895912d6140c13f43a388fa326c2cd854516120a3412d936907ae321c3ab88d7192a0e8c71084ed00b220c21d3c45b133906062ac856f09b2180c1c382f108b60f6c18c8ee2821f043c25c859b0ab215bc2728181074e0ee6146859b07da0fa21d3c7f119363da425c855904b6166c2b783b909c906060878f690b36326c25c85590ade1394146853907d2096c77c87f1000d04e61018ada821f0e9c79784df1936043c7b4825b0e4e04e42cd854503021034478840f0c4e1994918894a881f3da426f8c9b04b61c9c09c88f121e624ba206c4830306426c913869911d618a481e845311ca4c3447441818f2a489c3d141399936096c7b4817b1dca04e411781811c921f320c0c0bf076a001a09ccee502f6189c32c908d0f9a284c06085070725043e64d8f6904b604e42cd86810e4e0d8c08741399ed2326c12d8f2f0e4e137c1d381810a0e155409c800687f3326c12d859b1ed215146438f13046e024a0c0cf690302284c2838f690b3615142298a07190e11042ee41818906060484d43ed99363da42e8852f051a096c11b80931242466a1eecc9b04b60ae448f908b18a6409407743d7a6d2175a1e2c45313550f0e228800e874f0e9c1ce43b99df2001a1dac28d1936096c7b48f8d025e403c05a80ee874f140425c850d074a3da41d38e73033a154409c8c39001e1abc7808ff108b225721d3cc9b04b63da41d390471f1a115c1e683af8aa215ca1d3c5010236003c21384890a221acc35786771e0212f49188ff1064a4abc4ad43a5840607dc67343a1a116314a1cfc3a707b50e4e1fc851087231014003438d99f249e21c4c50302710de695a839c86db0fac05640f581fe03d467b43659c22341407b8dba86c330f4205435ba07a06aa1a7ccb507390c3632286b1228d09ee2a88770826f04dc0d584490fb104de0818137093a1f7413d8f690f86069c0ce830d09be1f6c1ad8764861b1d1c081427b820604dc24e87dd04f61f6c241811b0a0e069c83f909a84f7040c12bc59909be15bc67c8f2a826f09ec08d87d90fbe040c2cc844b0fae) (ReplayFast.packedGroup 6 0x3dc06480d100ca15240108d45018e04cc6428045230500862ae83eb051e02d459680c90042101403280d1027e0f9c5a5404f87d61014064828f016a2cb47ae801f051e013c16c904b0a6a1a4a0a2c55311dd03de7ae8065003e0fac29780ad187a05140dc40d19eba007c1f5855917ee006c05680d10af20aa484f40d197023d745fb801f07d6156405682d901920a3c05a8b2d00ca1524010804f1a8a32549828133064e0d1205acf5d003e0fac2a480b517ee0344064812702d215645c0841f0d960b6407b80211a8a160c0df416997ee049c06480d11eba019400f83eb0a9205ac0d4855d0922019c08f8cc50406088c0b48c95018e0c4c27c93171701080e068855d1eba0fc48f341a9970205ac5fb812701a23d7400f80b500ca152436581a909c2299c046806704061bbc16c8f1d06e60c72101c28f08361a0c1f18d011e4506a67ae801f016a019486b83e70c8105ae7ae801f04c503de147933f00ca332c22d40e79bb234bc07b8ece81af098c7684065803e3d749a18065003e039c06b80f117020c2c7ae92d90a1a098c78d40d782d6035a0bccbf503e505ae0738065003e4d52073c0e700ca3d7400f826517022dec1fa845f066e004c3f592d90a1a10dc33e8fc11f763b349398ec706a63b6201fc2a9007d039e00f801300ca2dec8c140d780ca2e041858b7b003e0fac115840301ae11445168a2504224d0480340d7940e4d04809406597023d7400f83eb003615645fb80ad06a609742ba404f8042479c95b401f87d606a4050804f1eba007c5bd8b8105fa035c1c1809301ce15841018065083a094420f8f1d08ba3e34133406580960192073c04b06de019607380650469007e7ae854907d615840d480a9009e007c050816b09ce05be73a82c482d71c6c172401f803e035e2a48561009e0fac79880a922a2065200fc04f01ae06a4054816b003e2e7c5fb416b87d6454429b8549070a30440b540d787d60ccc20283eb009e4544054831d233207e4212404f9eba08245c082fd07d6214c5fb80c902de02842b085490042013c0fe816d04ce15f490a811e809f0fac104885317020bf45fb80c9004205bc5bd80a103521584147854902f210747a9835306a20d541be80d7192a099c8d88cd3040e07e40f690a5009e3b2c45e417982de02840d485611c7e2e0410e816f015202840d484150ac2099c8d881f9100e3194271824081af035c11a416f8a9208fc2b0820903520fac10e8bf3059e32540b7820b054a05e211fc20916f60fac2028fbb054a024a10ec20916f60fac1b780e7047e101c1c080d7043908fe10483eb06de039c0d48549254210fa104cbf7015206a42b083eb0a9208fc2be8bf3041205b4121849505ba2e02104c209048708fc27d80a907d606a42be8549188e4642120c50d049d082605481a9047e15f42b080a109f609042a48b8309c230f4121843304ce0f7c3f782088487143410b92d925ee39b470085e304cd09062a483eb0ac206a4054823f0afa13ec1719165080908fe11f8b81051e06a42b083eb083e0b6419a8241028a0adc8cc424193a62fca11fc0a9035215841f5854901ce2e040248067046a0b7418e9313004108d610e82db0709087608f9025012506fe64a8312815302a46448537174206140d483eb080a3eec049816b048a19040df818b23c905ae034811e814306a41f58549170202841888305061605ac2bd85370be23ccc7dd8335182105ae05080a9970206a41f580a904d502865c081a90ac202842bd85370be215bc0b580850d9505ae2b083eb0a9211b47dd8353182102865fb8b8107d64a840d485610a920b7494d8f77192a4c148b2821d0b0615bc1ae906303520fac2a4856117024a845fb82dd02d64a6c7bb8c95260a459410e85830ade0d4c20f85df014202fc1768a5b23ee414c313865922e50876147854902d60fac2b08bf725362e0495081a905ba006c7bb8c95260a2fcc0b780bf21e216342b686db07c2030c22e821d001e06ac8298f6f0c8a4b2210ecd5513ad05ae0d485610a922e0416e8bf317ee0fac950828f019217c4010858302d632540b78ba904e106a65c0821d043614ec7b28d9104b600840ba830105b20bf49548fcb04fe0a4c7b4871b08660f6c27581a913b6090c120823f1a9e3bbc76d8ee91c2a378c738809b00ea0f040798234852709fc7b2821b043a008416c829308ba4332153c4e50d290a4e7b2821b043a096c010853b02ea09fc17e82d925523f2c180826703530f6c27587ef03520822115c22b16a909fe7b2821b043a096c01082fd05b24aa47e583010a7605d42b0846d21560f7c23f886504123cfc0d4425b84323eca11bc21d0a7605d20d4c1a91889082627089f282bf039c10e856102be302a0c0c55d07e105f617c8b8a82cb059498141798a1a0822098d1e100d9043e7d1890a81d30a4c88b40919986407200dc01b01224c247b4859b1936096c07480f5925a225a074c5590ade1c9c22d84d91df1024604880f50b36326c12d801b034e3da42a2810f01d204c45c08bf705da02fc15388bb131222f4967817c8263166c7b4854510ba22a44568211247239e441940e9821e326c146859b0ab215bc12d81a71ed215141fa80e9208e3e3420083b514ba00dc22b83cd00822e9473c842b1ffe028c22585530ae6304c5a340e987ea001a048c59b0ab2)))) (q (q (q (ReplayFast.packedGroup 6 0x2aa44f3855304462a2424285031e6e2a540968b43120904b627d92e1124604b211acef1000d088e0098aab00622a9411184931555088e1118aa7045712740034223954a279c4bf922710f508767b7915512fd082682b8aa884074d8c4ab41ff8a062c9a0f0c18b0821077e73a92610969076e1ef8f2483a70634857804483a34c7411441cda69229320cbc5491e62065c7aa840881c307240bb8f890d923dbc11780bf051a2a8a000c00101c1072e0008f10838f000439041bf800209ba0d4c0010ba5064e28188ca831f140c4a94169830601020a9d2551331050e00d84e2827b48741788b128267241c909893682574bbc51f41278be2006c12e411d968e4ad445b4103968a127459e40ef851243c2057c3d5029a1692055cc1f0396312201dc03b00d20504011806d04663b4c6bf8e951dae03ac706813d08d22dc40fa8e7e807701a401d806d0156050c76240ab82823324034803b1b523afc71b8ed307fa0cec2058041131e05ec0c189131fca05c2047cd151a8e12ec6ab408983be064a005c9ab114a00c40054075914a002e591800b14ca084c0c19001164d002e591800b256a2ca2005cb230306002c03a8a0f0422001c24e9003164901d60c18f691542068c003849d249a2c94402876b224603e42d0869880172c8c56a8075141e068c02c800b100901d60038ad50a8a2c8c2cc818f261a2bea037c085247d0146413811b00a2208c8de806f0f523af415f822d020501be028882300a6209a028c051100620642259195101d014622688188033014402681b08003000400c82ab002601d47c486c90c32303c385806f003e1d6200cc0010032159c2a5800080e7007c003406f88961d8200cc6c90c3201bc03981d10d921a9400c808917661c2c3b0844b00421d62044c075011201d41ce40898d9202242a380ab0af2023c85080af1e1a1d9a057c4490ec1023e04786c8815718d4853873481131db403ac00100ea01cc5da8f88803301d403980890d921a9400c40899f120002038c2f7249a046a005d24d000d000600586170cae00040b4400b8002002c607870e801700043b18001089600843ad4001823a0004005400d81823bea005c00b02b602240388073015602bc006800b00ea01cc0d586f901de39f40fa8e8e81df01bc0398259026e1c44374814d02f6073415940af801a01d403982a9015e03bc39182971d0207d474e40ef801602bc0388073183618e41968c0f0e06112438040af8e76112439c408980161bec396807100e60222055cc1b0c6a18fa047c06f00e618640e8400d88ba0032044c713217205ec375401989e61cf2006c3cb0016003487181c6801b01c403990431bde49ec6f6800b08c601c403780730e7606ac0e987028017034400340018a8a0224005808f00e201d4039845f0b32000414780ab190e43c407781e1015e37ac0938d9d1c060064742847f066e03ec00681531a2e17e41af85db246a3a0a077c5450b3202ac64380ef070234f2077c06f00ea02bc14780ab21e2076c6bb40af815615142cc8c87070102ae03a806f17ca02ac97a8b9c8157021405581ff1e3102ae5f2807500e602aa000c07500e600045f2903901574bd46284001823a000200cc3df20c500068318019026602ac2cc845f1ee203bc0578127000200ec1b1835f1e5615bc08485331f99000619b83810002023c03a806f1b1235a42898cdc81df162c09a86bb119e39ec27e4019826602ac878828920c60064094812b01de0d8c3a3412b85123e7a00cc49d066e117c0d4812b254a021c00c837f011e01c403a8df31b2637940068cfa81df043407781bf023506a6191807100de01cc6ad81fd040235646b184bb1aba0d5c6b041338b321c24055c0ab0e26424c37a90f10512080c38840ab8b3204cc878874701560fa479984a706462e041048453089a1d4a055c59900de01cc055838708a6116c3aa86ff0e8a0bc492540ab8b3202ac22d821c815716642a2807304464c340d486fb0df202ac385422380ea01bc0398707212e1db210ec06f00e61d2c3a486fd0e820bcc925420980de01cc37e874f03a22fbc8fa41a9981e187c35c8599226904ce144813324ce115c926807100e606a437d86f90dee154c13a41a980de01cc0d4872d1fde1c8a099c289037e0824060813308961cc2104c28900de01cc10486ff03521cba104c59917ee2e04095812908fe3c54350420380e201bc03981d383a2185c8048c1a837f01bc03986e50dce06a661890a6823b006c3bb871f023a0a4403a807303521dbc5d986ab0c76429c39b82a10e56154c85941a9835206143b1844d0ea106a638787770de61c7c037807302f606a430b81d2835301d40399094823b1c7c08e807303521cdc2bc81bf190a1bcc3b7818316561dda0dfc1a90e6e04746be806f00e61c3c379817b21d2083c0fa92fe8353429c31c866b02d301cc03a84f30eed047608e801b08921d8a099cbeb214d047600d876881ef008400340c7a3420b4a05ac5630005013e569844d15cd00fe16c916480430fac203804f051e01947ae80b507d62cb403380d1003e00841328013055202cc6958eb5007e023441387d10696051201fc2a901663ad469580ff007d008602783eb080a0a3c0328f5d016a2cb403380f701a2007c2a48021174e0c1416c855d023a138416586828043007c02783eb080a) (ReplayFast.packedGroup 6 0x60c20c86b115da144205cc13d017203be54684491515037e0b481708173037c05c8297000a001c007821101a2245c3f9804081bf02e414b84e8817303dc4fc88e70386057c4ac4073991e01cc2ee408d8b5206a2034c57901dd0006002801b000205444ac80b911a625ec2838fe91b1a0a1c00cc2191cde0e72000c0010032037c02040198172038c002801911ee15e414490f11229006600080e3000a00642bc828721e203da00cc23101c60014020922702b205c41488ccd030a0b3487f40018172001400c80010036240a000c0b90002006492b88f68033141c25c80e3000a151400c828f0b1a14342ee85c700d101ce12c9368803300142cc80f6800302e407180050a8a4694000890313ca2f4c2cc80728003010428380b90aa200142b18fe90a220a4414c86b10d661abc35c86911ede17ac30586771e02192c88880191fe20acc0e184650ab608640ce819f0452147c25e84bf078e066c0d6850b04a6023406a814b0202000433e81bf089610da0cfc4650032067c26081b1078e026e04d80f9038d067e10c80050ab6066c0d6850b213a023407d857904d2038c0028545254616349b4821c833b0014117819d035d02e62a8800502a2141c0cf820f01723b7c0e191d104320104148851102f61acc1c9915f0c16463c0cec19d036502e60718005041e46940cf850702a2279410c80410a221ac435786191e02451485181b50171083e0cf8151047a010428380051c9214440bd81c30d621acc3578f6f0c163c048aa8227231e428c51c820f03360a44894423d833e141c2a8925f00821444174844d149d067e0cf85070aa200144b5925f003625ea0cfc0e3000a46944bd85070af2038c00285110d5e457c7808ff108ca03bc007419d81f2066c285808c82a301042a8819d0a0e144435986af0c5e19dc780922f09823fc428f832508ae08f2071c0e302a2160c0028545048d038e071920a82a3038c09e897b12d60e7414a847481c7067c0b884f7027a038c543844d1515038e2c5857d033e05c427b85831996494c020858b000a15f40cf817102a2114427b8583199604f40bd820d01c645040e192cb02c23ccc254850d15ea38ca0a8c58b0b0615f40cf81711996001427b8ad10a0644740e1804102a208647378acf017615c20cfc241027a162c0cf890303122a4c2819239196a083c28d82130ce608fc51c419f8482067c48d85030489067e76f8189238a090c12085030a12067c1168a56833f06241208497027a1cfc0af92d1008206441068645033e0acc1568e2f01fe04ec0e54245906247a2121c2411062125c0c88041027a083420c86b10a2e0e641c583951ada38ac15e8e2682c30e342bb40e3922e3eac54680e302c1090627d90410a06423c34890cf008105860ad8160827b006c002404fa3f2003a002c005048205c47c486c90d221a94027834f073a152c7cc911f131e04f43e78db2809f00140278241800a09048e09040848300148ca91c10ad108d600784491321013e0b892b504c10016027800515ce112c0108adc800b090411a800484832b9c225919515b908fe35386df223619ba11ac23515de11245734235933608d452c8af9047e24741208185009d09060208213252a05c211fc37b04c108d64cd894313fe08d41488553047e023457c874d0dba3dbc7ab90f3017e2fdc56e4235846a08fe7ae8bce846b32944a182628457464c0204099832202620f1c1e30865088e237820986b6003a03fc1fb00fd07865fb933683a7158c7c041c3838625620afd2d10619048e26f9278817b02f40c680450af2001c79a8208817b02f40f08bd709020864352857902460a040da822303a502f60f08bd7091a123c2b180bd02bd078610c85790a8e0784022818b0da907860f08209960a113459441e1843215e42a382c10da9074e5828b3b19662ca20a9c1e1091608642bc854703a61b52096c12d04122a9c0bf820715563e243648f6f046a08ac2a3848b008a074c4bf8177031640f451e85790432054a115c22b154908d60bf822b030a2a92115c97f040e4b54555420784122a9c1158207000d08762b68d50840f081c5528599043a2a242a2817f25c22aa467a8a94843b21ec4bf8a3d0426001c1038aa503064004554420784122a9c26c824e82ff08741038aa5120a0824553812d10f608340bf897f03220b9c9688e2309ba182412c823f151108761038aa5120a45d45554207840e30245554207841208d455340bb8916453410c84d90abe02ec269820722c64b1205dc48b229a08642bc85470abe09141418b670176162c613904c8413141c1048aa5237e2aac10e84b90a1a09041218007049f04b42ad9278848704b412c80071122177479a4241897214341048aa5237e2aac10e8c8f04473cd4003421d920a088c51e887b0a220874358422385122aa409682191cdd082628385110d621a444bf911110f504b61118a89025a2a9c1048aab0a8a090c5528483000e166412085071e6e2a5497089051c9221ea121c12d154e279c121819d10f5090e1218a95025a2a9c1118a8906361acc33b862f13ce15541e88fb708ae141c25f84c10a3e0c9411ed0db0479090e0968aa7030a24144f3887b1dca25fa120c12d154e279c51e80df10f508260968209154d04b60968013155504b60968006847f2d5c3f3412d8a8a08d4552859910f6)) (q (ReplayFast.packedGroup 6 0x404071821f137e01ec5a48b0f222e489431382170cb203f49a1800081fb0bc480640db800a036c2bc80e3043e460c03d80fd1e1a17cc27e40fd80f603f4001410181c63d7410f40db81c6036c080407b80f603f607180db8042087a03dc93f00f6038c5a78503021e03f477f8ab501b6041410b40fd821e2d3c51185530e9a1b747b780fd127d043e0ad80e30522043c08c821f26a6329208cc30f02b5043e14880e32302087c144821904fa07f45a78503021e39bc10b410f8abe2b5c1264105a67a087a071c00501c62d240c284f7020215e40ad8f0d156a2d3c281893f070e14444df82e91171040649f807b969e29e403d89be81fb474c4df40e381fa04040718a79127e26fc1099239169d038e35880e3010a08b2071c10501c6160c1d98b4e820b0f3484c8b4e8203014c5a740fd937e01f445c40f3a63a09da071c005261a3ee45a440df87a2000206ac6211e0247ec5f340d385e6000205ac497016902e626f8ec9020502ae49e91a1168d027600292e080fb060c20c407b86f622e2030c1830a39017e0028f06809714f4246848f062e0712023c0530459009e4428867052e154c442819323a1001600285890a92043c0238027000a14942958a11000a037c0848dc6808f009c0028581008e0d8c23f80b8808f00142c48549021e00140838c8c804f0014119800501be36d400285890a9200da002c07d00f600142a3854501e612e4023804b16e6312461789b31fee3f142da8027066e13ac63c4027800a151c2a48b8500be018460f8023004e03ac84580d31761012e0238587000a16242a3807d013a06440f7871b01e601ec2a2854918de2dcc6248c2f18ba26cc63c84eb0096318c0428f72809712e400285450662319c1dd84cf172e198407585a904c608c4775404780f600142a380ab0322059c0ee81c91732012c0238c6f16e62e546318bb1072e0d1c34480fd18e502ae0028c79000a307c03e8c2f02ba2dcc03d89b30a8a027407984b90a8e13ac19b8b850b6a3f140d0409d800a2dcc60f81ad185d01f600285470a8a01f42718c7880fb01ec00285890b0e31e463784cb18ce035403e81fd03d901f6002807b09722dcc63c84cb18ce131c63e8c6f00fa2e5406a8c1f1d4e151c2a280030bca10cc1c3807b000a31bc5b98c670682000425c83671ea231ac7df82d70cb630fc8e0837480fb001463c8c6f013a035460f80290682151c2c485450b0e01dc0f980030bca10cc1c3807d03fa02aa03ec07d060e170a06ac0050a8e151406a85cb02ca06446318023172a07240be40d58096172a03dc0d500f6001460f407b800a2dcc03d800518ce0404082835d01c50416079807b02020464002836918c600a419b84b9000a0b4408281ad185e131c63e83c90652198c2de813c820b00a419b84b9000a05442da8fc11f8a0ca408283c9185e131c63e4151866e001409ed087180104660028c72820b05740d0410180f6151c2a2930f000a2dcc00080050686319a03dc0f300f6151c2a28b9081db140c59d407b970e333c19885890b02161c000807b01da012408c81f081e700145978c7881c7001463c40d581c603cc00280d506ae31e206ac0f306d203cc2a385450a56138c08080d506dd040606f8005020a04045e64105800a2ec4002811918e504062a38549020a0e82079c37100022e1c03d8cce81db151c2a483510d6d038e02580050a8e16242a4858703221c6c5cc8321075205e206fc00518b9037645782f5114501ee1a48ca88083140c542400581ba00142948651008200142a385452581010602080dd0a4a01ec07280050a5216042a285491e4e135420a847b03ae333a03dc0dd008201ec00285250a5a094415c92c481bb001429580dd09964b5c020824b0b1201ec2c08249058d0376020819b046201ec1558545191a0ae412a8249193a30645ee813b01be01440d380dd1f123f4436785f917b2312c0d840df8b1216042c380f301da2e1c36d81f0808304042a380e3032201ec00285450a92037c2f28a4d01e233a40209349000d037e06f8c228083151c2a2800109d60102080c54701c6064403d85450a92098c61185e5001203c4674842d1915038e105807a81bf151c2a2852b185213ac1b78105175501ee0fc80df000a151412f8c810a8e14a42c485270b02161c00980b300f607f410087a681bf1494296854503f207dc8d840058a8e151427180050a8a143496c8cd68173152400340418852333a002c1f50a92143466b8a330a8e141c281839d16ba46842a58c5f129e0f342298b1b260a32fc80b4001800a006c00080df000a02e42cc80411e66038c0b884190201038e071800502ee060c94481708003000454880b9000a037c00080e300d2295414a813d1232000400280e3017201a452a850515c504f614a822b01bd0406358913481bf001406f8959003625ec00280b901df166466a40df8cda001400089970172166492685570a8a49e47b488911e66007c22d83eb1eca083423e81b923e2165205cc235000a006c07780b9000204f406f8a55000e0014050815a81bf0404003800501be136499684511591037e06f8041020205c40a5c4190619037e071800502ee4a2406f413d808247140bb8007017200040718005030605ec0b8928901422462080c00500022bac00380e3020205c48268311262a2b2a080c041001e) (ReplayFast.packedGroup 6 0x344dc800f00ea26ac5c08311020101d600591328067002c00680ab137100b6006800b00f626e4067800b005a003c04d807d231a02bc08d402d801600cc00689b9005a01ec03a8ef11375026e0058033001a26e401682ab00f601f4188899f078649340b084d900ea26ea03ec0330016140c00689b900fa26ec03d84d90a221ae4325862312de001c05d8dfe80fb00cc01680758a02144435c864b0016188c4b782891cdd00b6005800d137200b418a8237227500b6005821912de086c29f8541001a26e40168c25096612bc945858b0d0a2a8a016c00b001a26e403d84d913764c6c46c81850586267c01683c48067002c1ce402da2a249f2006c00b0066144435886b90d22192c311896f005a0e740ad80531f320084006899e805b0014005802d12ba01ec01985110d72192c311896f0d5e3c0435886a50b324c344cf8075073a121408a8f37013626ea03ac00b109600cc28886b111b2304c1cd403380162072016c00b05fd003617a89aa801701ec00680ef0066002a006c07b001600349268032801b01ec006885f005a418c1e6807380fa3de2016c00d10be060c0a58a1a801b002c7ae8007001a03bc03d400d805a01d403d80db000d002e006845f000e002c03980b90019002e005802d01aa003403d807509b24cb42288a02801700340af800a81ab0034005815f00e6003422f80d50172001a06ac073005a00340a68ec9143d003603d800d005a035403a8a1b01b716647998a1f01c21abc78091fb1fe1035606d807b01ee03ec2cc80d5103503ee30d8b3e81ef002c10882970fe6003407b911d168103de03d85991e6622ca06dc007001a036a070c773143d036e03d8599005a0aac62c400d801a002c0c4849703920aac06d8191041a097471140db80f6002c0c48497039201cc155855b24f2064410692d11c5e191415980ff20c6403c685400d801606248a08a1b238a06ac1448219116236ac03e81b50c8a46dc13e400b801603dc0064075805a2872030c4310001003600582ab026624dc227892b17ee02fc861815b11f5002e006800b127201cc15580611276304c0c88835041a448c3b281a31c5e02fc7fa4061801a002c49c807b00e6127400081a51069002e006807301c200b4005800500020a3c03d8599004201d421583d7190e018406d400b80e60384016807b093a038c010800b01824c040c191231615038e04284fb07b22e8a070c07b0556316a006c005055601ec24b802d001a166407091ef030a13e412b8bd305c1038603d800d0b3201cc24b802d11da038449580d521e5038603d859903763ccc77c400d80e6125c01680f711da24dc00680b9a0ce3bea039c0730f3e205c05c81890f4204dc11687ff08a63ac440240b9902e00b488e87ca813712740004073902e072403987ff030a014c40940738f3e0e1c01087ff08a62012006c8ed12561e7c0068936806f162c01b402d855601ec2ad802d0136493405c8123000201cc3cf820d106a0164070892b085604c469240e180f649342ad81230b323ccc00e81b904d62e02039c021013602e40c2807b1e6a0a3c2ad81230b323ccc286807303fe140c8cb40b9813600b449c80b9004244f205cc28f00f61664136809d14e5026e016809b01ee01ec05c80cf8062000205cc937055602e4057879e817324dc03d82591eba1a5410682b11d25026e01680f7127100b6016809b039222cc0bd91c502b629ca04dc09b000202ae018807a813702e40558291246e026c067932d000d02ae05c81c9055608340558ea08173072403d84df09b2000404d80ab82b60a540d5886f08a20ba48f1409ba46e45bc1ea8507167d00b603d924d0b32117c2ad809b0246000405584d9017200b445a85510a0e1dcc92f86b10d5e21bc3528f01051208647dc8c7726120554593402d82f601640d986090c1e2f647b786b90c9208bc9588f4f018200b205cc339102a05ec2838773238a0e4c3588137017e186414491b481571d1c03d409b80f6493422f81c90ab60aac409820d0136000408192791166064428380b902f638bc07d8392813701ec926881303920cdc03688b30322365203dc0ab00f63e2436486cf0da23dbc5ec85af0c9603f40718185008a05dc0708ab3073a1d7c58688b705664b9c156822f237e06cc09d85090135038e03d80e300f6152c0828f890d9e16bc36486a5021e04642d8899e823304141ce410f80f6152c08280fd1f121b2435286910f9e0e72082c07b01c2047207ec0fd020900b67b7861903aa08bc0168454820b01ec7c486c91ede046481e91c100f602ac0098f890da2192c3648619156624f453b82ad039e0a2410c8c3681fb046403d91c11fba24f206dc89908a62292055c0ab00f6470445b40ab80f6036c07e8f890d921a4424b8c13196a02ac1a740fd81fa046403d80db1f121b2434890cf257e29da07ec07b01b603c40e08bde81b703f406d807b1f121b247b78105238222dc49e91550739038628191bf00f5036e08c80fd00f63e243638f010d9e16bc08280db021e470427b893d01c2011206dc15b01b5041603d8185008a05dc08c86470209046666c807a820b01ec27c8105021f001478691c11789041603d8185020a4704586410580f611448e08b40820311444cf40fd80f6038e8e08b4681b706ac3278a7680f7038c10f807b004224fa03dc0db1446))) (q (q (ReplayFast.packedGroup 6 0x10cc31981e303ca0282012c02900463d740168319061203ac22f81c9055613ac7098cab0116020c2fb85c100aa361c04b8079005e009471e81411a8101560f38ea48053008c642818503b5008e7c693490b3a0a3401182ed005213e46428ac70a7214dc29d83811dfa32dc1758fc31a6d00a6011904708ae3e341e693491eba0c2402a802908661c6c031843b2331018e14682250b3a020c03d80891d6e1f9202ac177086602e450c818301b900a605c927f1441008e2ce93491f1a0cdc7ae80eb08be072414682ab01ee022c2fc8feb0b72018c02a810b0d360ddc36b8083190a008c014808f156e0c8438d89691ade079c955408f866e03ac15580e502860d5c25c808f1c7201ec6c1408fa52e0e0471d807b1b09018e075845f055603dc04585f91fd631847c69349066e167404780e100c60394642814306ae12e469c9297070234ea047c3370b3a3e3c78a8ab706a2351c6a59297097204e4286808e81ef31847c6859d08be0aac07b80fb1f1e2adc68440fb80c6341207bc59d066e03ac0e4810b0d36020c07b8d6703ce381207bc1c9066e03ac34d8ab71ad6079c70340e58392384c6a0869b06ee361c014807b1c79018e07586db00c6041c7968dad1bc2384c8308bad011503862e78cab00c63cb205cc00b01c22afc8be859d08962cd45c0847f01720392070c00b01c20aac00140e180420382077c44d001503962268b1881c7140c15691d10c8a192428c86a50b5e3b72070c44b1669036e143915681ab042461e40d1867a0d9c0004011802240f2002c0050575033e0028a5c817700146a440b9800a23ca058c005182102be00284c88157001415a40a7800a4a6a052c005190d028e0028fe6814300148c2409b800a2f4a042c00520f1020e0028f3880fb00140b6407b800a07a203ac0050b1901be002854280af00142b091430a8500ee0028f0c805700847ae800100560e7408d84350ccd00ae01d802b002605dc02b80bf0241015e648822e80774654006402b801a0114015814f1bbe3b02015c00d000e0014009804509ee3c3429c852f0a6e14ec77e88f31f190036009800d005500ce225800a8057002c22580f10ac90036006802b01e20004019843503c21f3405f9012806700ac81780f1238228ba006cf5d006600ec0158563000213ac00689f501e2152c0c880eb00de1c940518a1310c61c746878df90852015c2848671089e071a037c005051a404c05f8135000e3c341d58f8c807700cc52640378892002a019c03301e2158c01b84330076098c3fb8e750042000418c83db18e900ee7ae8033000d00de019803717f6001a01bc03301e2158c3fb84eb03a500ce016802b1f121b247b780370076470405f80f1006628ba01dc0050af200b42ce828b026a07a42194037805a16741458037017e04d40f18d7d052240c422b92de806f3e243648f6f005a00ac0788f6313ba00ce77390f6805b00142ce828b09f601bc6438085027e020c81b819526d500ae7c486c71e0200ac007904708ae472c1ce402b800210bc1ea802b073900361198563002600ec1318109247d002e0198037005a09740058c9f00f5002e00680010066002c03d80370fd201d4556843107aa161403e887d26d24db203ec56d1c1d01d603d8037006600b462d40378066002c03d8037005a27a403a8aad0b32499c8318f3308ae0f342a98fb7156101d6019800b00f63d742278206806f001400680010066002c557807b006e081c1798075005a27a42a983d107aa2a5c5568599261a28fc14d8b11156500de019800b006e2aba03ac03300162abc03d800d000200dc10382f300e900de019800b00f603445c08bf71302241c176829e8067006c03d402d80f6006c01b8007001a000400580330fd200dc5568431005a26045c0802117ee0bb49308907017e175c81f826b155d00de002807b00fa156c93c8037001600b4006898117020fac0108bf705da241c05f903f155e46546ef8237060a0cd41bf8c1080fb01ec005887d001a000401987e900b200b455882070856141c036850d1aa500de005807b006e42ac5564037805a003403d82a7005a01ec19585f1170215ec1354033800a002c03d924d155a09640168ab10ab600340008033193e3d74072857b040e108c13d850708ae044c76a40338d2a01ea016c00b00f600b455784d922fe001403d800b0066081c0168aaf001a000443e848b09b226042ad87e900b2030401b82c519d602c46298b3704e500de01b81de8067002c03d802d155e13642ad932d24f22a62016c00d00162604000807b005a2ab492687e910fa060c89682071702029c176812a805b002c43e800d001626040008183121a2aca006c005001601ec00d80ab155e003443e802d1562137424e83310c6245fc5568981014a081c3f480c10306109c6d78c531c8500b603d800b003602ac557800d10fa392448380a100590036006803300f6006c00580ab155e014c559403380f6006c00580ab155e00cc5568a9707a60034068820705ea01d68408ab2806701ec00d800b001a034410380ab155e12740718ab1152e0bd40c3402da392038c003400d80f6006c00580ab155e241c0068ab11c9221f2006c49d268a001a005c0330002002c03d800d137200b44ae829700ea3d744d58fe913763bc426c800f07aa108c7074075805a0aac03d8c5b0016) (ReplayFast.packedGroup 6 0x120c0828039224639240314039817201346638044805b00b41144015a08e02fc146812f08ae48fc2ce801b1f1a0f3403f8115059207d40fb8ee100761b4c00a80390232043420a8417024a027c29f84d7020e0ebc00b4119a47e3e34146812f1dc200ec369801518c2006c9498124822b48fc7c6828d025e008c15282a3022a0f6404380150249045691f8f8d18c2006c146812f0466098c1ef810d0756066401d411385fa0c041ed410f9d720992080c30b10c100062bb8051000206f46998a051da50006768857700a23b4c23c8a670002105476240dd8892113406e4097903a025a000c33f000103b61a1800080b3016400040e988560002072c3d50001034619d800081870d2c00040bd8846000205dc017017602e401080c508a6014c07540bb830a03ac01080b588a6031204bc0970066031204bc01701b2025406d8097002e036402285930172040405a851f0b3e0a442ce8f5d051a35f40fa87e51f4617341de87be816b424492d4097806e0bda04ad25f052a146c2cf408f91fa05ec439408981d20252033c137034e0dec3d1402d8426084404440178176008400b80ef01c9005e05d802d017a2c2400b8295052e023c05a82890185005e05d8b09002e2dec01680bd246e0f3404b80b912ee0c447a680671e82034204bc02d017a025c156864525a20e7205dc00b089602ea006c00d01d902e600680b8804f00340134041801a0102085c00d25f50266006809880a30034028405b801a016a066c00d019904260068514820f003410b4105801a1792081c00d08250406006913e81ff00344ed40b3801a02ca07ec00d22a503ee0068a4881f3003458240f7801a2832078c00d125103ae00689a881cb003458f40e1801a2a7a06ec00d1629036e006898a81b300344bc40c7801a259a062c00d136902f60068ac48177003459d40b5801a28da054c00d1269028e0068946814300344874097801a254a04ac00d1455023e0068a84811b0034531408b801a2402044c00d13c5020e0068a6e80f7003447a4079801a21da03bc00d1145018e00688e2809b003441e4045801a2152021c00d110900d600688ae805b00d4017802c806b0084016c00d073a254c01a80b9005a2a14021829b053a00340c4903d0c4e16bc1968bd904264b6c3ba88cb1b561444102918f03aa142477580950119010e006839d12a600d405c8189005a2a1410988c9119500d600680350b3a0a340168a85073a084c4a988cb02f6473c313832d0b5e075403b8ca701762c7c22992b1167600041f78bc2806b003401b8b5a805b00341ac8b5b050a15e401688bf01de2c7a016c00d06b22d6c2ce8579007613f4015c00d045a3ee405c4029801a063a009c4f706060362008c579043201ba006c00b001a00b419781770022004c7c486c91ede00a2009c02d005600442b1815b02d6004a015c00d005600b60088006802738940088013001a01340548006805311241044011801a00b4014804d006a00040118013008a05dc7c486c908be47041ce80110c8e10a401080bd14d90046009804502ee3e2436785af073a191c0088a9d06362b040a98a4680233e24368864b0d9e2f642a59085056644148df81b3077e19c407c8010806b01340068023002600a40228563008613e4011818d0316158401a83810956413c25182eb241a34da021c04d001a008c0098029008a158c27c8023031a062c01a84ab0946010c69b838105d5010e79280a2806b010c44d803504ce0b140628f0a809b0034014804502ee013403191bf09fe3db47c486cf0b5e145c90891c10d9218649428b1a80c70134014800d008a05dc01691c10a96051c908819b1e52253a026c029001a01140bb802d009a47040008f890d9e16bc9588926809b00047c486cf0b5e2f643648f6f0c32470495881b30a2e0e741a591552192075453080bf00ee36da014cf890d923dbc006802d070e46540c2800b005247041ce91af22aa112c10a913914da3bfc0bf4029801a06148ca800b2382112c4994011809a072a006c00d00164704014844b00f100360168011001a020c7c486c71e021b3c2d786c91ede056c03182230c9e01ea041cf890d923dbc0118eff00c6470403dc029073a45544a5400d8022003403d8023039901ee01491c1006e2d4a03cc021166500462b1800319b201e40098f890d9218d47b7801100c601ec5e0807880f70a3c05f822f02ee08ec7e340798052002c8e0844d162d018e01491c114fd015600f8002805b00a401691c1118500b6005844d089647044509195115900ae644802a805300b40108028805b00cc01680ef23822c0a017c023000d00b60178f890d923dbc3488029005a0bb424c851f03a100b6014802d005e124c8cf81771f121b3c2d780db1f8e00a427d81d9138a0eda016c0551f121b243528485005200bc8cf81770d2200b202ac02f233e3e2436486351ede00a4008818310e900be7c486c90d220d3c0bb86a5073a00a4242802da65e3e62014c0b501e23e243638f010d921a9411882ab005200b4242854b0a0647f4337874d1f2605240b185a7088a002a016c02906f220ea014c0291f121b24968881c80533e243638f010d9e16bc62184570a1e0f3405a8c03018d00964a489c906f62302011c20b0036008c6be906d054a098a011c59d051a0c247ae8023005200b40128173001a)) (q (ReplayFast.packedGroup 6 0x45ba002c005000704b40068002800b0034002800900420a548c9801e8043020c229808c800b0014006c021002e003405d8185042602e4800817701e5003600b8021001a008c01280a1019a0452012c01706f6025a011c04305aa0132010c00d01f60364010808b00820e1c28882e900f100860c280b900a6005a006c02b0019007e01a845300ed0076242801d0a1e4354358838f1e1100761ca8c9280230004003400980fe0034000800b09ee00e2002c0b501d5000e22980e08003008400e8191004200240088003000a00741e680011f1a009401180b907d6007c1768409017e331c2428016804b0394051402381ca003a000cf5d004200045fb401f81ca0092000d22b000a00241328b81003a01fc00180b900220fac05f804901ca00ec00080b30552138475a855d0302030c0568f7702ae34aa001c023003e002400e800500423d74001867f17020ea40de828d00a201fc09a86cb174a33cc67780ab004e2ae2001c009003a0084001402380120014011802d01b6032c91b402d801200745c082ed17ee02fc0089191017200147ae807f030200b404881068047007c7ae801d0022002400283db23220604011401f9eba00240028263003d009e02d81090536042a00fc01f1da1009600780890145007e004801d002213aa00ecbf7232a2e040048f5d003a004400284ab095a007c06b81010002420c0b7810e803f00240088005079a03fc7c68265000100760048011004a001490b80ff07b63d7400f8051003a098c07340259eba002400282390012004400f8f5d004a014400282a904ca02cc61e8a26804b00840ad8009001a2e0425380111eba00141318000803f00147ae8ba4802300149a2800900ca32242718009000a3d7404c400997ee00242ac800500223d741b68b81007e00142ac8f5d06da0044004801b07d611f4950801f04ba01ac08f8695014e139405784cb23ce0084154820d18ca069c40f8eb51c6a0184237401f800a3d742cc812680233d742ac801b000a0db45c0835304ba1a52004c0091eba06ec2ac800507d63bca004cf5d0ab2001479984d9091606042c1857b17ee12bc46b84b0800b00145c083110012007c5fb808701921b2c0ba4009800a0fac18b8bda800b007c013801b000a16645c090ab251e158493c8bf700920fac10681b900ae0152002c045004e006c0048985003e003c5c080051bae0acc32485af17ee056c1ce8973009e43644e98024801301145fb80271702001400d80bf003e00440ad804b041a002417d404b97ee009c5c08005003e00440ad8045003602fc025819120d600242d5404b8022019c2b083eb003e065c5fb802717020014024815b008a006c05f820d0012388c2b6805500ea274c0258c04801322042378009029a430c04740678ac20fac00f819717ee009c5c080490022006c2c281290be201544e982df09ca2dec1c1820d0016019c224846e80cf379c2218e2a80232fdc0138b810ac2166493c801100af274c55b84e480972dec27e4011803e009c2cc8191170242ac9478561008a2fdc0028049003602fc1f580110096019c02a857f0b56220402b882d052a3c142108bd5036a02da02bc17b00ae21ca02ac56100a9015e0db8f05052a220415f404b929629fc55e862511850116022848500960e7202ac06f00ae0b64434404b808a147c5fb80bf003e08a43138659090a2e041768bfd093d011600f8191008a2fdc0138b81003615841f5820d000a012c0ad839d009e14dc4e982df092a01f402a8c3d09ca4ab442088431052017404a4055808a007c025839d16f6003c22888d516a2211a027c02717020fac2b0804f16f60bf4603806f0af617c4340838306a602c2027c0271702001408d800f17ee01242b083eb187a01842eb806f043621a45848113009e11b47674005a5964aa48bf83530009012e5fb8045017e48240058b8105da007c81f8449106d01160138b810ac2166493c90ab008a2adc2364045803e009c2cc8bf7249a03245c0856124f241ac024801b07d62dec33d820d060221a40dc8084804f009c02a403b814640fc007402780fe2fdc064802700760374005403b97ee032403f8027006e040a013c28d003e2e047c686bb2365003601380330019009e03f804b22da01142bc815b0076009c063881d01b6032c89040278af20114062815b007601ec0bd8026809714fc02540c5808a15e4086807f0016031422680e101d6450407b8219009645b2062d19500fd027e325861f01890266131809880ff01140ad807f0056027a065c0c7052e036a062c221039d01fe2bc803b00fd027e005844d01d601ec05c844d002e06242258eb101f100ae2c18045005501ee0828045051203bc078820d0142000c27b80cb0916004c06291e70432027c03d825f04f23a22062c045020a02840628291022b0ab432485af00521442062c045020a083405080c500f6097c74440c5851209f408280c480273e4400940cb808a0a2408280a1020e3fa430d8291019601ea082c045020a167401580ef01e1032e10c827d018b07f4065400d8016011405480350af2001c01d812d089a0314174800d0a21043601d815a820b01140ad409f9022409c25a407f80060116010800b089a112c00b80450172011c07c4039889a00e2022c00b030a1134225802101f100e622580f88047008c00a80b9020e) (q (ReplayFast.packedGroup 6 0x360018007009e002c01780748013002c00b8031005e000c0028007009e002415692370c8a037c7b78a09235e2492001c00b000e013c0088017006200bc27b800d0056004c19a800300c201040088e9f1d3603440768e99007e3472006c1850015001e0058017006200bc003800d002a06144004015805e002c00b8031000e114c01a400d805e00140048035002e00ac3d2817b003d001e0058005001201640088017006200bc0038067001a00ac01381eb02f6084c685801b0102000a006c00b002e00c4017818501de00da003c00500120304074800d0056001a006c0e900220034005c0330022008400b80050012006402a84571fde0074027802900ce01640278015079a006491b803b00160a2411d844d008a342c01c803d008d0086002800900e60f34034400180020082023c00119d101160258001019d00fe025928e807b012c04e403b8002016a01cc00115fd00de0008b00806b0004405402980022022013c0011261008e0008b30803b0004509401b800229aa00cc00100660122007c04f00a20b32006c01700ce175c03140079b4a01f403f4005804600740078005004a00b44e440058002001c0068005009e046c02c881d003100160078017000a00c401c4005803a0014013801b079a00a4036401b8002006a013c001000e005400e8005079a009c08d8029809e258414b81450739009e00b800d0bae013403f802b014a0f7a00cc01903f601b46a9401980da3492007c037004e003a006c0010032013c00b800d006200a401789b1007202f4007402f804e004200cc001001a005c0188029023626b40748027136100360008017003a26bc006804f023603a403c802f004e2722006c00d003a005c00289612386141c4e482af0069003600b8001003a001400689af0076013c08d80e9005e272414780850a0e0a5400c89728077007401d8960801b00040188029001a013c08d89ad00ce03a44d880630a0e06e40fd85dc801b00c427c804d000a00ec4b18fe90136003201dc2ff000900d6000804d000a0074018806f135e03a4038803512c100e6002808700d648da013c5510a0e1dcc35780551e022ffa00ec033103a0004002916f052a25b41ce8047003a2672002c005004e00b60178016804f00ec01f802d004e00140128e4900710016000802d007a00e401d8017006200fc01580490ee61acc357860b1e023fc422b804503620014027811b01d2020c8078110808b00f401c803b002e00c401f87730d66182c0228677035a48641ce4045807600f401c8017006206cc0d78059000a013c08d403d800200ec02480d3005a019424f86910d621a643078497032200ac71781b30186145a016c03b039200f400b8031007e1544283839d0912144435886b30d5e16bc35286771e02496c91784bd2146164401683250292115c0b18f5307ca181a01ec001007201241ce803d01a645aa01ec39d007200040248017009a00bc281828f007e144435886b50d221a948518be31f260a44022836b0126017a011c001022e00260008017009a00f40048031006601244558fb90aa2141c92f886c80130004004802300a600cc4544053800200cc892403d8066000407a4023800200f402983df0045014e0c280010066014c454403d802e00bc014805d00ae00f2029c00100a622b202bc00100ae001a01ec0330002225c454801d115900d683780768013002401a9141001200d414b8553007a213c8b0839c807b002401a80170062186c4284035807600040048007222a005431383cd0b5e426401a40098066002200fc01f045e0fec1ff8e2f0d7e3a8a00fc001000e189c2d7806b0a2d002600080070012005c026804910ba20cc42491c510da0a2410c809f0d72391400f40098002005c0268009011200f4045809d011a00cc44b408d8002114c45488ad0a060072045c001006621b2044c001022d00f6000800b08961134024858f112d00260008007002e00c4014818500c6143402e8f850bba30ac166803d0011010e2298042810f258c14b803e810b27247f4803880eb0004003807505de000400380751429020e01d807f80b23492035c3cd00290026035800880fb0354004405180a20022027c04f001101ee000804880f3003c21389ae80d7013c035404b8002012a03bc00100aa001a026c04d001101a600a80108097012c003400380d2000a002c005040501d6778800280e301c4001406f8c06000a033c89100050196002882e80c73cd40014061800a277a02dc0051485015e200800280ab499c0014051a052000a027c259000501362b68002809716640014049800a04b2022c00512f9010e0028a9a80830014154403f800a261a01dc005108500e60028984806b0014441403189b2000a017c4dd000500b6002895680570014106402989be000a013c00511a1005e0008017000d0096018800280470054003402180e6007c35892d1106622b42818053003a225a00fd0991159006e1958015001d005e3a38002802b418c001400d800a25541fb4009800642ac00840058036000e0008003000a018c0048096800b0014001c02f000500160048005002e00540068029004a010200ac03300690036006837b006602a2006c08b02f60e4a002c003002a001a001c0170006001403d800d003e03e407e80e2803f140c001800500f60034229808d052a) (ReplayFast.packedGroup 1 0x1802d005e00440198007004600140358000800f0094001c0030016005c018802f000e010c03d40078006002c003800f0022018c00682970011)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30675 : (runProg 6 (evenMask 217) (s30675,get4 s30675 0) p30675).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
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
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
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
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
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
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h24 h28 h30 h46 h52 h56 h63 h64 h78 h80 h84 h87 h90 h107 h108 h109 h117 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s30675 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4854,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 (R u71 Z1171 71) 87),Z5454,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R Z2160 u58 58),(R (R Z6306 u24 24) u80 80),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3500,(R (R Z7421 u52 52) u80 80),Z3500,Z3500⟩⟩,⟨⟨(R u78 Z291 78),(R Z5121 u84 84),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1498,(R Z5577 u117 117),Z1498,Z1498⟩,⟨Z2507,(R Z6534 u28 28),Z2507,Z2507⟩,⟨Z3729,Z7654,Z3729,Z3729⟩⟩,⟨⟨(R Z570 u28 28),Z5233,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1743,Z5712,Z1743,Z1743⟩,⟨(R u56 Z2826 56),(R (R Z6783 u28 28) u80 80),(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R Z4223 u109 109)⟩,⟨⟨Z878,(R (R Z5344 u90 90) u109 109),Z878,Z878⟩,⟨(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),Z6012,(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117)⟩,⟨(R u126 Z3200 126),(R Z7000 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4756 u84 84)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4890 u117 117),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u121 Z1280 121),(R (R Z5484 u109 109) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z6360 u24 24),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3563,(R Z7508 u108 108),Z3563,Z3563⟩⟩,⟨⟨Z387,(R (R Z5144 u84 84) u117 117),Z387,Z387⟩,⟨Z1580,(R Z5609 u109 109),Z1580,Z1580⟩,⟨Z2589,Z6600,Z2589,Z2589⟩,⟨Z3789,(R (R Z7703 u24 24) u52 52),Z3789,Z3789⟩⟩,⟨⟨Z625,(R Z5260 u109 109),Z625,Z625⟩,⟨Z1763,(R Z5761 u109 109),Z1763,Z1763⟩,⟨(R u57 Z2947 57),(R Z6832 u24 24),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4313⟩,⟨⟨(R Z940 u23 23),(R Z5366 u90 90),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1954,(R Z6094 u52 52),Z1954,Z1954⟩,⟨Z3318,(R Z7121 u24 24),Z3318,Z3318⟩,Z4777⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5074 u84 84) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1369,Z5514,Z1369,Z1369⟩,⟨(R u46 Z2300 46),(R Z6436 u108 108),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3613,(R Z7559 u52 52),Z3613,Z3613⟩⟩,⟨⟨Z456,(R Z5178 u84 84),Z456,Z456⟩,⟨Z1650,(R Z5643 u117 117),Z1650,Z1650⟩,⟨(R Z2638 u52 52),(R Z6668 u52 52),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3839,(R Z7749 u28 28),Z3839,Z3839⟩⟩,⟨⟨(R u7 Z719 7),Z5292,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1825,(R (R Z5819 u109 109) u117 117),Z1825,Z1825⟩,⟨(R u121 Z2963 121),(R Z6861 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4471⟩,⟨⟨(R u87 Z1051 87),(R Z5397 u90 90),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u7 Z1990 7),Z6172,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3373,(R Z7211 u108 108),Z3373,Z3373⟩,(R Z4797 u90 90)⟩⟩,⟨⟨⟨Z166,(R Z5095 u84 84),Z166,Z166⟩,⟨(R Z1443 u90 90),(R Z5538 u117 117),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u46 Z2455 46),(R Z6500 u24 24),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3649,(R Z7591 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z522,(R (R Z5204 u90 90) u117 117),Z522,Z522⟩,⟨(R u65 Z1698 65),(R Z5681 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2713 u120 120),Z6731,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3884,(R Z7799 u108 108),Z3884,Z3884⟩⟩,⟨⟨(R u1 Z823 1),(R Z5321 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1860,(R Z5864 u117 117),Z1860,Z1860⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6930 u52 52),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R (R Z4635 u109 109) u117 117)⟩,⟨⟨Z1112,(R Z5427 u117 117),Z1112,Z1112⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z6236 u80 80),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z3424,(R Z7270 u52 52),Z3424,Z3424⟩,Z4824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4862,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u87 Z1177 87),Z5459,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z2187 u110 110),(R Z6318 u80 80),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3509,(R (R Z7444 u28 28) u80 80),Z3509,Z3509⟩⟩,⟨⟨(R u7 Z302 7),(R Z5128 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5588,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u57 Z2518 57),(R Z6550 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3754,(R (R Z7688 u24 24) u28 28),Z3754,Z3754⟩⟩,⟨⟨Z586,Z5240,Z586,Z586⟩,⟨Z1750,(R Z5726 u109 109),Z1750,Z1750⟩,⟨(R u63 (R u56 Z2833 56) 63),(R (R Z6791 u52 52) u80 80),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,Z4235⟩,⟨⟨Z882,(R (R Z5348 u90 90) u117 117),Z882,Z882⟩,⟨Z1925,(R Z6024 u52 52),Z1925,Z1925⟩,⟨(R u126 Z3206 126),(R Z7023 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4761 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5057 u84 84) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5490 u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2256,(R Z6394 u52 52),Z2256,Z2256⟩,⟨Z3570,(R Z7515 u24 24),Z3570,Z3570⟩⟩,⟨⟨(R u1 Z398 1),(R Z5151 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z5613 u117 117),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2599,(R Z6622 u52 52),Z2599,Z2599⟩,⟨Z3806,(R (R Z7721 u24 24) u52 52),Z3806,Z3806⟩⟩,⟨⟨(R u78 Z684 78),Z5266,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1788,(R Z5766 u109 109),Z1788,Z1788⟩,⟨(R u121 Z2951 121),(R Z6838 u24 24),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4355 u117 117)⟩,⟨⟨(R u87 Z961 87),(R Z5371 u90 90),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1963,(R Z6112 u80 80),Z1963,Z1963⟩,⟨Z3326,(R (R Z7135 u28 28) u52 52),Z3326,Z3326⟩,Z4782⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5078 u84 84) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1375,Z5519,Z1375,Z1375⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6450 u24 24),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3617,(R Z7566 u52 52),Z3617,Z3617⟩⟩,⟨⟨(R u78 Z473 78),(R Z5185 u84 84),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1656 u80 80),(R Z5655 u109 109),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2647,(R Z6682 u52 52),Z2647,Z2647⟩,⟨Z3859,(R Z7754 u28 28),Z3859,Z3859⟩⟩,⟨⟨(R u7 Z725 7),Z5298,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1833,(R Z5826 u109 109),Z1833,Z1833⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6870 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4515⟩,⟨⟨Z1076,(R Z5403 u90 90),Z1076,Z1076⟩,⟨(R u7 Z1996 7),Z6184,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3380,(R Z7239 u24 24),Z3380,Z3380⟩,Z4803⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z5102 u84 84),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1447,Z5545,Z1447,Z1447⟩,⟨Z2461,(R Z6508 u24 24),Z2461,Z2461⟩,⟨Z3661,(R (R Z7595 u28 28) u52 52),Z3661,Z3661⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z5211,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R u65 Z1704 65),Z5687,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6744 u108 108),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨(R Z4135 u84 84),(R Z7825 u52 52),(R Z4135 u84 84),(R Z4135 u84 84)⟩⟩,⟨⟨(R u65 Z845 65),(R Z5327 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1868 u108 108),(R Z5970 u80 80),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6940 u80 80),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4667⟩,⟨⟨Z1119,(R Z5435 u109 109),Z1119,Z1119⟩,⟨(R u57 Z2093 57),(R Z6252 u24 24),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3430,(R Z7322 u28 28),Z3430,Z3430⟩,(R Z4830 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4876 u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u57 Z1239 57),Z5466,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2230 107),(R Z6330 u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3519,(R (R Z7464 u80 80) u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z315 7),(R Z5133 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1553,Z5593,Z1553,Z1553⟩,⟨(R u121 Z2547 121),Z6572,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3776,(R (R Z7692 u24 24) u28 28),Z3776,Z3776⟩⟩,⟨⟨(R Z596 u108 108),Z5247,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1755,Z5732,Z1755,Z1755⟩,⟨(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),(R Z6807 u24 24),(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64)⟩,(R Z4259 u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5355 u90 90) u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1931,Z6046,Z1931,Z1931⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7049 u108 108),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,(R Z4766 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5061 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1341,Z5497,Z1341,Z1341⟩,⟨Z2260,(R Z6408 u24 24),Z2260,Z2260⟩,⟨Z3579,(R (R Z7520 u24 24) u52 52),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5165 u84 84) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1631 u24 24) u28 28) u64 64),(R Z5627 u109 109),(R (R (R Z1631 u24 24) u28 28) u64 64),(R (R (R Z1631 u24 24) u28 28) u64 64)⟩,⟨Z2608,Z6636,Z2608,Z2608⟩,⟨Z3827,(R (R Z7729 u24 24) u108 108),Z3827,Z3827⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),Z5272,(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨(R u107 Z1799 107),Z5774,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u121 Z2955 121),(R (R Z6844 u28 28) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4391 u109 109)⟩,⟨⟨(R (R (R Z995 u24 24) u28 28) u52 52),(R Z5377 u90 90),(R (R (R Z995 u24 24) u28 28) u52 52),(R (R (R Z995 u24 24) u28 28) u52 52)⟩,⟨(R Z1972 u110 110),(R Z6126 u24 24),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3339,(R Z7172 u52 52),Z3339,Z3339⟩,(R Z4787 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5083 u84 84) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1391,Z5525,Z1391,Z1391⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6472,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3633,(R Z7580 u24 24),Z3633,Z3633⟩⟩,⟨⟨(R u78 Z484 78),(R Z5195 u90 90),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u1 Z1663 1),(R Z5659 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2660,(R Z6700 u108 108),Z2660,Z2660⟩,⟨Z3864,(R (R Z7761 u28 28) u52 52),Z3864,Z3864⟩⟩,⟨⟨(R Z779 u14 14),Z5305,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1845,Z5838,Z1845,Z1845⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z6879 u52 52) u108 108),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,Z4547⟩,⟨⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R Z5410 u90 90),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨(R u56 Z2042 56),(R Z6196 u28 28),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3386,(R (R Z7244 u24 24) u108 108),Z3386,Z3386⟩,Z4811⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5108 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5559 u109 109),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u46 Z2469 46),(R Z6516 u24 24),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3671,(R Z7625 u52 52),Z3671,Z3671⟩⟩,⟨⟨Z550,Z5216,Z550,Z550⟩,⟨Z1724,(R Z5694 u117 117),Z1724,Z1724⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6753 u24 24),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z4181 u84 84),(R Z7842 u52 52),(R Z4181 u84 84),(R Z4181 u84 84)⟩⟩,⟨⟨(R u65 Z854 65),(R Z5333 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1888,Z5984,Z1888,Z1888⟩,⟨Z3119,(R Z6961 u28 28),Z3119,Z3119⟩,(R Z4695 u117 117)⟩,⟨⟨Z1127,Z5441,Z1127,Z1127⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6268,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3446,(R (R Z7360 u28 28) u52 52),Z3446,Z3446⟩,Z4838⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4881 u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 Z1274 121),Z5471,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R u107 Z2236 107) u108 108),(R (R Z6342 u52 52) u80 80),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3528,(R (R Z7486 u52 52) u80 80),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5140 u84 84) u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u63 Z1563 63),Z5601,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6588 u108 108),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3783,(R Z7697 u24 24),Z3783,Z3783⟩⟩,⟨⟨Z615,Z5253,Z615,Z615⟩,⟨Z1759,Z5741,Z1759,Z1759⟩,⟨(R u57 Z2939 57),(R Z6825 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4295 u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5359 u90 90) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u46 Z1939 46),Z6068,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u126 Z3302 126),(R Z7096 u24 24),(R u126 Z3302 126),(R u126 Z3302 126)⟩,Z4772⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5067 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1363 u28 28),Z5509,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2264 u43 43),Z6420,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3594,Z7539,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5170 u84 84) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1637,(R Z5634 u117 117),Z1637,Z1637⟩,⟨Z2613,Z6652,Z2613,Z2613⟩,⟨Z3832,(R Z7742 u28 28),Z3832,Z3832⟩⟩,⟨⟨(R u7 Z710 7),(R Z5286 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1819,Z5781,Z1819,Z1819⟩,⟨(R u121 Z2959 121),Z6856,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4439 u109 109)⟩,⟨⟨(R Z1044 u23 23),(R (R Z5391 u90 90) u109 109),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u7 Z1981 7),(R Z6156 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3353,(R Z7193 u80 80),Z3353,Z3353⟩,(R Z4792 u90 90)⟩⟩,⟨⟨⟨Z161,(R Z5089 u84 84),Z161,Z161⟩,⟨Z1430,Z5530,Z1430,Z1430⟩,⟨(R u63 Z2404 63),(R Z6488 u52 52),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3642,(R (R Z7586 u24 24) u52 52),Z3642,Z3642⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z5200 u90 90) u109 109),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u65 Z1689 65),Z5666,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2694,(R Z6712 u52 52),Z2694,Z2694⟩,⟨Z3880,(R (R Z7768 u28 28) u52 52),Z3880,Z3880⟩⟩,⟨⟨(R Z784 u14 14),(R Z5315 u90 90),(R Z784 u14 14),(R Z784 u14 14)⟩,⟨Z1851,Z5845,Z1851,Z1851⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6919,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R Z4575 u117 117)⟩,⟨⟨Z1105,(R Z5423 u109 109),Z1105,Z1105⟩,⟨Z2067,(R Z6220 u108 108),Z2067,Z2067⟩,⟨Z3413,(R Z7252 u28 28),Z3413,Z3413⟩,(R Z4818 u109 109)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z5115 u84 84),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1485,(R Z5564 u109 109),Z1485,Z1485⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R Z6526 u24 24) u52 52),(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3712,(R (R Z7633 u24 24) u28 28),Z3712,Z3712⟩⟩,⟨⟨Z557,Z5225,Z557,Z557⟩,⟨Z1735,(R Z5703 u117 117),Z1735,Z1735⟩,⟨(R u126 Z2816 126),(R Z6760 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4199,(R (R Z7849 u52 52) u108 108),Z4199,Z4199⟩⟩,⟨⟨Z873,(R Z5338 u90 90),Z873,Z873⟩,⟨Z1897,Z5996,Z1897,Z1897⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6993 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4751 u84 84)⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),Z5447,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u46 Z2147 46),Z6292,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3471,(R (R Z7409 u52 52) u80 80),Z3471,Z3471⟩,Z4844⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4857,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R Z5456 u109 109),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2171,(R (R Z6308 u24 24) u80 80),Z2171,Z2171⟩,⟨Z3501,(R Z7428 u80 80),Z3501,Z3501⟩⟩,⟨⟨Z292,(R (R Z5123 u84 84) u117 117),Z292,Z292⟩,⟨Z1499,Z5579,Z1499,Z1499⟩,⟨(R u57 Z2509 57),(R Z6536 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3732,Z7661,Z3732,Z3732⟩⟩,⟨⟨Z574,Z5235,Z574,Z574⟩,⟨Z1744,(R Z5713 u117 117),Z1744,Z1744⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z6784 u80 80),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,Z4227⟩,⟨⟨Z879,(R Z5345 u90 90),Z879,Z879⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R Z6016 u108 108),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R u126 Z3201 126),Z7009,(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4757 u84 84)⟩⟩,⟨⟨⟨Z35,Z4892,Z35,Z35⟩,⟨(R Z1282 u90 90),(R Z5486 u109 109),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2253,(R Z6362 u28 28),Z2253,Z2253⟩,⟨Z3564,(R (R Z7512 u24 24) u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u1 Z389 1),(R Z5146 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u87 Z1581 87),Z5610,(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨Z2590,Z6608,Z2590,Z2590⟩,⟨Z3801,(R (R Z7708 u24 24) u108 108),Z3801,Z3801⟩⟩,⟨⟨(R u78 Z631 78),Z5261,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1764,(R Z5762 u109 109),Z1764,Z1764⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6834 u24 24),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4315⟩,⟨⟨Z941,(R Z5367 u90 90),Z941,Z941⟩,⟨Z1956,Z6100,Z1956,Z1956⟩,⟨Z3319,(R Z7123 u24 24),Z3319,Z3319⟩,Z4778⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5075 u84 84) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1370,Z5515,Z1370,Z1370⟩,⟨(R u46 Z2304 46),Z6440,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3614,(R (R Z7562 u52 52) u108 108),Z3614,Z3614⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z5179 u84 84) u117 117),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1653 u80 80),Z5645,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2642,Z6672,Z2642,Z2642⟩,⟨Z3841,(R (R Z7750 u28 28) u108 108),Z3841,Z3841⟩⟩,⟨⟨(R u7 Z720 7),Z5293,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1827,(R Z5821 u109 109),Z1827,Z1827⟩,⟨(R u121 Z2964 121),Z6864,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4473⟩,⟨⟨Z1054,(R Z5398 u90 90),Z1054,Z1054⟩,⟨(R u7 Z1992 7),(R Z6176 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3375,(R Z7216 u24 24),Z3375,Z3375⟩,Z4799⟩⟩,⟨⟨⟨Z182,(R Z5096 u84 84),Z182,Z182⟩,⟨(R (R Z1444 u84 84) u90 90),Z5540,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u46 Z2456 46),(R Z6502 u24 24),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3651,(R Z7592 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u107 Z523 107),(R Z5206 u90 90),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u65 Z1700 65),(R Z5682 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6733 u80 80),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3886,(R Z7808 u108 108),Z3886,Z3886⟩⟩,⟨⟨(R u1 Z828 1),(R Z5322 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1863,Z5960,Z1863,Z1863⟩,⟨Z3071,Z6931,Z3071,Z3071⟩,(R Z4643 u109 109)⟩,⟨⟨Z1114,Z5429,Z1114,Z1114⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6240,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z3425,(R Z7285 u52 52),Z3425,Z3425⟩,Z4826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4863,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 Z1210 87),(R Z5460 u117 117),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z6320 u80 80),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3510,(R (R (R Z7449 u28 28) u80 80) u108 108),Z3510,Z3510⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z5130 u84 84) u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u126 Z1541 126),(R Z5590 u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2535 121),(R (R Z6554 u28 28) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3756,(R (R Z7689 u24 24) u28 28),Z3756,Z3756⟩⟩,⟨⟨(R Z593 u80 80),Z5241,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1752,(R Z5727 u109 109),Z1752,Z1752⟩,⟨(R u63 Z2836 63),(R Z6795 u24 24),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4239 u117 117)⟩,⟨⟨Z897,(R Z5350 u90 90),Z897,Z897⟩,⟨(R u46 Z1926 46),Z6028,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u126 Z3208 126),(R Z7036 u52 52),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4762 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5058 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5492,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2257,Z6400,Z2257,Z2257⟩,⟨Z3572,(R Z7516 u24 24),Z3572,Z3572⟩⟩,⟨⟨(R u1 Z404 1),(R Z5152 u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1606,Z5615,Z1606,Z1606⟩,⟨Z2602,(R Z6624 u52 52),Z2602,Z2602⟩,⟨Z3809,(R (R Z7725 u24 24) u52 52),Z3809,Z3809⟩⟩,⟨⟨(R u78 Z695 78),(R Z5269 u109 109),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1790 u43 43),Z5768,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2952 121),(R Z6839 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4363⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5374 u90 90) u109 109),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1966,Z6114,Z1966,Z1966⟩,⟨Z3328,(R Z7141 u108 108),Z3328,Z3328⟩,(R Z4784 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5080 u84 84) u90 90) u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1384,Z5521,Z1384,Z1384⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z6452 u24 24),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3619,(R Z7568 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u78 Z477 78),(R (R Z5188 u84 84) u117 117),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R Z1657 u80 80),Z5656,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2649,Z6688,Z2649,Z2649⟩,⟨Z3860,(R (R Z7757 u28 28) u52 52),Z3860,Z3860⟩⟩,⟨⟨Z775,(R Z5299 u117 117),Z775,Z775⟩,⟨Z1836,(R (R Z5828 u109 109) u117 117),Z1836,Z1836⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6872 u52 52),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,Z4531⟩,⟨⟨Z1082,(R (R Z5404 u90 90) u117 117),Z1082,Z1082⟩,⟨(R u7 Z1997 7),Z6188,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3382,(R Z7240 u24 24),Z3382,Z3382⟩,(R Z4805 u109 109)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R Z5103 u84 84),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨Z1458,Z5546,Z1458,Z1458⟩,⟨Z2463,(R Z6510 u24 24),Z2463,Z2463⟩,⟨Z3663,(R Z7596 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z546,Z5212,Z546,Z546⟩,⟨Z1706,Z5688,Z1706,Z1706⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6746 u52 52),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨(R Z4139 u84 84),(R (R Z7828 u52 52) u108 108),(R Z4139 u84 84),(R Z4139 u84 84)⟩⟩,⟨⟨(R u65 Z847 65),(R Z5328 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,(R Z5972 u80 80),Z1871,Z1871⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z6944 u52 52) u80 80),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,Z4675⟩,⟨⟨Z1121,Z5437,Z1121,Z1121⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6256 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3434,Z7337,Z3434,Z3434⟩,Z4832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4877 u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u57 Z1242 57),Z5467,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2232 107),(R (R Z6334 u80 80) u108 108),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3522,(R (R Z7466 u52 52) u80 80),Z3522,Z3522⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z5134 u84 84) u117 117),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1554,(R Z5594 u117 117),Z1554,Z1554⟩,⟨(R u121 Z2548 121),Z6576,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3778,(R (R (R Z7693 u24 24) u28 28) u108 108),Z3778,Z3778⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z5248,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1756,(R Z5734 u117 117),Z1756,Z1756⟩,⟨(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R Z6808 u28 28),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64)⟩,(R Z4263 u90 90)⟩,⟨⟨(R Z913 u84 84),(R Z5356 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u46 Z1933 46),Z6056,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7062,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,(R Z4768 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5063 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1352,(R Z5499 u117 117),Z1352,Z1352⟩,⟨Z2261,(R Z6410 u28 28),Z2261,Z2261⟩,⟨Z3589,(R Z7521 u24 24),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5166 u84 84) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R Z5628 u109 109) u117 117),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2610,(R Z6640 u108 108),Z2610,Z2610⟩,⟨Z3828,(R (R Z7732 u24 24) u52 52),Z3828,Z3828⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z5273 u117 117),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u107 Z1805 107),(R Z5775 u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u121 Z2956 121),(R (R Z6846 u28 28) u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4403⟩,⟨⟨(R (R (R Z996 u24 24) u28 28) u52 52),(R (R Z5378 u90 90) u117 117),(R (R (R Z996 u24 24) u28 28) u52 52),(R (R (R Z996 u24 24) u28 28) u52 52)⟩,⟨(R Z1974 u110 110),(R Z6128 u24 24),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3341,(R Z7188 u80 80),Z3341,Z3341⟩,(R Z4788 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1393,Z5526,Z1393,Z1393⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6476,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3635,(R Z7581 u24 24),Z3635,Z3635⟩⟩,⟨⟨(R Z490 u90 90),(R Z5196 u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u1 Z1666 1),Z5661,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2661,(R Z6702 u52 52),Z2661,Z2661⟩,⟨Z3866,(R (R (R Z7764 u28 28) u52 52) u108 108),Z3866,Z3866⟩⟩,⟨⟨(R Z780 u14 14),(R Z5308 u117 117),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1847,(R Z5839 u117 117),Z1847,Z1847⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6880 u108 108),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4559 u109 109)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R (R Z5413 u90 90) u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u56 Z2044 56),Z6200,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3388,(R (R Z7246 u24 24) u52 52),Z3388,Z3388⟩,Z4814⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5109 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5560 u109 109),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2472,(R (R Z6518 u24 24) u108 108),Z2472,Z2472⟩,⟨Z3689,(R Z7629 u108 108),Z3689,Z3689⟩⟩,⟨⟨Z551,(R Z5218 u117 117),Z551,Z551⟩,⟨Z1726,Z5696,Z1726,Z1726⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6754 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R Z4183 u84 84),(R (R Z7844 u52 52) u108 108),(R Z4183 u84 84),(R Z4183 u84 84)⟩⟩,⟨⟨(R u65 Z856 65),(R Z5334 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1893,(R Z5986 u24 24),Z1893,Z1893⟩,⟨(R Z3120 u108 108),Z6976,(R Z3120 u108 108),(R Z3120 u108 108)⟩,Z4703⟩,⟨⟨Z1128,Z5443,Z1128,Z1128⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6272,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3449,(R Z7384 u108 108),Z3449,Z3449⟩,Z4839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4883,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1276 121),(R Z5481 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z6348 u80 80),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3530,(R Z7490 u24 24),Z3530,Z3530⟩⟩,⟨⟨(R u7 Z339 7),(R Z5141 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u63 Z1566 63),Z5603,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6592,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3784,(R Z7698 u24 24),Z3784,Z3784⟩⟩,⟨⟨(R Z620 u14 14),(R Z5254 u117 117),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1760,(R Z5743 u117 117),Z1760,Z1760⟩,⟨(R u57 Z2941 57),(R (R Z6829 u24 24) u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4297 u90 90) u117 117)⟩,⟨⟨Z917,(R Z5361 u90 90),Z917,Z917⟩,⟨(R u46 Z1942 46),Z6076,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u126 Z3303 126),(R Z7097 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩,Z4773⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5069 u84 84) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1364 u28 28),Z5510,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u46 Z2296 46),Z6424,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3596,Z7540,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z431 65),(R Z5172 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1639,Z5638,Z1639,Z1639⟩,⟨Z2632,Z6656,Z2632,Z2632⟩,⟨Z3833,(R Z7743 u28 28),Z3833,Z3833⟩⟩,⟨⟨(R u7 Z713 7),(R Z5287 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1820,(R Z5784 u117 117),Z1820,Z1820⟩,⟨(R u121 Z2960 121),Z6857,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4443⟩,⟨⟨(R Z1046 u23 23),(R (R Z5392 u90 90) u109 109),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u7 Z1984 7),(R Z6162 u52 52),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3355,(R Z7194 u80 80),Z3355,Z3355⟩,(R Z4793 u90 90)⟩⟩,⟨⟨⟨Z162,(R Z5090 u84 84),Z162,Z162⟩,⟨Z1439,(R Z5534 u109 109),Z1439,Z1439⟩,⟨(R Z2423 u43 43),Z6492,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3644,(R Z7588 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R Z517 u43 43),(R Z5201 u90 90),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u65 Z1692 65),(R Z5668 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2695,(R Z6720 u24 24),Z2695,Z2695⟩,⟨Z3881,(R Z7789 u52 52),Z3881,Z3881⟩⟩,⟨⟨Z811,(R Z5317 u90 90),Z811,Z811⟩,⟨Z1854,(R Z5848 u117 117),Z1854,Z1854⟩,⟨(R u121 Z3048 121),Z6920,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4583⟩,⟨⟨Z1106,Z5424,Z1106,Z1106⟩,⟨(R (R Z2077 u103 103) u120 120),Z6224,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3415,(R (R Z7253 u28 28) u108 108),Z3415,Z3415⟩,Z4820⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z5117 u84 84),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1490,Z5566,Z1490,Z1490⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R Z6528 u24 24) u52 52),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3715,(R (R Z7641 u24 24) u52 52),Z3715,Z3715⟩⟩,⟨⟨Z559,(R Z5227 u109 109),Z559,Z559⟩,⟨Z1736,(R Z5709 u109 109),Z1736,Z1736⟩,⟨(R u126 Z2818 126),Z6773,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4203⟩,⟨⟨Z875,(R Z5340 u90 90),Z875,Z875⟩,⟨(R (R (R Z1918 u103 103) u109 109) u117 117),Z6000,(R (R (R Z1918 u103 103) u109 109) u117 117),(R (R (R Z1918 u103 103) u109 109) u117 117)⟩,⟨(R u126 Z3195 126),(R Z6995 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R Z4752 u84 84) u90 90)⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),Z5448,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u46 Z2149 46),(R Z6294 u80 80),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3472,(R (R Z7412 u24 24) u80 80),Z3472,Z3472⟩,(R Z4845 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4860 u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u87 (R u71 Z1174 71) 87),Z5457,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R (R Z2183 u108 108) u110 110),(R (R Z6310 u28 28) u80 80),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3503,(R (R Z7436 u24 24) u80 80),Z3503,Z3503⟩⟩,⟨⟨(R u78 Z293 78),(R Z5125 u84 84),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u126 Z1530 126),(R Z5582 u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u57 Z2512 57),(R Z6538 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3749,(R Z7674 u108 108),Z3749,Z3749⟩⟩,⟨⟨Z575,Z5237,Z575,Z575⟩,⟨Z1746,Z5715,Z1746,Z1746⟩,⟨(R u56 Z2828 56),(R Z6785 u80 80),(R u56 Z2828 56),(R u56 Z2828 56)⟩,Z4229⟩,⟨⟨Z880,(R Z5346 u90 90),Z880,Z880⟩,⟨(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),Z6020,(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117)⟩,⟨(R u126 Z3203 126),Z7010,(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4758 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4896,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1296,Z5488,Z1296,Z1296⟩,⟨Z2254,Z6382,Z2254,Z2254⟩,⟨Z3566,(R Z7513 u24 24),Z3566,Z3566⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5149 u84 84) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u87 Z1584 87),Z5611,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2596,(R Z6616 u108 108),Z2596,Z2596⟩,⟨Z3803,(R (R Z7710 u24 24) u52 52),Z3803,Z3803⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),Z5263,(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨Z1765,(R Z5763 u109 109),Z1765,Z1765⟩,⟨(R u121 Z2949 121),(R (R Z6835 u24 24) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4345⟩,⟨⟨(R Z943 u23 23),(R Z5368 u90 90),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1957,Z6104,Z1957,Z1957⟩,⟨Z3322,(R (R Z7124 u24 24) u108 108),Z3322,Z3322⟩,Z4779⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5076 u84 84) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1372,Z5516,Z1372,Z1372⟩,⟨Z2306,Z6446,Z2306,Z2306⟩,⟨Z3615,(R Z7563 u108 108),Z3615,Z3615⟩⟩,⟨⟨(R u78 Z467 78),(R Z5181 u84 84),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1654,(R Z5648 u117 117),Z1654,Z1654⟩,⟨Z2645,Z6678,Z2645,Z2645⟩,⟨Z3854,(R (R Z7752 u28 28) u52 52),Z3854,Z3854⟩⟩,⟨⟨(R u7 Z722 7),(R Z5294 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1829,(R Z5823 u109 109),Z1829,Z1829⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6865 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4475⟩,⟨⟨(R u87 Z1060 87),(R (R Z5399 u90 90) u117 117),(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨(R u7 Z1993 7),Z6178,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3376,(R Z7217 u28 28),Z3376,Z3376⟩,Z4801⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u84 84),(R (R Z5098 u84 84) u117 117),(R (R (R Z188 u67 67) u72 72) u84 84),(R (R (R Z188 u67 67) u72 72) u84 84)⟩,⟨(R Z1445 u84 84),(R Z5543 u109 109),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u46 Z2458 46),(R Z6504 u24 24),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3656,(R (R Z7593 u28 28) u108 108),Z3656,Z3656⟩⟩,⟨⟨(R u107 Z529 107),Z5208,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u65 Z1701 65),(R (R Z5683 u109 109) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6737 u24 24),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3983,(R Z7821 u52 52),Z3983,Z3983⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5323 u90 90) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1865 u108 108),Z5964,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z6936 u28 28) u80 80),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,Z4655⟩,⟨⟨Z1115,Z5431,Z1115,Z1115⟩,⟨Z2083,Z6244,Z2083,Z2083⟩,⟨Z3427,(R Z7301 u80 80),Z3427,Z3427⟩,Z4827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4864 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z5462,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R u107 Z2226 107),(R Z6324 u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3512,(R (R (R Z7451 u28 28) u52 52) u80 80),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z306 7),(R Z5131 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5591,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u121 Z2541 121),(R (R Z6562 u28 28) u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3763,(R (R Z7690 u24 24) u28 28),Z3763,Z3763⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z5243 u117 117),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1753,(R (R Z5728 u109 109) u117 117),Z1753,Z1753⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R Z6802 u108 108),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩,Z4245⟩,⟨⟨Z909,(R Z5352 u90 90),Z909,Z909⟩,⟨Z1928,Z6040,Z1928,Z1928⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z7038 u80 80),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩,(R Z4763 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5059 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5494,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2258,Z6404,Z2258,Z2258⟩,⟨Z3574,(R Z7517 u24 24),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5153 u84 84) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z5625 u109 109),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2605,Z6628,Z2605,Z2605⟩,⟨Z3823,(R (R Z7727 u24 24) u108 108),Z3823,Z3823⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),Z5270,(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨(R Z1791 u43 43),(R Z5770 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2953 121),(R Z6841 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4371⟩,⟨⟨Z973,(R Z5375 u90 90),Z973,Z973⟩,⟨Z1969,Z6116,Z1969,Z1969⟩,⟨Z3333,(R Z7150 u52 52),Z3333,Z3333⟩,(R Z4785 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5081 u84 84) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1389,Z5522,Z1389,Z1389⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6460,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3620,(R (R Z7578 u24 24) u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u78 Z479 78),(R Z5193 u90 90),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R Z1658 u80 80),Z5657,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2655,(R Z6690 u108 108),Z2655,Z2655⟩,⟨Z3861,(R Z7758 u28 28),Z3861,Z3861⟩⟩,⟨⟨Z777,Z5301,Z777,Z777⟩,⟨(R Z1839 u52 52),(R Z5830 u109 109),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u57 Z3020 57),(R Z6874 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4535⟩,⟨⟨(R (R Z1097 u24 24) u30 30),(R Z5406 u90 90),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2030,(R Z6190 u24 24),Z2030,Z2030⟩,⟨Z3384,(R Z7241 u24 24),Z3384,Z3384⟩,Z4807⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u84 84),(R Z5105 u84 84),(R (R (R Z192 u67 67) u72 72) u84 84),(R (R (R Z192 u67 67) u72 72) u84 84)⟩,⟨Z1461,(R Z5547 u117 117),Z1461,Z1461⟩,⟨(R u46 Z2465 46),(R Z6512 u24 24),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3665,(R Z7621 u52 52),Z3665,Z3665⟩⟩,⟨⟨Z547,(R Z5214 u109 109),Z547,Z547⟩,⟨Z1712,(R Z5689 u117 117),Z1712,Z1712⟩,⟨Z2735,(R Z6749 u80 80),Z2735,Z2735⟩,⟨(R Z4165 u84 84),(R Z7832 u52 52),(R Z4165 u84 84),(R Z4165 u84 84)⟩⟩,⟨⟨(R u65 Z851 65),(R Z5330 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1879,Z5976,Z1879,Z1879⟩,⟨Z3115,(R Z6948 u24 24),Z3115,Z3115⟩,(R Z4679 u117 117)⟩,⟨⟨Z1124,Z5438,Z1124,Z1124⟩,⟨(R u121 Z2117 121),Z6260,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3443,Z7338,Z3443,Z3443⟩,Z4833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4878 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 Z1245 57),Z5468,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2233 107),(R (R Z6336 u80 80) u108 108),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3524,(R (R Z7481 u52 52) u80 80),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z335 7),(R Z5136 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u63 Z1557 63),Z5598,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2556 u117 117),Z6580,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3780,(R (R (R Z7695 u24 24) u28 28) u52 52),Z3780,Z3780⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z5250 u109 109),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1757,Z5736,Z1757,Z1757⟩,⟨(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64),(R Z6816 u52 52),(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64)⟩,(R Z4289 u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5357 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u46 Z1935 46),(R Z6058 u24 24),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7078 u80 80) u108 108),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,Z4769⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5065 u84 84) u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1358,Z5501,Z1358,Z1358⟩,⟨Z2262,(R Z6412 u28 28),Z2262,Z2262⟩,⟨Z3591,(R Z7522 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5167 u84 84) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1633,(R Z5630 u109 109),Z1633,Z1633⟩,⟨Z2611,Z6644,Z2611,Z2611⟩,⟨Z3829,(R (R Z7737 u28 28) u108 108),Z3829,Z3829⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),Z5275,(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨(R (R Z1814 u67 67) u103 103),Z5777,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u121 Z2957 121),(R Z6847 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4407 u117 117)⟩,⟨⟨Z1023,(R Z5380 u90 90),Z1023,Z1023⟩,⟨(R Z1975 u110 110),Z6136,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3351,(R (R Z7191 u24 24) u80 80),Z3351,Z3351⟩,(R Z4789 u90 90)⟩⟩,⟨⟨⟨Z141,(R (R Z5086 u84 84) u90 90),Z141,Z141⟩,⟨Z1426,Z5527,Z1426,Z1426⟩,⟨(R u46 (R Z2370 u14 14) 46),(R Z6480 u108 108),(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,⟨Z3637,(R Z7583 u24 24),Z3637,Z3637⟩⟩,⟨⟨Z493,(R Z5197 u90 90),Z493,Z493⟩,⟨(R u1 Z1668 1),(R Z5664 u109 109),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2663,Z6708,Z2663,Z2663⟩,⟨Z3868,(R (R Z7765 u28 28) u108 108),Z3868,Z3868⟩⟩,⟨⟨(R Z781 u14 14),(R Z5313 u90 90),(R Z781 u14 14),(R Z781 u14 14)⟩,⟨Z1848,Z5841,Z1848,Z1848⟩,⟨(R u57 Z3033 57),(R Z6881 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4567⟩,⟨⟨(R (R (R Z1102 u24 24) u30 30) u54 54),Z5419,(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R u56 Z2047 56),Z6204,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3390,(R Z7247 u24 24),Z3390,Z3390⟩,Z4815⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5111 u84 84) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5561 u109 109),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2488,(R (R Z6520 u24 24) u108 108),Z2488,Z2488⟩,⟨Z3691,(R Z7630 u52 52),Z3691,Z3691⟩⟩,⟨⟨Z553,Z5220,Z553,Z553⟩,⟨Z1729,(R Z5698 u117 117),Z1729,Z1729⟩,⟨(R (R Z2744 u54 54) u61 61),Z6755,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4191 u90 90),(R Z7846 u52 52),(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩,⟨⟨Z859,(R Z5335 u90 90),Z859,Z859⟩,⟨Z1894,(R Z5988 u24 24),Z1894,Z1894⟩,⟨(R Z3121 u108 108),(R (R Z6982 u24 24) u28 28),(R Z3121 u108 108),(R Z3121 u108 108)⟩,(R Z4713 u117 117)⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),Z5444,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2136,(R Z6280 u108 108),Z2136,Z2136⟩,⟨Z3469,(R (R Z7400 u24 24) u80 80),Z3469,Z3469⟩,Z4842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4885 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1277 121),(R Z5482 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R u107 Z2238 107) u108 108),Z6356,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3531,(R Z7491 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z341 7),(R Z5142 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u63 Z1569 63),(R Z5604 u117 117),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6594 u52 52),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3786,(R Z7699 u24 24),Z3786,Z3786⟩⟩,⟨⟨(R Z621 u14 14),Z5256,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1761,Z5745,Z1761,Z1761⟩,⟨(R u57 Z2945 57),(R Z6830 u24 24),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4299 u90 90) u117 117)⟩,⟨⟨Z926,(R Z5363 u90 90),Z926,Z926⟩,⟨(R Z1947 u54 54),Z6080,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u126 Z3306 126),Z7112,(R u126 Z3306 126),(R u126 Z3306 126)⟩,Z4774⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5071 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1365 u28 28),Z5511,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u46 Z2297 46),Z6428,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3609,(R Z7544 u52 52),Z3609,Z3609⟩⟩,⟨⟨Z436,(R (R Z5174 u84 84) u117 117),Z436,Z436⟩,⟨Z1641,(R Z5639 u117 117),Z1641,Z1641⟩,⟨(R Z2634 u52 52),(R Z6660 u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3835,(R (R Z7744 u28 28) u108 108),Z3835,Z3835⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5288 u109 109) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1822,(R Z5817 u109 109),Z1822,Z1822⟩,⟨(R u121 Z2961 121),Z6858,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4455 u117 117)⟩,⟨⟨(R Z1049 u23 23),(R (R (R Z5393 u90 90) u109 109) u117 117),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u7 Z1986 7),(R Z6164 u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3359,(R (R Z7198 u80 80) u108 108),Z3359,Z3359⟩,(R Z4794 u90 90)⟩⟩,⟨⟨⟨Z163,(R Z5092 u84 84),Z163,Z163⟩,⟨(R (R Z1441 u84 84) u90 90),Z5535,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R Z6494 u24 24) u28 28),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127)⟩,⟨Z3645,(R Z7589 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R Z518 u43 43),(R Z5202 u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u65 Z1694 65),Z5670,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2700,Z6725,Z2700,Z2700⟩,⟨Z3882,(R Z7796 u52 52),Z3882,Z3882⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5319 u90 90) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1856,(R Z5853 u117 117),Z1856,Z1856⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6925,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R Z4631 u109 109)⟩,⟨⟨Z1108,Z5425,Z1108,Z1108⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6226 u52 52),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z3417,(R (R Z7255 u28 28) u52 52),Z3417,Z3417⟩,Z4821⟩⟩,⟨⟨⟨Z270,(R (R Z5119 u84 84) u109 109),Z270,Z270⟩,⟨Z1495,(R Z5568 u117 117),Z1495,Z1495⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z6530 u24 24),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3725,(R Z7646 u28 28),Z3725,Z3725⟩⟩,⟨⟨Z561,Z5229,Z561,Z561⟩,⟨Z1740,Z5710,Z1740,Z1740⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6779 u80 80),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z4211⟩,⟨⟨Z876,(R Z5341 u90 90),Z876,Z876⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),Z6004,(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,⟨(R u126 Z3197 126),(R Z6996 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4753 u84 84)⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),(R Z5450 u117 117),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2151,(R Z6300 u80 80),Z2151,Z2151⟩,⟨Z3475,(R (R Z7413 u28 28) u80 80),Z3475,Z3475⟩,Z4847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4861,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u87 (R u71 Z1175 71) 87),Z5458,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z6316 u80 80),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3505,(R (R (R Z7442 u24 24) u52 52) u80 80),Z3505,Z3505⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z5127 u84 84),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u126 Z1535 126),Z5587,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2516 57),(R Z6542 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3752,(R Z7678 u108 108),Z3752,Z3752⟩⟩,⟨⟨Z580,(R Z5239 u109 109),Z580,Z580⟩,⟨Z1749,(R Z5725 u109 109),Z1749,Z1749⟩,⟨(R u63 (R u56 Z2830 56) 63),(R (R Z6789 u80 80) u108 108),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,Z4231⟩,⟨⟨Z881,(R Z5347 u90 90),Z881,Z881⟩,⟨Z1924,(R Z6022 u52 52),Z1924,Z1924⟩,⟨(R u126 Z3204 126),(R Z7014 u52 52),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R Z4760 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4899 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5489,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2255,(R Z6386 u108 108),Z2255,Z2255⟩,⟨Z3568,(R Z7514 u24 24),Z3568,Z3568⟩⟩,⟨⟨(R u1 Z396 1),(R Z5150 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u87 Z1590 87),Z5612,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2598,Z6620,Z2598,Z2598⟩,⟨Z3805,(R Z7717 u24 24),Z3805,Z3805⟩⟩,⟨⟨(R u78 Z683 78),(R Z5264 u117 117),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1787 u43 43),(R (R Z5764 u109 109) u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2950 121),(R (R Z6837 u24 24) u52 52),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4353 u117 117)⟩,⟨⟨Z958,(R (R Z5369 u90 90) u117 117),Z958,Z958⟩,⟨Z1962,Z6108,Z1962,Z1962⟩,⟨Z3323,(R (R Z7126 u24 24) u52 52),Z3323,Z3323⟩,(R Z4780 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5077 u84 84) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1373,(R Z5517 u117 117),Z1373,Z1373⟩,⟨Z2310,Z6448,Z2310,Z2310⟩,⟨Z3616,(R Z7564 u52 52),Z3616,Z3616⟩⟩,⟨⟨Z470,(R (R Z5183 u84 84) u117 117),Z470,Z470⟩,⟨(R Z1655 u80 80),Z5653,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2646,Z6680,Z2646,Z2646⟩,⟨Z3858,(R Z7753 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R u7 Z723 7),Z5296,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1831,(R (R Z5824 u109 109) u117 117),Z1831,Z1831⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6867 u52 52),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4495⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R Z5401 u90 90),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u7 Z1995 7),Z6180,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3378,(R Z7227 u24 24),Z3378,Z3378⟩,Z4802⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R Z5100 u84 84),(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5544,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2459,(R Z6506 u24 24),Z2459,Z2459⟩,⟨Z3658,(R Z7594 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R u107 Z535 107),Z5210,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u65 Z1703 65),(R Z5685 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2716 u84 84),Z6739,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3995,(R Z7823 u108 108),Z3995,Z3995⟩⟩,⟨⟨(R u65 Z843 65),(R Z5325 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1866 u108 108),Z5968,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6938 u80 80),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4659 u117 117)⟩,⟨⟨Z1118,Z5433,Z1118,Z1118⟩,⟨(R u57 Z2089 57),Z6248,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3428,(R Z7309 u24 24),Z3428,Z3428⟩,Z4828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4866,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1235,(R Z5465 u109 109),Z1235,Z1235⟩,⟨(R u107 Z2228 107),(R Z6328 u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3515,(R (R Z7457 u80 80) u108 108),Z3515,Z3515⟩⟩,⟨⟨(R u7 Z308 7),(R Z5132 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5592,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u121 Z2542 121),(R Z6568 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3775,(R (R Z7691 u24 24) u28 28),Z3775,Z3775⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z5245,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1754,(R Z5730 u109 109),Z1754,Z1754⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z6804 u52 52),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,Z4247⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5353 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u46 Z1929 46),(R Z6044 u80 80),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u63 Z3231 63),(R Z7042 u24 24),(R u63 Z3231 63),(R u63 Z3231 63)⟩,(R (R Z4764 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5060 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5495 u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2259,(R Z6406 u24 24),Z2259,Z2259⟩,⟨Z3575,(R (R Z7518 u24 24) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z418 65),(R Z5155 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5626 u109 109),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2607,Z6632,Z2607,Z2607⟩,⟨Z3826,(R (R (R Z7728 u24 24) u52 52) u108 108),Z3826,Z3826⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),Z5271,(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨(R u107 Z1793 107),Z5772,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u121 Z2954 121),(R Z6843 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4383⟩,⟨⟨(R (R (R Z992 u24 24) u28 28) u52 52),(R Z5376 u90 90),(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z992 u24 24) u28 28) u52 52)⟩,⟨(R Z1971 u110 110),Z6124,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3335,(R (R Z7168 u52 52) u108 108),Z3335,Z3335⟩,(R Z4786 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5082 u84 84) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1390,(R Z5524 u109 109),Z1390,Z1390⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6468,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3632,(R Z7579 u24 24),Z3632,Z3632⟩⟩,⟨⟨Z481,(R Z5194 u90 90),Z481,Z481⟩,⟨Z1659,Z5658,Z1659,Z1659⟩,⟨Z2659,(R (R Z6694 u52 52) u108 108),Z2659,Z2659⟩,⟨Z3862,(R (R Z7759 u28 28) u108 108),Z3862,Z3862⟩⟩,⟨⟨Z778,(R Z5303 u117 117),Z778,Z778⟩,⟨(R Z1844 u52 52),(R (R Z5833 u109 109) u117 117),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u57 Z3022 57),(R Z6876 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4539 u117 117)⟩,⟨⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R Z5408 u90 90) u117 117),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨Z2041,(R Z6192 u24 24),Z2041,Z2041⟩,⟨Z3385,(R Z7243 u24 24),Z3385,Z3385⟩,(R Z4809 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5107 u84 84) u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1464,Z5549,Z1464,Z1464⟩,⟨(R u46 Z2467 46),(R Z6514 u24 24),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3670,(R Z7623 u108 108),Z3670,Z3670⟩⟩,⟨⟨Z548,Z5215,Z548,Z548⟩,⟨Z1723,Z5691,Z1723,Z1723⟩,⟨(R (R Z2740 u54 54) u61 61),Z6750,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z4171 u84 84),(R Z7835 u52 52),(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5332 u90 90) u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1885,Z5980,Z1885,Z1885⟩,⟨(R Z3118 u108 108),(R Z6957 u52 52),(R Z3118 u108 108),(R Z3118 u108 108)⟩,Z4687⟩,⟨⟨Z1126,(R Z5439 u117 117),Z1126,Z1126⟩,⟨(R u121 Z2119 121),Z6264,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3445,Z7340,Z3445,Z3445⟩,(R Z4834 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4879 u109 109) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 Z1248 57),(R Z5469 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2234 107),(R Z6338 u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3527,(R (R (R Z7484 u52 52) u80 80) u108 108),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z336 7),(R Z5138 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u63 Z1560 63),(R Z5600 u109 109),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2560,Z6584,Z2560,Z2560⟩,⟨Z3782,(R (R Z7696 u24 24) u28 28),Z3782,Z3782⟩⟩,⟨⟨Z599,Z5251,Z599,Z599⟩,⟨Z1758,(R Z5739 u117 117),Z1758,Z1758⟩,⟨(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),Z6823,(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64)⟩,(R Z4291 u90 90)⟩,⟨⟨(R Z915 u90 90),(R Z5358 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1937,(R Z6060 u24 24),Z1937,Z1937⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7084 u24 24),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,Z4770⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5066 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1359,(R Z5504 u117 117),Z1359,Z1359⟩,⟨(R Z2263 u43 43),Z6416,(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨Z3593,(R (R Z7529 u28 28) u52 52),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1634,Z5632,Z1634,Z1634⟩,⟨Z2612,(R Z6646 u52 52),Z2612,Z2612⟩,⟨Z3830,(R (R Z7739 u28 28) u52 52),Z3830,Z3830⟩⟩,⟨⟨(R u7 Z707 7),(R Z5285 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1818,(R Z5779 u117 117),Z1818,Z1818⟩,⟨(R u121 Z2958 121),(R Z6852 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4415⟩,⟨⟨Z1032,(R (R Z5390 u90 90) u109 109),Z1032,Z1032⟩,⟨(R Z1976 u110 110),Z6148,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3352,(R (R Z7192 u28 28) u80 80),Z3352,Z3352⟩,(R (R Z4791 u90 90) u109 109)⟩⟩,⟨⟨⟨Z160,(R Z5088 u84 84),Z160,Z160⟩,⟨Z1427,(R Z5528 u117 117),Z1427,Z1427⟩,⟨Z2401,Z6484,Z2401,Z2401⟩,⟨Z3641,(R (R Z7584 u24 24) u108 108),Z3641,Z3641⟩⟩,⟨⟨Z514,(R Z5198 u90 90),Z514,Z514⟩,⟨(R u1 Z1672 1),Z5665,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2665,(R Z6710 u52 52),Z2665,Z2665⟩,⟨Z3875,(R (R Z7766 u28 28) u52 52),Z3875,Z3875⟩⟩,⟨⟨Z783,(R Z5314 u90 90),Z783,Z783⟩,⟨Z1850,(R Z5843 u117 117),Z1850,Z1850⟩,⟨(R u121 Z3046 121),(R Z6883 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4571⟩,⟨⟨Z1103,Z5421,Z1103,Z1103⟩,⟨Z2052,Z6212,Z2052,Z2052⟩,⟨Z3412,(R Z7248 u28 28),Z3412,Z3412⟩,Z4816⟩⟩,⟨⟨⟨Z247,(R Z5113 u84 84),Z247,Z247⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5562 u109 109) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6524 u24 24),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3696,(R Z7632 u52 52),Z3696,Z3696⟩⟩,⟨⟨Z555,Z5223,Z555,Z555⟩,⟨Z1734,Z5700,Z1734,Z1734⟩,⟨(R u126 Z2815 126),Z6756,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4195,(R Z7848 u52 52),Z4195,Z4195⟩⟩,⟨⟨Z864,(R (R Z5336 u90 90) u117 117),Z864,Z864⟩,⟨Z1895,(R Z5992 u28 28),Z1895,Z1895⟩,⟨(R Z3123 u108 108),(R Z6986 u24 24),(R Z3123 u108 108),(R Z3123 u108 108)⟩,(R Z4715 u117 117)⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),(R Z5446 u109 109),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u46 Z2141 46),(R Z6288 u52 52),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3470,(R (R Z7407 u80 80) u108 108),Z3470,Z3470⟩,Z4843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4887,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1279 121),(R Z5483 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z6358 u24 24),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3534,(R Z7497 u108 108),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z343 7),(R Z5143 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1574 u23 23),Z5606,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6596 u52 52),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3787,(R (R Z7701 u24 24) u108 108),Z3787,Z3787⟩⟩,⟨⟨(R Z623 u14 14),Z5258,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1762,(R Z5748 u117 117),Z1762,Z1762⟩,⟨(R u57 Z2946 57),(R Z6831 u24 24),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4307 u90 90)⟩,⟨⟨(R Z938 u23 23),(R (R Z5365 u90 90) u109 109),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1951,Z6092,Z1951,Z1951⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7120 u24 24),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩,(R Z4776 u109 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5073 u84 84) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1368,(R Z5513 u109 109),Z1368,Z1368⟩,⟨(R u46 Z2299 46),Z6432,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3610,(R Z7553 u108 108),Z3610,Z3610⟩⟩,⟨⟨Z440,(R Z5176 u84 84),Z440,Z440⟩,⟨Z1643,Z5641,Z1643,Z1643⟩,⟨(R Z2635 u52 52),Z6664,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3837,(R (R Z7746 u28 28) u52 52),Z3837,Z3837⟩⟩,⟨⟨(R u7 Z716 7),(R Z5290 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1823,(R Z5818 u109 109),Z1823,Z1823⟩,⟨(R u121 Z2962 121),(R Z6859 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4469⟩,⟨⟨(R u87 Z1050 87),(R (R Z5395 u90 90) u109 109),(R u87 Z1050 87),(R u87 Z1050 87)⟩,⟨(R u7 Z1987 7),Z6168,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3372,(R Z7204 u24 24),Z3372,Z3372⟩,(R (R Z4795 u90 90) u117 117)⟩⟩,⟨⟨⟨Z164,(R (R Z5094 u84 84) u109 109),Z164,Z164⟩,⟨(R (R Z1442 u84 84) u90 90),Z5537,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2454,(R (R Z6496 u24 24) u28 28),Z2454,Z2454⟩,⟨Z3647,(R Z7590 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R Z519 u43 43),(R Z5203 u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u65 Z1695 65),(R Z5680 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2706,(R Z6727 u108 108),Z2706,Z2706⟩,⟨Z3883,Z7798,Z3883,Z3883⟩⟩,⟨⟨(R u1 Z817 1),(R Z5320 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1857,Z5855,Z1857,Z1857⟩,⟨(R u121 Z3059 121),Z6926,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4633 u109 109) u117 117)⟩,⟨⟨Z1109,Z5426,Z1109,Z1109⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6232,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z3422,(R Z7261 u108 108),Z3422,Z3422⟩,(R Z4822 u117 117)⟩⟩,⟨⟨⟨(R u78 Z290 78),(R Z5120 u84 84),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1496,(R Z5573 u117 117),Z1496,Z1496⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),(R Z6532 u24 24),(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3727,(R (R Z7650 u28 28) u52 52),Z3727,Z3727⟩⟩,⟨⟨Z564,(R Z5231 u117 117),Z564,Z564⟩,⟨Z1741,Z5711,Z1741,Z1741⟩,⟨Z2825,(R (R Z6782 u24 24) u80 80),Z2825,Z2825⟩,Z4215⟩,⟨⟨Z877,(R Z5342 u90 90),Z877,Z877⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z6008,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u126 Z3199 126),(R (R Z6999 u28 28) u52 52),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4754 u84 84)⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),Z5452,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u46 Z2154 46),(R Z6304 u80 80),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3498,(R (R Z7419 u80 80) u108 108),Z3498,Z3498⟩,(R Z4851 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30675 ok30675)
