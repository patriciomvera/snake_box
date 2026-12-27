import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s14035 : Store4 := (node (node (node (node (node (lf 1204357) (lf 44535388872717) (lf 3457357) (lf 6272631656766815633428)) (node (lf 6107144219) (lf 2023647) (lf 7084369465202851627036) (lf 6107144219)) (node (lf 1062944631225090188) (lf 15504007331) (lf 8264961094718503436332) (lf 1062944631225090188)) (node (lf 12819284126) (lf 2023651) (lf 16846274696) (lf 12819284126))) (node (node (lf 13221798021) (lf 8707854107422429315212) (lf 3424613) (lf 8560054952304818077732)) (node (lf 120956816359564) (lf 120410684874907) (lf 119858310889516) (lf 120956816359564)) (node (lf 12416606373) (lf 1044961022799544484) (lf 8412670160794827784246) (lf 12416606373)) (node (lf 46734412161093) (lf 974951) (lf 765688911594078220) (lf 46734412161093))) (node (node (lf 918828892453707908) (lf 1008921229322191048) (lf 3424633) (lf 1071984266475012144)) (node (lf 12013887651) (lf 14832853205) (lf 116561118134336) (lf 12013887651)) (node (lf 105015642841239) (lf 7047258185) (lf 9150611991234194735176) (lf 105015642841239)) (node (lf 117111747289221) (lf 208914994659388) (lf 1044939576282251326) (lf 117111747289221))) (node (node (lf 12013723795) (lf 51132995625029) (lf 3539327) (lf 12013723795)) (node (lf 15436529831) (lf 6510338129) (lf 119860995244116) (lf 15436529831)) (node (lf 1414164371881738266) (lf 15906480301) (lf 8412724223781565628506) (lf 1414164371881738266)) (node (lf 1663051) (lf 3514795) (lf 1044917586318131212) (lf 1663051)))) (node (node (node (lf 1597587) (lf 130306155323595) (lf 3424597) (lf 130853696094256)) (node (lf 86871888846994) (lf 1843413) (lf 8265060165114212745244) (lf 86871888846994)) (node (lf 106114751766673) (lf 13134604255219359170596) (lf 9150449846254446313516) (lf 106114751766673)) (node (lf 141300197695665) (lf 2056403) (lf 138004682539044) (lf 141300197695665))) (node (node (lf 13422895236) (lf 14966972619) (lf 3391851) (lf 855780697364217904)) (node (lf 12819095703) (lf 1810525) (lf 136350985551916) (lf 12819095703)) (node (lf 12349489300) (lf 128108608643239) (lf 7822338327135587500096) (lf 12349489300)) (node (lf 112713432342723) (lf 16712130743) (lf 12349259912) (lf 112713432342723))) (node (node (lf 13825720464) (lf 1008921229187940496) (lf 3539321) (lf 8560226103384309628990)) (node (lf 11611185315) (lf 15101304989) (lf 136352327729216) (lf 11611185315)) (node (lf 9076653869361651925158) (lf 136904835899593) (lf 8412670172889455689804) (lf 9076653869361651925158)) (node (lf 7822338331541218279556) (lf 2105581) (lf 15570370664) (lf 7822338331541218279556))) (node (node (lf 1220629) (lf 102762974726246480931749908) (lf 100066027552796) (lf 1220629)) (node (lf 1409195) (lf 17248821471) (lf 136353669906516) (lf 1409195)) (node (lf 499757) (lf 1958094) (lf 137998105640972) (lf 499757)) (node (lf 120410282221763) (lf 3391803) (lf 8560027917512914272268) (lf 120410282221763)))) (node (node (node (lf 10000343173) (lf 130306155323589) (lf 3391835) (lf 909834886935298116)) (node (lf 1286173) (lf 2040033) (lf 9150539909450900865052) (lf 1286173)) (node (lf 105564995944592) (lf 130307497681061) (lf 7527136373262611120182) (lf 105564995944592)) (node (lf 140750441873584) (lf 1728691) (lf 138004682588202) (lf 140750441873584))) (node (node (lf 112711552868493) (lf 5436448841) (lf 3375473) (lf 1044939578295517246)) (node (lf 794689) (lf 6241869853) (lf 116560447045686) (lf 794689)) (node (lf 1499191) (lf 1108013067185963174) (lf 8486457142587358347328) (lf 1499191)) (node (lf 125907840311491) (lf 2039929) (lf 765702105733611556) (lf 125907840311491))) (node (node (lf 11879456905) (lf 14698586323) (lf 3416479) (lf 11879456905)) (node (lf 15369347237) (lf 1826911) (lf 125357748158536) (lf 15369347237)) (node (lf 12953526455) (lf 136355080093896) (lf 8412724216084984234060) (lf 12953526455)) (node (lf 1646665) (lf 25636552798) (lf 675621317361434636) (lf 1646665))) (node (node (lf 10537312389) (lf 117112149942421) (lf 116558702215196) (lf 10537312389)) (node (lf 26941055131685) (lf 1859683) (lf 125359358771296) (lf 26941055131685)) (node (lf 4094009373) (lf 24696913968) (lf 137999716253732) (lf 4094009373)) (node (lf 119860593524939) (lf 3350935) (lf 7010555458514021908492) (lf 119860593524939)))) (node (node (node (lf 11074117765) (lf 8707854109071898132676) (lf 3440993) (lf 130857454190696)) (node (lf 86321998758028) (lf 52232909840411) (lf 105564659515436) (lf 86321998758028)) (node (lf 1466531) (lf 128108474179749) (lf 9150449851752004452406) (lf 1466531)) (node (lf 14161633475) (lf 958549) (lf 16845881406) (lf 14161633475))) (node (node (lf 774704907479523460) (lf 114912858317001) (lf 3482023) (lf 8560081977201117233194)) (node (lf 15235063971) (lf 6241820749) (lf 126456051843126) (lf 15235063971)) (node (lf 105015777091735) (lf 7047274597) (lf 9150593972437638709312) (lf 105015777091735)) (node (lf 125908377215173) (lf 141303956300009) (lf 11812274224) (lf 125908377215173))) (node (node (lf 10403094675) (lf 1728707) (lf 3359103) (lf 10403094675)) (node (lf 127005875298467) (lf 14967070927) (lf 123158993305676) (lf 127005875298467)) (node (lf 4228358187) (lf 24294015018) (lf 9150566961834990714964) (lf 4228358187)) (node (lf 13490495625) (lf 17248821441) (lf 81373255860236) (lf 13490495625))) (node (node (lf 954848892909928580) (lf 121510330671253) (lf 136349911810076) (lf 954848892909928580)) (node (lf 130304007577741) (lf 15504023779) (lf 136354743648356) (lf 130304007577741)) (node (lf 516151) (lf 974899) (lf 2056328) (lf 516151)) (node (lf 44535388921925) (lf 3547567) (lf 1071971069919363084) (lf 44535388921925))))) (node (node (node (node (lf 1335429) (lf 12249052440094493458500) (lf 3490125) (lf 6493992585651732906004)) (node (lf 155037179543579) (lf 1826967) (lf 8412580074508629049372) (lf 155037179543579)) (node (lf 1062946280693858444) (lf 1035953273856082082) (lf 7527136367765052981292) (lf 1062946280693858444)) (node (lf 1441187619047702576) (lf 2023635) (lf 138004682342412) (lf 1441187619047702576))) (node (node (lf 7231862348606289805445) (lf 8707854109071898083468) (lf 3457381) (lf 7010555471708161441828)) (node (lf 10671579287) (lf 9224371956933029675210) (lf 123156845821996) (lf 10671579287)) (node (lf 12416606357) (lf 1062975421309026468) (lf 9150539923744552026166) (lf 12416606357)) (node (lf 55530505183301) (lf 974903) (lf 792710509358350348) (lf 55530505183301))) (node (node (lf 1302673) (lf 941365585509941392) (lf 3449251) (lf 12752191550)) (node (lf 15235113123) (lf 14832853197) (lf 123158187999296) (lf 15235113123)) (node (lf 100617327796375) (lf 8121032777) (lf 9150620998433449492552) (lf 100617327796375)) (node (lf 125907840311429) (lf 2105595) (lf 13154451524) (lf 125907840311429))) (node (node (lf 12013756563) (lf 12544308438262509879364) (lf 1409068) (lf 12013756563)) (node (lf 1400875) (lf 1585320401457348688) (lf 123159530176596) (lf 1400875)) (node (lf 1414164371881672730) (lf 130307430383788) (lf 9150593986731289870426) (lf 1414164371881672730)) (node (lf 6107537483) (lf 3383707) (lf 7010456379322219577356) (lf 6107537483)))) (node (node (node (lf 1597603) (lf 121509793849541) (lf 3473749) (lf 114361558548560)) (node (lf 119857371906203) (lf 1745097) (lf 8412634117704157593628) (lf 119857371906203)) (node (lf 105564995944592) (lf 13134604253569890156580) (lf 8486457131592242069548) (lf 105564995944592)) (node (lf 106115624272048) (lf 2056371) (lf 2056358) (lf 106115624272048))) (node (node (lf 13422952585) (lf 16040714443) (lf 3441003) (lf 1507494)) (node (lf 14966841503) (lf 6510321755) (lf 105565330604086) (lf 14966841503)) (node (lf 101167016476820) (lf 1108016365787996386) (lf 8265060184905422045248) (lf 101167016476820)) (node (lf 117111478853827) (lf 2023655) (lf 1228936) (lf 117111478853827))) (node (node (lf 9731940489) (lf 1728595) (lf 3187075) (lf 8560289153779092930622)) (node (lf 125905692565667) (lf 14832804045) (lf 112163608428616) (lf 125905692565667)) (node (lf 9076653869361651925142) (lf 1117020816129425608) (lf 9150539935839179931724) (lf 9076653869361651925142)) (node (lf 8412634141899923931268) (lf 2105565) (lf 1044946173352017994) (lf 8412634141899923931268))) (node (node (lf 5704491029) (lf 12544308438262509764628) (lf 105563585773596) (lf 5704491029)) (node (lf 11544125602) (lf 15101305041) (lf 123159932829786) (lf 11544125602)) (node (lf 499741) (lf 16040902862) (lf 137998642511892) (lf 499741)) (node (lf 120410416439491) (lf 3440955) (lf 855775198061248524) (lf 120410416439491)))) (node (node (node (lf 11074084997) (lf 130306155323533) (lf 3473755) (lf 936856484699570244)) (node (lf 1946378261) (lf 2040009) (lf 8412724189696705167388) (lf 1946378261)) (node (lf 12886352016) (lf 125909316706469) (lf 7822284278442500816950) (lf 12886352016)) (node (lf 13624713411) (lf 1126035161941164210) (lf 855780694075883568) (lf 13624713411))) (node (node (lf 112710479093893) (lf 6510223437) (lf 3408241) (lf 13557350474)) (node (lf 11208532131) (lf 6510321749) (lf 119858981978166) (lf 11208532131)) (node (lf 101717107957927) (lf 1108016365787996326) (lf 9150539929242110165056) (lf 101717107957927)) (node (lf 125908377182403) (lf 1693419988264583272) (lf 792723703497883684) (lf 125908377182403))) (node (node (lf 14026940553) (lf 14295916739) (lf 3441021) (lf 14026940553)) (node (lf 125905692565637) (lf 6510338139) (lf 126457259802696) (lf 125905692565637)) (node (lf 16711622839) (lf 136355080077512) (lf 9150593979034708475980) (lf 16711622839)) (node (lf 57729796874309) (lf 25636552766) (lf 747678911399362572) (lf 57729796874309))) (node (node (lf 117108525670533) (lf 14832804037) (lf 123155772080156) (lf 117108525670533)) (node (lf 26941055131661) (lf 6913040483) (lf 126458870415456) (lf 26941055131661)) (node (lf 1564735) (lf 24696717360) (lf 138000118906922) (lf 1564735)) (node (lf 119860459299010) (lf 3408193) (lf 8560081960708442816524) (lf 119860459299010)))) (node (node (node (lf 13221601413) (lf 8117504253868195217548) (lf 3490145) (lf 936849887898239002)) (node (lf 120956816408724) (lf 12765570287955625001034) (lf 109962706092076) (lf 120956816408724)) (node (lf 1466515) (lf 130307497435301) (lf 7822338321638029361206) (lf 1466515)) (node (lf 15235375299) (lf 991351) (lf 666609719791747084) (lf 15235375299))) (node (node (lf 918820095555379332) (lf 123709085573325) (lf 3359091) (lf 936849888971980842)) (node (lf 11476983971) (lf 6241820701) (lf 136351656640566) (lf 11476983971)) (node (lf 101717107859607) (lf 8121032807) (lf 9150503904843137646664) (lf 101717107859607)) (node (lf 117111478853765) (lf 16712016057) (lf 104465953783870) (lf 117111478853765))) (node (node (lf 12013707411) (lf 1728659) (lf 3383707) (lf 12013707411)) (node (lf 12215181474) (lf 14967070879) (lf 125358016593996) (lf 12215181474)) (node (lf 4228276267) (lf 199018181902378) (lf 8412724220483030745172) (lf 4228276267)) (node (lf 14027399305) (lf 141303889002688) (lf 882787999732498444) (lf 14027399305))) (node (node (lf 12282159251) (lf 990909030104334484) (lf 6715389547731715719196) (lf 12282159251)) (node (lf 792728653582860428) (lf 15369789635) (lf 136354877866086) (lf 792728653582860428)) (node (lf 106115691372703) (lf 811091) (lf 138002266390602) (lf 106115691372703)) (node (lf 44535388921869) (lf 3162443) (lf 1071984264059093004) (lf 44535388921869))))) (node (node (node (node (lf 1597573) (lf 12249052438445024641036) (lf 3178833) (lf 855775198598119444)) (node (lf 120407194837147) (lf 2023575) (lf 9150449837458353291292) (lf 120407194837147)) (node (lf 1450033) (lf 1876069) (lf 7822284272944942678060) (lf 1450033)) (node (lf 106115691389105) (lf 2023603) (lf 16846274710) (lf 106115691389105))) (node (node (lf 9664798852) (lf 14027448523) (lf 3506533) (lf 8560081973902582349860)) (node (lf 12819095707) (lf 9224371956933029675162) (lf 125355869110316) (lf 12819095707)) (node (lf 12416491669) (lf 1062977070777794724) (lf 8412724203990356328502) (lf 12416491669)) (node (lf 55531042054213) (lf 16712130791) (lf 1044912088491556876) (lf 55531042054213))) (node (node (lf 1695889) (lf 1008921229322190992) (lf 3473785) (lf 936853188446388286)) (node (lf 8338730055520019054755) (lf 14832853149) (lf 125357211287616) (lf 8338730055520019054755)) (node (lf 135802505322647) (lf 136904835916005) (lf 8043735291414593568844) (lf 135802505322647)) (node (lf 125908377182341) (lf 2056429) (lf 1044942874817134660) (lf 125908377182341))) (node (node (lf 14161240211) (lf 12544308438262509879316) (lf 1785946) (lf 14161240211)) (node (lf 368683) (lf 15101321437) (lf 125358553464916) (lf 368683)) (node (lf 1414163271698956314) (lf 1958118) (lf 9150612004428334268512) (lf 1414163271698956314)) (node (lf 181425459003467) (lf 3326235) (lf 84671790792716) (lf 181425459003467)))) (node (node (node (lf 106663500726404) (lf 130305886871749) (lf 3490133) (lf 12751913022)) (node (lf 119857237680274) (lf 2040021) (lf 8265096193911231774748) (lf 119857237680274)) (node (lf 12886352044) (lf 13134604255219358924836) (lf 9150539918246993887276) (lf 12886352044)) (node (lf 140750441922744) (lf 1859795) (lf 16846274726) (lf 140750441922744))) (node (node (lf 1155085) (lf 16040845519) (lf 3457387) (lf 12752044094)) (node (lf 532509) (lf 6241869909) (lf 109963377180726) (lf 532509)) (node (lf 11946721428) (lf 9076870068535266394278) (lf 8043735284817523802176) (lf 11946721428)) (node (lf 125907571876035) (lf 16577781943) (lf 127553416265832) (lf 125907571876035))) (node (node (lf 11879456909) (lf 6107603027) (lf 3375485) (lf 1071984267414536254)) (node (lf 15369281699) (lf 14832803997) (lf 116561655005256) (lf 15369281699)) (node (lf 9076626847213796245654) (lf 128108541542600) (lf 8265123241897275113548) (lf 9076626847213796245654)) (node (lf 8412670170696942895236) (lf 1941725) (lf 1044949471886901328) (lf 8412670170696942895236))) (node (node (lf 10537312403) (lf 14295916741) (lf 109961632350236) (lf 10537312403)) (node (lf 1400994) (lf 17248821457) (lf 125358956118106) (lf 1400994)) (node (lf 4362575917) (lf 7047094321) (lf 16845553800) (lf 4362575917)) (node (lf 981897982156300482) (lf 3473723) (lf 7010528436916257636364) (lf 981897982156300482)))) (node (node (node (lf 13221568645) (lf 121509793800333) (lf 3490139) (lf 936859783234453578)) (node (lf 1946378253) (lf 15101239497) (lf 9150593952646429409308) (lf 1946378253)) (node (lf 450611) (lf 130307766132933) (lf 8043645207327418089526) (lf 450611)) (node (lf 14161584323) (lf 991349) (lf 138004682637360) (lf 14161584323))) (node (node (lf 112711552835717) (lf 6510223433) (lf 3441009) (lf 130855843709008)) (node (lf 11476967587) (lf 6510321741) (lf 123157516910646) (lf 11476967587)) (node (lf 101717107957911) (lf 1108016365720846502) (lf 8265123235300205346880) (lf 101717107957911)) (node (lf 117111747322053) (lf 1693419988264583272) (lf 127554490007656) (lf 117111747322053))) (node (node (lf 14027202705) (lf 14295916691) (lf 3473789) (lf 14027202705)) (node (lf 15369281669) (lf 15101321435) (lf 136352864600136) (lf 15369281669)) (node (lf 16711688377) (lf 24294211658) (lf 8265123246295321624660) (lf 16711688377)) (node (lf 14027399365) (lf 210014640521278) (lf 828743704692031500) (lf 14027399365))) (node (node (lf 14295474325) (lf 14832803989) (lf 125354795368476) (lf 14295474325)) (node (lf 24741897609229) (lf 827491) (lf 136354475212896) (lf 24741897609229)) (node (lf 532543) (lf 974947) (lf 138000521560112) (lf 532543)) (node (lf 119860593516738) (lf 3440961) (lf 1071953477733056524) (lf 119860593516738)))) (node (node (node (lf 11074183301) (lf 8707800064226900869260) (lf 3514795) (lf 855775199671861284)) (node (lf 120956816408716) (lf 12765570287955625000986) (lf 112161729380396) (lf 120956816408716)) (node (lf 12282388643) (lf 1062977070778040516) (lf 8265060179407863906358) (lf 12282388643)) (node (lf 1017928978064244931) (lf 8121147495) (lf 693631317556019212) (lf 1017928978064244931))) (node (node (lf 918828891648401540) (lf 123709085573321) (lf 3375481) (lf 1044936280431722544)) (node (lf 12013854883) (lf 6241755165) (lf 109964048269376) (lf 12013854883)) (node (lf 135802102669479) (lf 7047274569) (lf 9150593976835685220424) (lf 135802102669479)) (node (lf 125907571875973) (lf 2056411) (lf 1507464) (lf 125907571875973))) (node (node (lf 14161191059) (lf 14698569923) (lf 3408255) (lf 14161191059)) (node (lf 15436406946) (lf 1843297) (lf 126457528238156) (lf 15436406946)) (node (lf 4228210715) (lf 15906676941) (lf 9150593983432754987092) (lf 4228210715)) (node (lf 15638012041) (lf 3449251) (lf 909809597496770572) (lf 15638012041))) (node (node (lf 100066162565266) (lf 1827027) (lf 7084324429206577840156) (lf 100066162565266)) (node (lf 1062946280693907620) (lf 15369789603) (lf 7084369473998944649260) (lf 1062946280693907620)) (node (lf 12886466742) (lf 13651122103079349665842) (lf 138003608567902) (lf 12886466742)) (node (lf 51132458688581) (lf 3342667) (lf 7010456383720266088468) (lf 51132458688581))))) (node (node (node (node (lf 1335443) (lf 12249052440094493409292) (lf 3391829) (lf 6494019607249497178132)) (node (lf 120407060603027) (lf 135254830104726) (lf 7822338307344378200092) (lf 120407060603027)) (node (lf 4362477613) (lf 13134604255219359170628) (lf 8265006130714777223212) (lf 4362477613)) (node (lf 141300197744825) (lf 2056419) (lf 16845586458) (lf 141300197744825))) (node (node (lf 109960827576452) (lf 16040730831) (lf 3359083) (lf 1071984265669705764)) (node (lf 14966579355) (lf 9224362949183415074970) (lf 126455380754476) (lf 14966579355)) (node (lf 12349489316) (lf 131407277777123) (lf 9150593966940080570422) (lf 12349489316)) (node (lf 55531042086981) (lf 2040055) (lf 693635715602530324) (lf 55531042086981))) (node (node (lf 1695903) (lf 1008921229322158224) (lf 3506553) (lf 15973466174)) (node (lf 1351717) (lf 15101305037) (lf 126456722931776) (lf 1351717)) (node (lf 135801968320663) (lf 128108608659657) (lf 8265096220299510841420) (lf 135801968320663)) (node (lf 8412670172896167502018) (lf 2056413) (lf 13959757904) (lf 8412670172896167502018))) (node (node (lf 7748434236364146507923) (lf 12544308434414017740820) (lf 94568469331996) (lf 7748434236364146507923)) (node (lf 11544125602) (lf 15101321425) (lf 126458065109076) (lf 11544125602)) (node (lf 532541) (lf 16040902862) (lf 9150621013826612281444) (lf 532541)) (node (lf 120410416455883) (lf 3359035) (lf 7010501415318493364236) (lf 120410416455883)))) (node (node (node (lf 9463472261) (lf 121510062301381) (lf 3359067) (lf 1044939577221775422)) (node (lf 119857371898002) (lf 1843401) (lf 8412670146501176623132) (lf 119857371898002)) (node (lf 11879678096) (lf 128108474425509) (lf 9150593961442522431532) (lf 11879678096)) (node (lf 140750441922736) (lf 1859763) (lf 16845717546) (lf 140750441922736))) (node (node (lf 42334217805837) (lf 1712209) (lf 3506539) (lf 936853187238428734)) (node (lf 794653) (lf 6241869901) (lf 112162400469046) (lf 794653)) (node (lf 12349374612) (lf 1071984270166999206) (lf 8265096213702441074752) (lf 12349374612)) (node (lf 117111747289283) (lf 2023607) (lf 1044919785072951322) (lf 117111747289283))) (node (node (lf 14026940557) (lf 1745107) (lf 3391869) (lf 127558247841886)) (node (lf 11611185285) (lf 14832738461) (lf 123158724870216) (lf 11611185285)) (node (lf 9076653868811560468630) (lf 1117020816129425608) (lf 9150566957436944203852) (lf 9076653868811560468630)) (node (lf 8412670172896167501956) (lf 140754267504860) (lf 130857454076008) (lf 8412670172896167501956))) (node (node (lf 14295408787) (lf 14295916693) (lf 112160655638556) (lf 14295408787)) (node (lf 1417261) (lf 1153045214564942032) (lf 136354072559706) (lf 1417261)) (node (lf 4362575901) (lf 24696914000) (lf 137999045165082) (lf 4362575901)) (node (lf 113263389532354) (lf 3522875) (lf 8560054939110678544396) (lf 113263389532354)))) (node (node (node (lf 10000375941) (lf 130305886822541) (lf 3408225) (lf 130855843577936)) (node (lf 1946329101) (lf 136354475966664) (lf 100067101294636) (lf 1946329101)) (node (lf 1499315) (lf 130307766132901) (lf 8412580088802280210486) (lf 1499315)) (node (lf 15235326147) (lf 958565) (lf 16846274744) (lf 15235326147))) (node (node (lf 112711552966797) (lf 1513262256791060552) (lf 3457393) (lf 7010555475006696325162)) (node (lf 12013838499) (lf 6510321693) (lf 125356540198966) (lf 12013838499)) (node (lf 105015777091751) (lf 1908841) (lf 8412724209487914467392) (lf 105015777091751)) (node (lf 125907840344261) (lf 206716307161204) (lf 792727002032767018) (lf 125907840344261))) (node (node (lf 10134659219) (lf 1794259) (lf 3506557) (lf 10134659219)) (node (lf 1026915284114751620) (lf 15101321375) (lf 116561923440716) (lf 1026915284114751620)) (node (lf 136352328261814) (lf 24294211626) (lf 8412697198885266473044) (lf 136352328261814)) (node (lf 15638012101) (lf 17249018049) (lf 7010429357724455305228) (lf 15638012101))) (node (node (lf 14295408773) (lf 14295802005) (lf 126454307012636) (lf 14295408773)) (node (lf 26941055082509) (lf 843875) (lf 126459138850916) (lf 26941055082509)) (node (lf 4362592311) (lf 974931) (lf 16845832328) (lf 4362592311)) (node (lf 1679437) (lf 3522881) (lf 8560145011103226118156) (lf 1679437)))) (node (node (node (lf 13221666949) (lf 8707854109071898132620) (lf 3391845) (lf 7010528450110397169700)) (node (lf 990878240020267148) (lf 12765561280206010400794) (lf 116559775957036) (lf 990878240020267148)) (node (lf 12282388627) (lf 1062977070778040484) (lf 8265096208204882935862) (lf 12282388627)) (node (lf 1613893) (lf 8121147447) (lf 738667313829806092) (lf 1613893))) (node (node (lf 918828892453732493) (lf 123709085556937) (lf 3408249) (lf 130854233178160)) (node (lf 15235080355) (lf 15101305051) (lf 112163071557696) (lf 15235080355)) (node (lf 135802102669463) (lf 8121032805) (lf 8486529204579442917448) (lf 135802102669463)) (node (lf 125908377247941) (lf 761917) (lf 114361558433872) (lf 125908377247941))) (node (node (lf 10403111059) (lf 14698569875) (lf 3506559) (lf 10403111059)) (node (lf 126456052375714) (lf 6510338141) (lf 136353133035596) (lf 126456052375714)) (node (lf 1414164371881738282) (lf 15906676909) (lf 9150611997831264501844) (lf 1414164371881738282)) (node (lf 1044949476249731208) (lf 3482023) (lf 936831195261042700) (lf 1044949476249731208))) (node (node (lf 1269787) (lf 1728663) (lf 8264916049926136627228) (lf 1269787)) (node (lf 1062946280693907596) (lf 15504007363) (lf 7822239236948668891180) (lf 1062946280693907596)) (node (lf 12886466718) (lf 2056439) (lf 138004279656552) (lf 12886466718)) (node (lf 42336231399437) (lf 3375437) (lf 84672327663636) (lf 42336231399437))))))
set_option maxRecDepth 524288 in
private def p14035 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1c1239bc02f08a610041034735823601bc096429b85560b4c14d473385ee0d52398c361006e03fa309c1ad037a003221ac01b0081107620e84348bbf0d1c18e40c385660e6406145db863e0e3c09341ff83fe177c0fc85da83ff07ec0ff8612887308cc21c472f872204a2061c115018519561ca86548e5b19641e940c382f2030a10fc2cf043d1ba61fd843f0d59197e1ca81790cbd188e374843a8be303d407885f08bcf179c07986228e570bd418447298302063a359c43b08821bc232ac6b30ca91c9e12682648e4b0f3404e416581ca05941ab83ed885a0fb2379c42d06ad116622c83d2818705a406145e3871e04b22ebc5d70bc517f6379843a876b0e541da45e38bfa025c2f145d7812602542eb43e7803600f20d1c4e509ae068c26640c381ca11341f3815e8183030406183928e470154122472183de07d416183fe8e3f0e841e946698cd20eca185c2f506151c76010814482db0e5432b816d0d650fce0b6810707e51c6e1b883df0889018e031808e8e330084006471785fe117e1d68392882b105422f8413085a0d541ba83d08e2b0a2414781c88e2703e4026803c8e2305e432b865b07a91c3e167803701411c3632c83d08e17106c22f470987ae0f3a1ffc2570549073e1ff8204838f071c00281ce8e0f013c01e470583260722381c38f06451c06068812c8dff06fc13d46fd875e0a1a37dc3af029504ae08b812a8df306fc19143eb88120faa1ffc42707fd1bde17e800c8deb103422383b68de7102413246f187360eda039c07304f51bbe17e82fb00191bb603a812c8dd7110421546e988820eda373c3d9079d1b9616182a68dc7006c01d46e18592028216cc2d904ae0a8a36fc0a300be022236ec36104411b6e03180888db3028c03e46d784ae0afc16a82a28dab035c08c812883b7076c01546d380aa043a368c30307251ac616683ce8d5f065c0e4469383120f3a339c117024d116e02a811288af0134089445585960f3a228c07900b6049a0a2c197039905060a281410725113e1dd83528897010c0bf4405816e035a11bc405046d110e339830a832f065c0ca839288730f0420d82e288430eec1a84149875e0522185c3970615080e119820284cf0e64133426b873209aa134c39904d109961cc826484c70e64131430d872e0c32183c397060d0c261cb8308883b110c21043fb88a2113a1fcc44b07f50fde1fc83f687df0fe41f7441b883a106a20ac41d0829103620e840c88071074201442d887210b2200c4390801108e21c842286fb116c1be442788b6109a1e0c4570781113e22783c0889b11341e0445388aa0f0221dc45307810df621d837c854b0ef415242a7877a0a9a151c3bd05451a0e1ec86648b1b0d8407e458b87b2199a1fec36104310fc61f883fc8b1315dc2c381850d7605fa2c3c5870b121a4c2b645898d06162c1e380250b1a010c2c4468380b21abc34145998006001c3418043004a15e22c5c011078e0ef43584589814216222c3c5870b1616622c7c0b301ad162e2c5869f02ba163a367c0f10d911b3600980268d97003c2c64677802619da364c175093110a621484510d8f11741e846c581e2118a361c22b06d11b0613b82968d7f06c419146bd80ea09ea35dc04302251ae602b86968d6f02940bf46ad872a1ab235ac16702ea060a1f4c45107d10ed61da86b3878210fc228844e8d63000400780a101191abe021858487c30f8420646ad87360ed2208c451082111062218440880f114420346ab80a21612349c0a30d251aa608a817902c11a9e11383688af715ec2b7422d845a0da2352c22700911a8e33a81808b0701642c146a1804a1a6e02283688d2f02a434b4675808e0da2336c0130ce91636025802487cf116c1f34459878219b422c458580220092085c3c5021616142c6869b01fa1a7e05d80ec8d3716342cb8591830a04dc0be45858b02161400c85910049161634d817f0152161234dc10b0d361a761e285948b23042c1e2804302fe04242c8859581fe040c05ac0b501d9164602585808217042c2cb4589877a022a2c1c0a50d05042e34e815108c603a42c883c702fe010c052810b0b2a03c407985890b06049400c809b00711a7623180e90b2205f434581850b2a03c407985890b06006401285808d3706142cb469988a210a234bc13900f91a56026810e8d270ef4347469183b200a2347c05f011d1a3619d84a68d17010c0c046898166036a21bc0b301b90f7e1ef84368d0f0e6c1e9865b07651a1611782188d070ef4047465f8736197a1fac04702fd02fe05e80bf07250f861f0844687c710f41f1845907360f521eec44107ba0fd40c14681822e04a233fc0b7001919f6171867b880e114420b43b7872a0eda204c4430811103e22d840e88330b2c1ae81bf04310926171844108861062120c241008a092233cc00100120722073c0b501cd19de02880248ceb07740144673878210842218452816f02dc05c83928afb0b1c10f457b8af60a642be43f38782060c227845107e519c606a80cd001919be16783ce8cdb116c226435983c60d62335c395076a0c24334c43f083f114420f466786c2199616383ce8cc70abc0f1829e8cc30e541cd8331066e197e1da865d87a6196e21e865988b6116232bc3950cab0e7c1db465384a609540064203856a080a1d9c3950765194611882350aa5) (q (ReplayFast.packedGroup 6 0x1e2615a8788904f0e3c1c0814c904b1f0406380e301f909be1c9826f0259177e0dc85de9023030407647df858a20423ebc0370fbd1ede1ec84288f1f0d843c746f986ba1be22b4c2bf0ad11c2e16287d6843b0d7c3db421b843a0f3410d43d585c61c2c1ea482382120122410c01f0cf201e240fc011004d207600f81c890370cec1da481981da040240bc07b0299205617d81b306391ffe1d683308fdf07143f747b785fa032c18f4793875e1eda31bc0d50ffd187e08b87168ad30b541ff44638aea118c2b445ed8366094c13d455387561e4a2a5c5530aba0ad42a5455385660ae42a945e78bce18dc2f680f70c3d1b161de87f10e8115c62ba86c50ae1204e28282b30a0d14a615982b50a5120460368087013d1f5e04387d68e83095c3a0480f802a00a23eec11b0fb90446225811088c703a423180f30ae52036052808e8b07027405085830b0d201e0c9800c8d8b03a436247fb900e1ef63fd87bc9017112c01e4809811e026a374c3950dd1201e08b8740900b0b1412f8087100a1bfc1534805858a0a94043800c9007021415247ff8ce21fd43ff4801875a1fc41c9451982ea14623ffc06d02511ff60bc817509551fee1d787928ff30c7c1c782fb05fa04b43fbc06d00191fd608c811b00191fbe0d987ee8fe304743f84135826a0e4a3f9c28504fe0e4a3edc2570fb51fc608f800c8cbb0e6c32e43d187360f423f7c0750fd914660bc85188fdb1cd4096811900191fae03a812e8fd304bc096811702ad1f9e06881028fcb00dc10f47e1803e1f840e447e382f2144a3f0c117032d016e02d805d07251f7e16786dc8fbb023c04c47db858a0a8a3ecc1750e3d1f5e12f82a48fab0b2437347d3873619a214ec24d055a0a721adc0e303c20d6a3e8c2f506a91e5620f87948cc70d8c1e7429d853a11322acc157024d153e0aa818c855f153c15682af0a95153e2ac82b90a9d104e20986628f9f0eac1c9877985fe1de23e6c7a5001906be0d7827a8f970cfc33547c98016035a1f1c39b07c5138615984e08f8f008420247c584b20bfc3a9430b834e1094185472d84b21c5a218c72d086100ce03880330ee11f0e03a809a8f830bd41ab455785660aac2ab46f388a60bd437947bf80d209aa32ec65d076d103620684470de11ef612c86708f77041c260468583c21a123dcc22903e11ede12c83928f6b08940f8440f83c2067c10c429d881e0a723d9c07101aa04b23d8c10706e11d160de83208dff08a40f74555820e1c6a2a6c2f9064115162a68544849309241db45478006002c0e445458a8e0ad415585448a8f151c157855488bf0be422f43e1872a0e7417b86ff0e89099e1f082668ac70acc15685628a6b0acc15685348f5f0aac2ac47ad85ee0d5a311c3950c4507d60fa822088730ad421c47ab83c60a6a3adc75b07a51c6e38d86ac8f530cec1b7479786ba1e5a14fc07f053d0dd61ba83d283e7064c0f947a780fa0a1a3d2c3ad06020e4a1c1c38d0706036419a47a3803e072a359c3950d651d4e1d583928aa3154415a82b709151d1e15e84728aa3154415e84928cd319a439d454d855a0ae4159854c8def01443a944258e8e10920e1c325063e070c37b448d875a0532244c24b04c90f0601783c108060812243c4890f46121c15a848c8f470adc15e854689130ae415982bb0911013e027803a8e8f103413545fb87560caa2fcc2f50e8d17d62fc85f506da17ea3ccc0450f311e861d5833483eb07d411282228f3f02bc241407385960704039479d808e1e623cdc259001905de1d1817707a51e66076800b03e91bae1ce86eb0e651d1619d87448f2f06dc2ef479588660dba3c9c25b07251bf612d807b0df91bd637a826a87c70f8c1db4791836e0c8a3c7c1c30f1b034c191474985ea19ae1cd866a8e6f0b243a44711857a1cda2f8c3a30e21179e2f885e682cb05a40b24787817a1e1a36cc05f0db11e2e1de808b014a161a3c4c23305c51e1e09980de8f0b02cc06f46eb8dd60eda185c1a706151dee1a0877a8acf0d0419e83430acd1e0e1d682f906551e0626a877f8676134a3bec4d10ef70d0c27c4543834e0694265454186720d0419f85428a7f150419d853e8ef30c04006470d87361c323bbc1f903c91dd603282a1011d1dce05f80dc8ee30b3c050476f86321db608b812c8ed70b2c13d43dd855a093413143d187a2196c1db42ed87ba1ab2175c2ed05d60f3a3b4c38d04f51d9e14b82cb0ecb093c13d43e187c21ab23b1c38d07020a1a3b0c391070a0a1a362c6c50ae51c9e15687268e1b0ecc386843c8ebf101c13546ff86fa10f235ec2f9063d0cce1a9835105f20c8a197c33307020cba2f2c097012617922d3c24f05961bfa2cec2cd0d79166e2ce859b012a169a2cec097012616723aec35f079d1d6e0c183f708c11d661af80d10e06049a3abc35f06491d5617c83308ea7009400180da8e970b14050400f801e1d2a348c0150d210dae022836a8ea3064c0f6474f817e036a3a6c25903360e4a0f3c2c303ce0b623a5c04b004d1d2604e86e100b2023a3a3c453085a0d52209c42d08251d161ce83b28e87093c3a0c3af07251cfe00880288e7b069439dc2f5060d10a616482ee882b0f240c7429b85a60a6c1bd837708520d5214dc2d3082a0a6a39bc1710e6d1ce604e809b002e00f22efc2f90bbd1c1618f831d0042) (ReplayFast.packedGroup 6 0x1c2619f86868e0f05e432e46e388c20f4a36fc39b07a5027e167809e84ab093c3e7425384f6177412a8253019e03240064327864e1d0a36dc0a100361c4a214c707101a02721f5c0a507d610a410987248dab029404d46a18f4a04b201fc04d007d16de0b4862287d7011c214429f86c21c2204fc0370fae027c0f0829e82c302042db83eb02c119b61b0803702010c261ef830906e1196e1cf83b48c8b041c24d461f80e21fda30cc2d10be1176e068835f0bb5185e1ae8682831706040c545dd8bba04b230ac0750dda0e442ff4187830e0f3a2eec39104f516ce16883d08a8700dc1b0810284a301d439785fe84030ac441241b584a206d43b541ff871e0e141c583910e9e0cc20fcc0210da907be0fc836e8393072419f877c83931dec26a4199839a07241ae86bc829701942f941438d361e0a099c65304f503fe12f825d0019019600980b30cee1a243658437075a0194322814301fe0d1c194858f0252080439685b281ff1a240a18645002610dc1d680b30252015c00686db0e59019614981d90d96004c01280530cee1a240228437029604cc3368543075a02cc36d80ff03fe086c06384df03320194396800c83330eb41c9845f05e21f2c26d40ff8166066407681ef0f2e163c1b080fe8333066430f45438026009434d8013086e1a240a58133024a150c33683ad0655150e1c6883084030f1432d41ff83fe150c10085dc8c130da4195414b80261a843048689086e0eb408b86810296042c30b82ff0cda0caa100c2010c29185e3448437075a02cc2d983290c311826009802500a619dc30b836d0c111b6e1c386a106551a7e25481070991196e34f80fe8c8b04ec344441d883a161a31dc2150dc5186e15a87468c17097c03345bf814a1b6a0fcc1f906a905de32b865b02ed16ce008884682bb16cc05e40a98252046c305868102ba1914054807c82bb04bc3a5860b0dbe186c2df815d01ce18ea2dfc129023604bc340860b019e01f402180250b7d1d2e30585bf0d96028e04c874b01450c1e15c81a7084a0c1a0b1c0e302c5217e1a386bc90bb01ec033485b82ea05e4240483180ce1de2402c2d505dd0ffe14186df07fd1b961c2838b072220422dbc2ad0b6d1a760f486e4800f001c40241af859606ba231c69d08c51a3e1d588308147028c347437f86fe0e1c19883648f7b045c3de481b873a206a402c00110090c2e15c830a8e830ef43a0467f803a19fa107c20f0d25216616983d4845b0be4116832a818b036406245fd873217f23dfc19f0f7d200e161835d03d206c411042db85b6200a3fdc0d10fd110c6218836e8b63007c2d847738ee605323f2c1530ce5104e0f1841306a91f3608b87fa85bf05d435982df07c5153e1eb854e8f5f06dc41e461182d2059c23e40a78112023405382a28a8707fc30841a18a86068426d47a58006001c03c41a3800e002c2a381c3039906860d18543034213423cdc07100da1de23a2c01f0289150e2a181a28e0703943d6405d80ba1e6a1f6c35707da057a352c1170c73187c3e646258dde03441f8456781a21fb2027c017009d00ee00b803a84f30f3413c87030259134e2698339067a1342269c4d3068213da29fc5670a7d1886003800101ad17ce00980288bdf1bbc19045e984660dba2f1c7f50259174e2f18320860f069c18341c183821daa2e8c2f9068e1d122b1c3cb044503ce08b81270df6033c03d800c81e303cc2f985e901e217ba20ec22d02150bce19c82f306de107418342798366071413c87ec8abb046c0368700878305c41e043f186be0c8a1f2c0e5022a05e40b4815e853b033c03b812c8533158c3d7855c83cb0e6414e40f586c21f92041c1fb0532020c1f283f103c903ce079863901ea1892079c0f701e618822a0c3cb014114fe2a0853e817b02f42e8428581661c6205ec0bd0ba5091e12186a5048e0d84373413580fa09fc14281348d4b090c16382468bab01543524383823a0e0c3d240bd8baa02f406d4719832e1c6205ec0b3017a04b22eac13b0ba9215e1a3885586be0cca27ec17502f213f2105c20b0d25200e162880290a70e3c09181210232046c0ce802300191d4e15982b708e11c1638280b1015e11aa382c4c3015a11ca301c051005517e638281c68bcb093c3a945b7849a01ac13245b381ea03cc30145a3872e17e22d0c3610cdd02562f280948b3f16842d9859f01e2168a2d9c0f301ea16ca2d8c277039916862d085b101ee16da0e1c35d038521461ae831c8ed30b2c0df87690df11bfe15e83fa8dcb002412e86e50dfe0a8a3c6c35f038a1e32427c101109b013401d484b8cee0642424c3ad029d0c260828308908f016c006484586be034435e484386be0c7a420c3c501fa15c241fc0190e0d20f61ae83248bff0b3413d45d987320aec1fd40958bb202542ff483b907213e419c84fa90730cfc19d84f681c3038406e813d017d20de06080ea906b0f640c740478086011c1214161822a058237fc0a70111076e02981da817702ec06d442183ae10820cdc19b054e0a94190819383261bfa3bbc36f0eee1f42419c2bb0c4520c617f8330905f01d434042298db20a1a0cdc38d054a0a9c0cd86fe83db08a40f6482d8676197a3cac7950e5520ae0bd818a90530544340482582d60fea211c1510ce50c2617a8423085a209418446f3872e1bca33dc67b04c5))) (q (q (ReplayFast.packedGroup 6 0xf241e680cd0ca604cc3be8125033a01940f587231096077a15ac1b5027a0cdc1d881570bb605dc0b3867e847b0efc37a41b58a9208f40da409f833e027a11ec3b110760cfc278817707560cfc09e816b08ea0f4427686190c3508ae244839283e3059c0b5848282ef00f4147813d02ee0cec25c813d056a05dc11e803d0f2e146c19b8845072a113421384b5095e125c21c80af05a211a407283ab0c360d64259406585f21ed40f8806504560cba15ac23d007a06e40bb813d01ce12d40578468847b05dc0dac33f027a12da0bbc48f02ee08f419f803d0b6601d432a84f105560ad427681b509b516ce2478655047a0cfc27882b708e9123e01e829502ef05dc11e833f0caa139419f82b309e105de11e8655067e00f427282bb057211d426d823f02ee16cc262423d891e08f22ffc0430e7108f601e823d0f2e152441c86548a3f036c23b423d867600f42a484f3073e147c31181b9056e08f4073c0750c2a17fc06a80e68d1f0b5430d4549851e00f228fc8750c45123e145803c891703542e84165822a05920ddc48b0a92123a0d5c1bb03561fd228ec2b90a21146e28d851d0572147a28dc2b50566146a30dc2db04ae1c2c3d345fb824e04bc03887f48b8f187c09645c38c3e1fd409445b789020aec28944dd8c36136415b846e89170aec15c848a83230464350414383220aec0a1447787561d521a1c82f0ea6138a01ec03d0efd06fe23b82bd09b900f609e83b1066e0d0c01e88450e59039e0668652807b06fc01e8343027a0ec4396807505f204f412785ff0d221fbc32e80e70bc906fe19b803d068604f41d8872d037e1d2c1a185c30caa16da2e1c49b02e211b22dbc343106112b61b0845483a70af435941bf85f206fa0b6c5c303a6171a01ec3370ef2211401e8343099900f63bc82f9068600f4363875f097a04f42db849b095a132c15c816c8b6f0ec409e83370ae6055c31b403d86861de417c813d066e1b1c3af80d50b6e0b2434781250be61b8407386e706ba17ec34d803c8d1f04f419b86370d121a3a2dbc4ad073e126c26782b30b6d1d7e1a18779027a0cdc2a686bd033e0d7425684cb03fe0e7c15c83b7025a1d7c21f46c7827a0d0c24d84ad08da0e7c3634831827a12b2417c2bb056611ca3c9c16b02d2119a3bcc3b103911b1e0b88832865b1de4196465d866e07fa309c35f01a20c922b9c1b110a111c608080fd009a00ea206c05b00f1006600c801d0141091600686ef0f2508b60d98244837f06fc428413d827a0a24116423d867611da116c22d0efe0a3c09e422d847a1b1c09e83b1078a08b419b82f90f9a20c211ec6c7027a08b436383370d7a0be442288650f9a039e07385730686039424d422d866e184c3c1823d06d1075635e83cd079208b4177419189ae0af42384143857211ba09ec6c702861dfc0ea81b910c2034406a80cd0ca604f40a88125026617fc1548870827b050c3bf86c703aa06e4430813d0cee20bc382833710d206441e4881483ab0754206814310ea21da206c6c703aa04f40a5814310f61dfa0eac143027a1dfc36381d5037a108c365802500a221d432e840d0fcf0d7c3f3413d82861dfc145813c90c30cdc19085d30d930bec430413d8d9204f40a1877f0d8e21e443548778d8e03440a8887690d703540668117075e21ac0a7487b81aa033408b83af029a21ae03d8863078a21aa364c6c910f305cc32e46c98d8e050c3bf81d5037a04f421188750d9221de206865c8d93045c19b835f043a210c380886b0702015c0a7440d8d92098e0b486b283ab1b1c0a18423066e21d419083250ba60bec17e835f0c3e21c209ec143086e050c43a877f0d8e0cdc339813d0f0e07540cf81bd035a0544131821d01b9098e19b86b30c2204b43fc861f078a02fc1258867081a098a0eac143066e1dfc0ea81de90e3184435941d5828610dc0a1877f0d8e0cdc0ea887090eb0cec439c4f30566139a438c32110170bf406e477f86861dfa33fc1690931050e36381430cfe184e17c83ad066e1d5406c80650c2608b437e406580ca0c8233fc3370d8e211436382f907620cdc08b82970bca0f141e3831d10ca19fc40a81bf10d204342c3880b08c520c617c83ad063e153421183c506ba1f843f4424585f207144184143866e1b1c43983b110e21e5c0a1824490e7089c3c147238e460642438c2f9066e0904428886f837e0a5a433c169093d159e3be85668cff00040e28867066e205418e838d070e0e0433f486d866e21123afc0690ebd21ae19b86130dde0c7241cc83905660ad426b48399072138a434c423105201bc3384867866e0c9418f81c50ddd21962f9880f0649218e33882fb0f99218617e877c8c2305ac3084549857a15222d9c5b30f6d211e12782868e730b14042873885b7095c16d483985660ae426c48318ca62002032c06503bd1df603b877c84930e6c15582d3049119fe33f827a8d8f0cfc1d881c9051e1b1a3bec06f00191b1e36384f08c1703643ff4087810e182a363c77d022e20e405884c502a220a441780690f360e6c272874109da0b4c39384070d8d0f4616983d08fef03fc352477d89e211d415b877b872a209421f86f082f705ec024476b82de176212cc2590f9d1d2e23682bd09951c4611987108e8f00dc167809c8e5b1cb426a472f81ca1f02396c1c90cbe12b2337c3db0cdd) (ReplayFast.packedGroup 6 0x1a4c172881902360e3c1c28391021e010c09a828680470e3c19183f100460f3438986d305de20143dc83c080470fc401f8022807307b40aa8123007207ec0aa801b031207b4091803910420a5c1a883330756215c17c83cd0da60e4c13e82ee807311441a8401b82aa006c0928039008215ac2bf803d0f1615bc04984788083010400d812502aa037c2d381fb8c2e0a5a06fc039003605540a881c90d1216d201cc01b02a207b406a80d101be0f0c0c784630d1600e2078c1c90afd037e00d81ed019a035409080de8083006c078828907b204840aa818f0462035406680d10082118c099825904f207ec34b867902c305b40b041fb80360484078823101a203540208463019a04cc12c827902aa04941ec818f02c205cc144816d06360c4c33c85f90dae02340fd427981e20f640c781510a0107ee0fd80958efe025423c41fb8b9617342f081fb0a21096600d81210462035406680d10082118c06fc13301bd08c60f6815501e2072428f40f182aa03c414b413385f205c2078c133003604840aa823101aa0344020846308a203c40b04231826605540a881c9048208c439641a583da0354066830f034904ce0aa8297003607b406a8319061e0334092812102aa04cc1e385e506a107b60aa8352834b0d440b8c55304b200320b0c4d50efe05c2078c155048208c43bf84f501d702bc23c40df82aa0d4200dc27901e2006c30b8477032203b4420401b81e209e40a881a501be0a2409685d303220e2c1c2838f003610d4075828907b2063c0b985bf0ad2167c0b040df81e2069413c81510512064441083250a9a0c841af80df071a0e0417d828910420f640c786b902aa0a1c17382d503da05b40b8853182aa1dfc289c1e30c650696078815504f20d4417c8289032205441ec818f01b61a8c3d041618942127c23384970f260582078c27907b205540a88353039215fc29886830cce0a240c8872d01d60a240d280f1042e144a28fc2890a3d14c613c828902aa14861a981c90a3f071c0d085c484f3055413c851f08ee0a5a0d7c12d035e0a5a28fc15503920d4c2e4451d80120732289c21302d909e60aa8513052e1474128c27904a114760aa81510e5a13661208353039208c211ac2410463173411a823109b1144e289815502a20f2412082970d821cd403b83330bde13b2289c151031e144c345803a8a27055414b80770e6a093c360812302a2118c3e783510a2609042764181884606021f5c0ab07d5145e19085d305fa0bec30f45158a7608cc29e449b859a0b3c0e342bd807a13520b8c4cb0936135423682bd02e21ba2289c5d300ee17ba240c7f50901144634384de89db05b4396440d803e10320d2c4a508ce069424f422b8f92073200dc3f106be006c373421580d2048c115401b9032006c10a884d09da1aba280c04703010ed63c983b482db05b42e4412f803e008409744ff84ee04b225bc73f0be6203c2ee44af8e7e17cc097449386ba1152240c77d0251078e26f81e309dd109619e84fa834b0aec03581a5084a1cf221cc01f0b62002403c433b8eb2034419d812e81530904054440f877a0b143ae43dd883e1a6439d840f0fa10f4627f82b30a01027e39383dd00d2027a183c0d106c204b4183838f0d7d0c1e068812d0bc60e3c3c742b1868e147a032c0650aae0ab42b042518bda17740e287ec83f30d74199883c83eb03440dc83d0836b09440fc41b383661c1c01e81b50e0e12aa0dac555092d06ce1d88157060e06d406887fb03661d620dac03d03ea1ab421f83070e0e0ec40ab816709021ba4356843f072a12dc23482f50cd61bfc15880c7095e12cc093843903691206258876b08d107d618387070762055c01e839509021ab421f841f0926049c0fa86e90dfe08042888515087206d42db4493818e03443958516860f00f40bb87070762055c01e86ad060e10fc28b840704a21fec3ac835b0a2601a40cf81b10a3a09aa183c2f50762055c356866b087e031c20f86990fd21fac39d80690a26067c18384928a0f02bc283445185f217920d9c127003e1fd40d984508a3717cc39f87e88a0b03342ac425184a206cc1ad450383661fd20fcc7eb00ea07e412844ed8dca03f2249c3590a21123e28287030a6112260b4850289070d7c18f838f0f661fe223bc6f90d921da21e8c7350c4a0fc41c7829c843b0d7c40a821d064a07142b3433f867e02b43cf853686fb0e241be41b5872206d20e1c3d1038511363f780e6814b0d1c23b408b814a022a21cc2c30d39001e0048006884f0f1c2c143d185f615ca1e0c39110a50e7e15e83c086fb0e343de41a38006068a1adc6370bf50d66336835b0fad0cfe24180b109250cee00f8450856b059c0b4850483eb05ac2404005800a00d400f81f4835f0e4409181ae84c31ab41848444847b0e4c0cb8271103907ae1ca82f50cd209841be41ab8c2a06ac37641df877a095c3e741af835e06d20e0c521056614920dac1190efa07043fa417782ea1a1a032c5570ab500f601e8177036a01940ef835f066e034418f8325071e067c0dc870100d204f419d84b909ce0e7c11e41df836a21b4032c17700ca05a43464065807a0a3c09e803d036a197415a8177077e0cdc0328867033a195c21f840703be03342a687bf0259077e0da813d066e147a0cec169092d0196245879705f20cdc0dc85df10c2)) (q (ReplayFast.packedGroup 6 0xf40c9811b070a04842ff807d0d1e1d8441c86e905a217c40ce4121836600641478120832700f403b81b3025a01a400c844d051e0e6c1d9843f07d206fc22283df0d32101c41c81930dd209940b4837b03de1272104c4b307ca128207cc6ad087a196422283df087e1a6407c848e837f12c41f2849e832720e4135819309cd050e13384c1093e05d43dd82ec80ef01dc0a18423007a1844356843f02ee13042ec846a80ef050c08b81bf00ee0eb417c8323078a09ba03bc1bf0762050c03b842308ee00f430882090dd101de08b812d00ee01bc3778210837f050c0dc880f08ee108c08b83b1037e0eb417c8111041d06fe0dc803d0d5a10f432c843f0d32050c211861108ee0ec4086835106ca1ba40df82f70e3e0d5c31386cf0c8108461a88320841f08f43f441118b0e04442b84143876200f40a18477036600643cb81af070e185c3c983430dd1050e0d98185028508363c986b2841705e422c4209852a13720a1c39b007a050c1da41fb88b60a8407a41f389460acc24f41a5832e06920f6c35f0f4a07560768470838b0d7417c840d064506be1ae81af063d00be23c84df005e12a20d7c79106a1069605b86d08233046428241218a8a00f409084a7097205a432d41218242125c24f84a1022a09341f041938242127a0c2c28b003105c606881f506a208720b0c347108905561a381fe826b0394379413382ae0cea091c29d024e0324240412182d2206a087c07704a9042e1cb84428213048c11e40ff82ba180203cc01700f1039e05880e681fb0dbc34286ea81f31ec43ec850a81e308bc1ee40e7815a11fa02ac05501ce02c424a40e780aa121206fc2770871026e0b4809a81b7071428140b981fe0a9204dc1670a1102560b384888127213c07e408d82ea1f8a043c6510a29015605780ad0a71006600c805507b212bc0158151008601443944073871617cc39f812c80ab01cc02a4083902203ea039c151003200ac02180510e5200640aa83cb096e0a5a02ac4af0031011e2fd80c9019e170a020c35301e100fe1b285ce80730c641a740198b7a006400dc1510b0e1a8c0854019803605540a8801900720f6414486830c2e199c1a9872d007e1b4c3db828102da085c0208770807f006401c86170d06006c144803f0422085c3db8771050201060918744807f055400c801b0072185c1a9868302a200fc370821309d900fe00d801900721a0c41a83d907d6055430b835302a201b427682e7042608243ed808f0e4900e600c801b02aa00e443780468073006c00c8155007e0a5c3608083049e01cc387858f02aa07241a985b48033006c01c81890082006402a8679010e0b243ae86d30f6e09f414082d705aa024c4044087803600e40c480410032023402ac44d06361ac200cc155003600e40208151010e1b4c02a87b705921f5413e828105ae024c370809b0e26006404a409380da01c409186ef0725021e0688855090501560aa801b0082011e0738296808300e400d80410936071c34980750db5010601c801b007e1f5402086e101f21a52020c155003600e401f83530faa0544038871300820424396816d0592090c112804705b21cda020c3630fa900fe00d8023011900e600d8151008200e402a82c907b220d43ea875d07d60c6c01f8095013500fe1448547106a19e416480710246201c35786d7050200fc3db40558072010400d815502a20154090812501aa0334068831906360c4c0b88785052e1fcc1668815001a021c05083e7008a1d4404987810b59024e11a803d0a250156020801b02aa113414b40398082006c0a8805501260b241ec88350faa026c3ae86d5012a048401c83110f6e09f41408392812b04b41c2868f00c5024e00d804101ce02360aa829680ab006c02080e702aa01b40388125024617bc377862506460d441e687cf052e015413e87b680ab006c41a812300da01c40aa835103be00fa020c15102aa1cb402081c705121362026c1ff0f0d01060aa801b0046148201fc06d00e210a201cc125107e1b82011c24f0b39006e00d81850b0e006c0aa8039007e013402a8023083207ea011c039003606240aa8041007e008c0aa808d0242008431080d70456095405c853f0fe616b2046c01b007200fc02680230312055404182c705de072414185ac81071b040d74055841a082a026c211041d00fe01c801b0312055401f861709260a5a020c66706c2115414b40398046010401c804d00aa1c04068838f1085015601c804d0082008c00d815502a210d402a81210d120354066831b02661a4c1398679052e0afc2da808d0129015601c804d0082008c00d818902aa05443698251025a064414b8385071e036c0ea831f079a0bbc4028283032614c42d6404d84ee208201cc0410046184c00d8023008200e4066812101aa04cc0aa86d302c100e6011804102aa153401c81608083006c01f81c7051209cc1208189079e054413b802302aa01340e480f90b5a1b6414183ff0c9e07cc020404d807e071c00d82730312198a020c5cd0b4a16bc2cd80830b9500fe011803f02aa0544276403f8036015401181550072091c0e482270b9d00e6369801a8047055401181210349008e0aa81ed007209440fd81ed00720944096801b0312055414b8023062a1a4c01f804d0c7500fe0aa801b03da00e4128812d0232062414b8023062a) (ReplayFast.packedGroup 6 0xd0c41c81f30226023c1df8115038200f41cd83b3087e0fa4354807f0e8d023e0f9883900e206ac0e2407180e202d407a80f1023610f432c808f0a960e6c0ba83d282371ab42a540f180e202d41b0834301e201c405a811b02e20ef41b0866f0685046e03880b5077e0d0c07a81198d5a05d421f844907d20fdc3a38183020a01fc0b18730822b157c159856481eb0d0c01e854b06c203c614c83bd0cdd02d603880b5102605d407881f107a103c609881b2816b1434159850e80e307cc0e283431072018c03880b50566139205ac06309e101c61a18839055202d43fe80f5006e1f7c1b083bf0746045403880f101ee0cdc19c80e310e619b41d280cf0d120cb207ac343107202d405dc4b1056612d205ac0370fbe0ef41d487e5022e054c0648719008e07a43eb408f8a52064c295407181ea150c05a873080c71c3c3a3805900c61684207880d0b0d018e08c807107861c3c3a38059006e023c05d81b110061f5c3a6879d00c5023e387874700b2044c2a1808f0a861d1c03883c3022607ec40840718e1e1d1c02c811b03860ee4038408f8d76023a08dc1190e1e1d1c02c8037017606c440187d70f3a023a08cc70f0e8e016408980370cda1cc405d86bb1006023a089c13300e20d2400c4071806e0d7c06883070aba1f9c336811b064601c40db81b10032003422d81130232087c362879883ff0b3403a825283bb0aac42c41cd8526006207fc26d039902f605e80fe82bf1bbc42840f782be0fbc230837507d9034e00c83da8197034400b40bb81a6032c00640a38032055a04bc1750991005632180150c1a04ec316404d8d96063c1e48562802b190c108804d024a055c2c28053002a063c1e486cb02060f2c348822301f212a42f380bb0c3a17ac07b8628809b190c1088157002a00640ed81dd012e052c026812c812f18a4317836d0c61005632182110d56055c33b812d00a2009400a86f70032076c0ee85d303fe181441d81dd0d96183c2fb86490506028c04b828f0c960b84239421184220a4c0fac5f303e90846148854f0e09083e29182b30a4d05860b080188413006425e404b80a6012c10d41f58e7e1b2c01581f5025a010c16287dc8403000428e41f786ba19920fac6cb014107c609e868683df0ddc33d40c58d02007406680c50f9907b60688672806b00d440c40c5871a0e1c17d83af0fe203140064049905601242ca41bf85a619f439341ab877a0b0c14f411f875e06fa087c11f035501be037810e83bf05ac23c41d789ea0acc27441c5838a138c15684ea838b0aac2704049806201220aec4c10566130a05ec0bd02ba03dc303414184fe05020dfc11f102d06ee0d487d68183030404941718a6a05c20d7c3bd0fed06ae12d885c833b10dc0a64193857214ba0bbc159036505c629682ab0a5d056601e817102b203e20b8c155059e05c2078c3d3086203c422e41718d5a1a1c0b9817081eb19d42ea86c301e905c621f841f0e76067c22283df0d321f441b7837103c208bc0828415043105560d9803d02aa05c4356844506c20c220b8c6ad087e05540fb839702e200640e882010d5a10fc1cb8177056e20920bbc39b0cd21ab422283df087e1a641b7877707f208da0b8c6ad087e0fa40b883e508d105c632f847a82ab00f40aa8159818e1d220aac159002e055407c8171007a07c4374415982aa005c0dd803d02b21ba40b7847482e30a242a8415981f2005c262815582aa11bc0aa80f9015a12fa0aac155027a1ab421f84450d320f7c3e982f503dd055607c81b281730b1405c4143822e197204ac301012904ce06884828243059c16f411d813a028402c880c81f300f400c80f9024206ac06d86ad087e10f432c8699073620e408e412181f2006406d828b0d5a10f432c843f0d320e6c243811d8dd204461e981590f8101b6004806d0bc503e601e8423002e136c06d86ad088a0f7c00b85e90cbe149206dc28f0031031603d8772812b0474062407d868e153203bc051020500ee1af8102802f01dc00b848302360fc401d81d7003100ee03b81b3022e19cc00b87b302360fc41d88483089a00ec03e8347075a1abc2c38173026e198203ec077002e06cc339811b07e21084241403b822e1ecc08d855d059e00dc2a181af084e027422d81130d4a03d40218774802f00f403b803b06be0fc41c68381071e04b417e8819002e189402b870d05a20a1a01dc077007600640fa819106be06f40db80ed012500ee1d880770fd2007c01d838f07020be437782fd02e2015c0d980dd03da053c22580ed0226163201dc3b100ee1fa4421807d068e1cfc04a847701b609c40d9845f0b0e1624225803b08c502563f4873f0266064441083ad038a03b42c4858c80fb01dc42183b103ae0d4203bc077089a00f403e82f9012a045c2118673075a04b407c8323078a0d74356843f080e04440908214822313042aa849e81f3067c03b8095022e04b4034807d0846113401e80f90496117c1e2885f0e7e044207cc267056a050a04ac07d00ee113401e81b300320554096806900da055424586ad087e0fa420381bf0e4e077c104407d876201dc226803d00fa045c211812d00d2025408d81ae812b03e409086ad088a0f7c21f8699080e09ac13286e906f607bc04a4121857205dc25f407d80ee0ec408d81af00f9046e1c782fb05fa171a03ec077089a)))) (q (q (ReplayFast.packedGroup 6 0x203c2d6407f804201ec0a9880f022e01fc04280410289021603f807b000600840a980d706a6017a03fc07b06260c643ff81370b0e0c4c3e6407b822e01ec246812701b20eb44078577022e0a1403f8067040101fe08b822d00a101ee08b8127022e10dc1d7814c80ef04f42124071853a194a037c37f0b01014600481230c41011608b807f0282067200ec01d030a011200ec04507620074028813d00a610fc20f82cd00ea1fa4063830d033e1d92028c01d008a03bc1d881570369007600e846b003a0484239404582ee05a409e80490dd100760488155003a031c04884230e0900760488155027a1d22002c2cd000a1f0a005c82300e1001603a828b0032000c14582cd051a055c36c80a1001e16a2001c28b000a000c047828d022e0ebc127801d0016069200ec1ff0032045c0478003000a0a3400582890e860bc4063806e801714fc1a785f30afd001600180cf022e00141d7801d095a0144022807b029e0d84165811f030e002a028c005022e095200ec24f022e001438b83af0006023c0e58051003a09ea037c0550f960cfa028c24f022e001438b8003075e0074002811705820b340228255075e01ec087808b029d011612783af011e000c00281170e2e1d0c00e828d0652052c094813b039216b200ec0b7003a0494240400b851a0142002c003011e0a3400280030be615dc0058387075e009e1b48334800b0e1c1d780450d9a15dc002800b826e161a002c3530661000e1458117025a023c1468117075e093c00183c506c21d0c00280bf00160d2c18181970512090439f80268017000c08b83c500dd00160018361078a023c08b824f000a1c5c3d182890482002c197869b103e009e0b6804a8017023c1468352800b023c146853f06961cfc01f4003822e0a741d7824f000a002c00180bf0ef9000e00183af022e053c0028743104e211c13a80ab030e05fa005c117000a1d0c001827705120a341d7884704ea0b440058827029e05cc0c381ff0109002e00281170e860bfc00580dc800b009c047828d0081000e13b808f051a024c0ff8077077a0f1c04c8003000a075204cc387004e15dc2bf813b0ffe14fa03bc1ff05120a341d7824f00ee034c256407780ee0752049c28d0665023e08b8701022e023c3648742811f0a2c1c3878d005215dc2c381390ad901de00180c0804f003c03b8026810b0f8c02a407f8fe61bea03ec3190e3901e6073850708f901c6064810280cf031417c87cc80cb065407f406183a2134a02fc3010c15012e02f84d500c2132c00c84bd009611b40b781d28097135401e8019036601940638053087e107c39584d10196012a032c06109aa00f400b84d1073619a40cf86150341018600c84d500c20af4025c04b0e35018625e806708da05bc03284cf09aa032c03084d080cf1354033836100c61344042817680cf1354025803d0e35019616e84bd0162133a030c01909aa0c140e486e90512133415d846d097a1ab422483f70232012c35a405f8522133c058820880a704f43564013880e1044009405185120f6a026c3610a8601e4081404b8c8a12f201dc345108900be0a983a9022e203c2bb812f028900b617a810a804b00643f44013849a027a008c0110b79001e00b8293000e0a3c27a8517002e03aa003c2930f5e005c01284fb05ee004c25484df033e06f40dc81ad09d20e64016800708f20e7c0f086d70e2213d2003c257002e001c16286ef03361b1403f8165097500b626f82b9033e0bdc277803b03c60934209802d005e1ccc03f842b081209a40348098804b0a4c3d7801709be0eac03e85d110be0be405281ad078a009412b84ef0f560a3c27a402590021d3a009c2930f5e005c3ab884306be067c0de81b9035a0be427d8013004a04cc049403b89be078c0e78354804b00b407184df09d21eb415c842f0806081410381e103c608cc36b84f480270d7c42182f9002e13ec3ab803b0202041407184df0f5a1a64219837304661c5427a401183b200940098293064201f41c68387071e0e0417e804b0fd2055c0088585048a01ec070844b029d012e00983250792012c2c285d28097010c0288181031d0096009862b03b20c8403e880a8027012c00980250dde01340af814b014a01141b38053008619dc149828f00be18d426f823309e9017e18e83c9078a218c39481b2809b012c0d68670809707640a5804b023e02940098293004a19dc021875906d6062c0d9869f0c7d012e004814b014a004c14981db05160a3c36580250cee0124022804d0506015c02f80610e020264390804b06ce019a026c28f0516052c052829300260094022836700ca012433b86cb03b6034409281510d16063c026854100cf083401785f480cb004c12d80090296055c09283af0fe2019c35b814e8093012403283bf02ba041c0ba80e501ee0de43ad40659072023c03281c50686054408b86810f361d02032c06502b202d403881c0816b023c3cb8018811f0194047882d10e5023e05d8065027a0124439839d076610fc34c870280e301240bc80650dbe11741f483e480cb07340eb4049868601c441c808f03e6044c1b080b500920a640328085827a0982024c83903ce0d0c03881f3107202d40a883610e8e01240428822816b023c03883bf016a056410783a302f203c403f86a907de1b8a078c34310721d1c0f940b580e2) (q (ReplayFast.packedGroup 6 0xd4c028810d014618f2029c28d0516008c051828b051a01d414485a700a602a203ac28d030a01d4144805480fb0e6400b404f85a2013a025c341009501ee152846480f30a9c232407783d21192038c25d08c901be12f846480db0b14232406584ae1192031c3bd08c9018615681be80bf058402d405d80be0a2402e405f808a0aec00b405d80920a2c00c80548007000c27c40558006015202dc00309f5015e00181de80a7000c043405180061a7a026c0030a31011600184788083000c27a403f8006137a01ec003095100ce00184c8803f000c25d4017800613a2009c347000d002e15880b30149000e020804505ba000c0248051002e11d4272839b076e10fc00f805302ce05a426284a500261194019800a803f000c26d804507360edc223841b088a0f7c31182330f1204840b487a904920b4426284a509ee119407c80c907561c2c12b80cf01720a1c0d786d8802f015c065805302d200f424e86f1088e106c22283df002e0334026801f008a08cc3c487a904920b4401f84650e1606bc158403d8de211141ef80cb003e0d741678797036e129c01e80fc80af032c02282dd00920832029c04505ba01243594051808a0b74024877a808b007c001804509e2032c251828b0092098a026c0d5002d000e0bb805100060132028c17700a2014c21e8659087e1a6422083950736015c088843a80af04f4029843f073610f432c869903d60f4c0ad87c080a3014402b84d680a3016c029843f083e04f402881670981016e029843f0d32107c09e839507f61cec0fe87d080af05dc00f828b009a014c21f8699083e04f417a873b0e56067c0638359032203b41b088190846115c2c640138556004a026c04d02b2014c21f841f027a014639580c70845013e1518464809b01340bb8053087e1a64397404d893205d43844045851e007a020c28b003d00fe06584a68037006c01f86cb0af100fe1e383c51032166404e401b803619dc1e383bd0786063c365811c8037006c2bb402181920642005c03700320d8401082db03ce1f7c005800c80730b0c232402f85260072013c0c70615009619e804a80470a2c00e4021858a0d8401b81e90352088200fc019003a06ca008c34700210076025802102a6009c00e807706a200fa00ec021004a007402082e7024a054c00f8023047600bc022836900720cba022c3ad0c11008e1d680230042009400e804105d60064092806902a6045c022839304de092c3e28741009a0d4c00b835f01d20abc04d80950c3e17f424880ad0a6501360208023004a0eb40108125003a0bac02286a70655011600c845b06020bfc17c836301da187c02780fa808300840128125004e054c00f816d00320d4c199801706be1a7c08685b8804b009c011801d0042007c08b8045004a0bac0b6844f05f21fcc2d54025808a0084012802702a6007c0268353003e0074013804500420ebc0b682e70d4e0102026c31702da1a9c3c14045803e00840a9801d004a009c011804506a205b417386fd10c50116010802702a60d3c03b803e80830cbc195803982761d8a012c02102a60092013c02102a6006428d402380e615e200ec02102a6007c00c802707120f1c14b8023000609ec092801c804f00840a9801f022e006414b802300061d0c013801c805f07e41a9401d80aa005c00e402780320a5c01185f3024a1d9c120816d061e0072010c5bd0be619ca00fc027022e203c02283ad003e0be4010813902761d542c3831908be065c017823d04e21034031861f01d20252017c01f008a0eb4013880f004204ec3b7875480430be41d681170aee117c3408117032e09c41ad840c803f01141d6880f004e045c0178021007215dc095801f00ae1d141388638807300e40174021804200e60a98352804300841d6880f022e15dc0cb807d064e01441c1800c805f01140138117101e017c01783ad0082065c026813b0ffe16c401c806d00061c7201cc38d022e00e2026c5b1025100be146802e808b045c026812d022e01141a6880f00c215fc013805b027e1c7402e80c900e2069202ec021069a203c030857f00c9016e340804d808a0d3440780610afe009c08b805b028e013202dc80f004e016c09c85bc80b7045c0a48027008a0d3440780610afe045c09f804d832e16c2022c80f009a009c02d8045027601bc09c811700321fcc189801706ca025c3234045803207b4086880f009a15dc02d80770c7a1a7c00b8313075e011202dc1530b7901361a883190fc900e63e3812c804f01ec0a9804d06a2013401c807b02a6045c00c83ad0fd2009c42480d90652007c08b83530b0e016c122402782a600641d6813706a60fd417c8026803b015403c801d067d013601c880f022e01741d6804d0afe065c096801f04ee0662036c197003221143f4877d0e89013602e803900f6054c00c807f108a1fa406f815300321fa400f8845075a045c376806d0f3605140e387ff0b0e1644026407f827a01741d6803900f6054c407801900fe0724086869f0d7a0be42ba835d0211017601c811709fe00e403d8153101e01dc2bf81a3022e04b40a983af052e045c00f805d050e0ba43a281f70fc101fe3b68039875e01ec0a9880f022e01fc01c80850626023c09b808b06fa0212047c07f022e10dc0a7408b80de0e4a042c07f00f6054c042406580ca1012042c53f0072) (ReplayFast.packedGroup 4 0x134119801b04d60184057840b080e01940228401082e01b4101878903c2013a00dc017001200fc0d3823305e6016c006801f009a05e41d5801f074601ac02281dd00ee019403682d100b1003600b8009007e005421180d1000620a40348026801301f401981e1003600840238039006a00b4006800900e20152006c00d0bc601bc028402d8036011c01c803303c2017406380d1000600c41fe819f005900c60688003018e014c018801500360084023806300ba006411782390f2a20ec0228143006e007c0a8817b0f8a03ca029c047007200cc0f0801b004201741b088190dba031c068819f000600b602b802c806b0d840678034808f00cc0f0801b06c2005400c80470b1608fc3c5841d0af61b2c2be40478036011400b808102d6010416981e48067006c02e8015006605ac22985a3085a000c399805e806f05ac0bc80748067011400dc361002a006406d801b0b4200dc1678033008e014c0d487d703c20a6c020407785c607bc1ea405380ee06ea019c01b030e06242a0812500a500560198015003a02c4011404d807e0ae400b401582fa01340ab80150b7501d61d1845880b308a403d4055814e01e2029c4150205014602c807880470a3c0204005851a014c001828b0096061414682890046001402a402380a60a2c14680230032))) (q (q (ReplayFast.packedGroup 3 0x42dd400f803205f2006c00302e600341eb818c801b1ff4005c02f0005002614880028003000c007801d003205f42f981f50e7e00a401580730c0600141d38001008602240968391010620dc00485d70bce119a004c08d10b613f403580bc800f0a4c001c0050012001c0058011001a000a008c01502a2108c00c801106ca165c033400b802a006400b805b0036000c005801280370024003800d801a00f200bc3a10012001c01e8017003e05a41cc820a801b05a409a4009802a036c0244007802a0064004803f001a007c1d1801b0006034406d800700820cdc11981790861006e00a80190046005c004803f034e) (ReplayFast.packedGroup 2 0x4400980150162128a00ac1070b260fca009c0050042004c00a80c30035003600b800c800700ec001401180221ff2011c0110989008600884c0803f00440be401d8022043200dc0110985006600884c6802f0eec001401580221262009c01109550036001802f001900460e68002801b000c149800f001a)) (q (ReplayFast.packedGroup 1 0x4004800f000600442e0804b09e202c4011400f8016001c004800f003e00441b2864c801f009400c80b109e50016002800b003a001c00780090092) (ReplayFast.packedGroup 0 0x1a0014005801f000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14035 : (runProg 6 (evenMask 217) (s14035,get4 s14035 0) p14035).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [19] [2, 4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4157 := (m.poolC true [19, 44] [2] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h3 h16 h20 h28 h63 h64 h76 h80 h84 h87 h90 h93 h94 h99 h107 h108 h117 h120 h127
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u5 := (R u7 (R u3 Z307 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u39 := (R u7 (R u3 Z313 3) 7)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u69 := (R (R (R u3 Z3902 3) u20 20) u84 84)
  have u12 := (R (R (R (R u3 Z3977 3) u20 20) u76 76) u84 84)
  have u29 := (R (R (R (R u3 Z4133 3) u20 20) u84 84) u93 93)
  have u53 := (R (R (R (R u3 Z4173 3) u20 20) u84 84) u117 117)
  have u56 := (R (R (R (R u3 Z4177 3) u20 20) u84 84) u120 120)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u54 := (R u62 (R u56 (R u53 Z2774 53) 56) 62)
  have u55 := (R u63 (R u56 (R u53 Z2827 53) 56) 63)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s14035 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z1937,Z3675,Z7083⟩,⟨(R u29 Z609 29),(R u108 (R u107 Z2221 107) 108),Z4953,(R u29 Z609 29)⟩,⟨(R Z1127 u94 94),(R u121 Z2548 121),Z5215,(R Z1127 u94 94)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R u121 Z2955 121),(R (R Z6028 u4 4) u55 55),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩⟩,⟨⟨(R u65 Z71 65),Z1975,Z3778,Z7510⟩,⟨(R (R Z704 u80 80) u94 94),Z2339,(R (R Z5065 u20 20) u84 84),(R (R Z704 u80 80) u94 94)⟩,⟨(R u90 Z1316 90),(R Z2610 u122 122),Z5467,(R u90 Z1316 90)⟩,⟨Z1723,(R u63 (R u57 Z3029 57) 63),(R Z6719 u4 4),Z1723⟩⟩,⟨⟨(R Z298 u69 69),(R Z2077 u120 120),Z3860,(R Z7732 u55 55)⟩,⟨(R u65 Z854 65),(R u126 Z2380 126),(R (R Z5117 u20 20) u84 84),(R u65 Z854 65)⟩,⟨Z1379,(R u56 Z2678 56),Z5696,Z1379⟩,⟨Z1756,(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64),(R Z6854 u4 4),Z1756⟩⟩,⟨⟨(R u65 Z427 65),Z2141,Z3886,(R u65 Z427 65)⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R u16 Z2463 16),(R (R Z5149 u20 20) u84 84),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R (R u29 Z1470 29) u61 61),(R u126 Z2818 126),Z5817,(R (R u29 Z1470 29) u61 61)⟩,⟨Z1871,Z3337,(R Z6915 u11 11),Z1871⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1953,Z3710,(R (R Z7247 u11 11) u55 55)⟩,⟨(R (R Z646 u69 69) u93 93),(R u108 (R u107 Z2269 107) 108),Z5005,(R (R Z646 u69 69) u93 93)⟩,⟨Z1222,(R Z2582 u54 54),Z5245,Z1222⟩,⟨Z1650,(R u121 Z2959 121),(R Z6400 u55 55),Z1650⟩⟩,⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R u71 Z2018 71),Z3803,(R Z7579 u19 19)⟩,⟨(R u71 Z748 71),Z2348,(R (R Z5071 u20 20) u84 84),(R u71 Z748 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z2643,Z5598,(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z1739,(R u121 Z3048 121),(R (R (R Z6754 u4 4) u11 11) u28 28),Z1739⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R Z2082 u120 120),Z3864,Z7789⟩,⟨(R u90 Z895 90),(R u126 Z2390 126),(R (R Z5125 u20 20) u84 84),(R u90 Z895 90)⟩,⟨Z1389,Z2706,Z5711,Z1389⟩,⟨Z1760,(R u126 Z3201 126),(R (R (R Z6867 u4 4) u35 35) u99 99),Z1760⟩⟩,⟨⟨Z440,Z2161,(R (R Z4906 u20 20) u84 84),Z440⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R u108 Z2486 108),(R (R Z5155 u20 20) u84 84),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R Z5956 u4 4),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z1902,Z3591,Z6957,Z1902⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1962,Z3735,(R Z7266 u11 11)⟩,⟨Z652,(R u108 (R u107 Z2274 107) 108),Z5019,Z652⟩,⟨(R (R Z1232 u87 87) u120 120),Z2593,Z5432,(R (R Z1232 u87 87) u120 120)⟩,⟨(R (R Z1658 u80 80) u94 94),(R u121 Z2963 121),(R Z6492 u55 55),(R (R Z1658 u80 80) u94 94)⟩⟩,⟨⟨Z289,(R u56 Z2042 56),Z3826,(R Z7603 u19 19)⟩,⟨(R u16 (R u12 Z777 12) 16),(R u62 Z2358 62),(R (R Z5092 u20 20) u84 84),(R u16 (R u12 Z777 12) 16)⟩,⟨Z1341,(R Z2663 u99 99),Z5612,Z1341⟩,⟨Z1744,Z3071,(R Z6794 u4 4),Z1744⟩⟩,⟨⟨(R u71 Z366 71),(R u121 Z2115 121),Z3875,(R u71 Z366 71)⟩,⟨(R u90 Z908 90),Z2401,(R (R Z5132 u20 20) u84 84),(R u90 Z908 90)⟩,⟨(R u90 Z1421 90),(R (R Z2717 u84 84) u120 120),Z5732,(R u90 Z1421 90)⟩,⟨Z1818,(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R Z6884 u11 11),Z1818⟩⟩,⟨⟨(R u90 Z483 90),Z2171,(R (R Z4911 u20 20) u84 84),(R u90 Z483 90)⟩,⟨Z1077,Z2507,(R (R Z5172 u20 20) u84 84),Z1077⟩,⟨(R u62 Z1520 62),(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64),(R Z5976 u4 4),(R u62 Z1520 62)⟩,⟨(R (R Z1921 u69 69) u117 117),Z3613,Z6983,(R (R Z1921 u69 69) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1971,Z3760,(R (R Z7292 u11 11) u55 55)⟩,⟨(R (R Z699 u80 80) u94 94),Z2310,(R (R Z5060 u20 20) u84 84),(R (R Z699 u80 80) u94 94)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z2602,Z5441,(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u65 Z1703 65),(R u62 (R u57 Z2971 57) 62),(R (R Z6576 u35 35) u99 99),(R u65 Z1703 65)⟩⟩,⟨⟨(R Z294 u69 69),Z2057,Z3830,Z7641⟩,⟨(R u65 Z847 65),(R u62 Z2365 62),(R (R Z5097 u20 20) u84 84),(R u65 Z847 65)⟩,⟨Z1373,(R u56 Z2667 56),Z5636,Z1373⟩,⟨Z1752,Z3102,(R (R (R Z6832 u4 4) u35 35) u99 99),Z1752⟩⟩,⟨⟨(R u65 Z418 65),(R u121 (R u107 Z2123 107) 121),Z3880,(R u65 Z418 65)⟩,⟨Z958,(R u107 Z2438 107),(R (R Z5141 u20 20) u84 84),Z958⟩,⟨(R u29 Z1449 29),(R (R (R (R u53 Z2743 53) u54 54) u55 55) u61 61),Z5766,(R u29 Z1449 29)⟩,⟨(R u108 Z1859 108),(R u126 Z3306 126),(R (R Z6894 u35 35) u99 99),(R u108 Z1859 108)⟩⟩,⟨⟨(R Z488 u76 76),Z2180,(R (R Z4919 u20 20) u84 84),(R Z488 u76 76)⟩,⟨Z1118,(R u121 Z2535 121),(R (R Z5181 u20 20) u84 84),Z1118⟩,⟨(R u63 (R u29 Z1566 29) 63),(R u57 Z2941 57),(R (R (R Z6004 u4 4) u35 35) u99 99),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z1925,Z3620,(R Z7030 u55 55),Z1925⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1945 u54 54),Z3677,Z7084⟩,⟨(R (R (R Z621 u5 5) u9 9) u15 15),(R u108 (R u107 Z2222 107) 108),Z4985,(R (R (R Z621 u5 5) u9 9) u15 15)⟩,⟨(R Z1128 u94 94),(R Z2556 u117 117),Z5236,(R Z1128 u94 94)⟩,⟨(R (R Z1628 u28 28) u64 64),(R u121 Z2956 121),(R Z6100 u55 55),(R (R Z1628 u28 28) u64 64)⟩⟩,⟨⟨Z87,Z1976,Z3780,Z7513⟩,⟨(R u71 Z742 71),Z2342,(R (R Z5066 u20 20) u84 84),(R u71 Z742 71)⟩,⟨(R u90 Z1317 90),(R Z2611 u122 122),Z5471,(R u90 Z1317 90)⟩,⟨Z1724,(R u63 (R u57 Z3031 57) 63),(R Z6720 u4 4),Z1724⟩⟩,⟨⟨(R u71 Z320 71),(R Z2079 u120 120),Z3861,(R (R (R Z7734 u28 28) u35 35) u99 99)⟩,⟨(R u65 Z856 65),(R u126 Z2382 126),(R (R Z5120 u20 20) u84 84),(R u65 Z856 65)⟩,⟨Z1381,(R u56 Z2683 56),Z5700,Z1381⟩,⟨Z1757,(R u126 Z3195 126),(R (R (R Z6856 u4 4) u35 35) u99 99),Z1757⟩⟩,⟨⟨(R u65 Z430 65),(R Z2157 u44 44),(R (R (R u3 Z4121 3) u20 20) u84 84),(R u65 Z430 65)⟩,⟨Z1023,(R (R Z2475 u44 44) u64 64),(R (R Z5150 u20 20) u84 84),Z1023⟩,⟨(R (R u29 Z1471 29) u61 61),(R (R Z2821 u117 117) u120 120),Z5821,(R (R u29 Z1471 29) u61 61)⟩,⟨(R u53 Z1879 53),Z3341,Z6923,(R u53 Z1879 53)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1955,Z3712,(R (R Z7252 u11 11) u28 28)⟩,⟨(R (R Z649 u69 69) u93 93),(R u108 (R u107 Z2270 107) 108),Z5006,(R (R Z649 u69 69) u93 93)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z2585 u54 54),Z5272,(R (R Z1229 u84 84) u87 87)⟩,⟨(R (R Z1653 u80 80) u94 94),(R u121 Z2960 121),(R (R (R Z6424 u19 19) u35 35) u99 99),(R (R Z1653 u80 80) u94 94)⟩⟩,⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R u71 Z2019 71),Z3805,(R (R (R (R Z7590 u19 19) u28 28) u35 35) u99 99)⟩,⟨(R u71 Z751 71),(R u62 Z2351 62),(R (R Z5089 u20 20) u84 84),(R u71 Z751 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z2660 u99 99),Z5601,(R (R u90 Z1338 90) u122 122)⟩,⟨Z1740,(R u121 (R u107 Z3058 107) 121),(R (R (R (R Z6757 u4 4) u11 11) u35 35) u99 99),Z1740⟩⟩,⟨⟨(R u71 Z361 71),Z2083,Z3866,Z7794⟩,⟨Z897,(R u126 Z2391 126),(R (R Z5127 u20 20) u84 84),Z897⟩,⟨Z1390,(R Z2713 u120 120),Z5715,Z1390⟩,⟨Z1761,(R u126 Z3202 126),(R Z6872 u4 4),Z1761⟩⟩,⟨⟨(R u12 Z453 12),(R Z2162 u44 44),(R (R Z4908 u20 20) u84 84),(R u12 Z453 12)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R u108 Z2491 108),(R (R Z5165 u20 20) u84 84),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z5960 u4 4),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z1908,Z3593,(R Z6962 u19 19),Z1908⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1966,Z3738,(R Z7267 u11 11)⟩,⟨(R u16 Z653 16),(R u108 (R u107 Z2276 107) 108),Z5036,(R u16 Z653 16)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),Z2596,Z5433,(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u65 Z1692 65),(R (R u121 Z2964 121) u122 122),Z6497,(R u65 Z1692 65)⟩⟩,⟨⟨Z291,(R u56 Z2044 56),Z3827,(R (R (R Z7612 u19 19) u35 35) u99 99)⟩,⟨(R u65 Z840 65),(R u62 Z2360 62),(R (R Z5094 u20 20) u84 84),(R u65 Z840 65)⟩,⟨Z1369,(R Z2664 u99 99),Z5615,Z1369⟩,⟨Z1746,(R (R Z3092 u44 44) u64 64),(R Z6795 u4 4),Z1746⟩⟩,⟨⟨(R u71 Z367 71),(R u121 Z2117 121),Z3876,(R u71 Z367 71)⟩,⟨Z909,(R u63 Z2404 63),(R (R Z5133 u20 20) u84 84),Z909⟩,⟨(R u90 Z1424 90),(R (R Z2718 u84 84) u120 120),Z5736,(R u90 Z1424 90)⟩,⟨Z1830,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R Z6888 u19 19),Z1830⟩⟩,⟨⟨Z484,(R u108 Z2173 108),(R (R Z4914 u20 20) u84 84),Z484⟩,⟨Z1079,(R u57 Z2509 57),(R (R Z5173 u20 20) u84 84),Z1079⟩,⟨Z1553,(R (R u56 (R (R Z2902 u54 54) u55 55) 56) u64 64),(R Z5984 u4 4),Z1553⟩,⟨(R (R Z1922 u69 69) u117 117),Z3615,Z6990,(R (R Z1922 u69 69) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1972,Z3762,(R Z7357 u28 28)⟩,⟨(R (R Z701 u80 80) u94 94),(R Z2316 u61 61),(R (R Z5061 u20 20) u84 84),(R (R Z701 u80 80) u94 94)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z2605,Z5454,(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u65 Z1704 65),(R u63 (R u57 Z3019 57) 63),(R Z6713 u4 4),(R u65 Z1704 65)⟩⟩,⟨⟨(R Z295 u69 69),Z2058,Z3833,(R Z7647 u28 28)⟩,⟨(R u65 Z849 65),(R u62 Z2367 62),(R (R Z5100 u20 20) u84 84),(R u65 Z849 65)⟩,⟨Z1375,(R u56 Z2671 56),Z5661,Z1375⟩,⟨Z1753,(R u108 Z3117 108),(R (R Z6839 u4 4) u28 28),Z1753⟩⟩,⟨⟨(R u65 Z421 65),(R u121 (R u107 Z2125 107) 121),Z3881,(R u65 Z421 65)⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R u107 Z2440 107),(R (R Z5142 u20 20) u84 84),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u29 Z1458 29),(R (R (R u53 Z2744 53) u54 54) u61 61),Z5768,(R u29 Z1458 29)⟩,⟨(R u108 Z1862 108),(R (R Z3315 u120 120) u127 127),(R Z6909 u11 11),(R u108 Z1862 108)⟩⟩,⟨⟨(R u107 Z535 107),(R Z2187 u122 122),Z4922,(R u107 Z535 107)⟩,⟨(R Z1123 u94 94),(R u121 Z2541 121),(R (R Z5185 u20 20) u84 84),(R Z1123 u94 94)⟩,⟨Z1585,(R u57 Z2945 57),(R Z6008 u4 4),Z1585⟩,⟨Z1928,Z3661,(R Z7036 u55 55),Z1928⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z1949 u54 54),Z3689,(R Z7098 u19 19)⟩,⟨Z629,(R u108 (R u107 Z2225 107) 108),Z4989,Z629⟩,⟨Z1182,Z2560,Z5237,Z1182⟩,⟨Z1637,(R u121 Z2957 121),(R (R Z6232 u11 11) u55 55),Z1637⟩⟩,⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R u71 Z2007 71),Z3782,Z7520⟩,⟨(R u71 Z745 71),Z2344,(R (R Z5067 u20 20) u84 84),(R u71 Z745 71)⟩,⟨(R u90 Z1328 90),(R Z2612 u122 122),Z5488,(R u90 Z1328 90)⟩,⟨Z1726,(R u121 Z3046 121),(R Z6729 u4 4),Z1726⟩⟩,⟨⟨(R u71 Z322 71),(R Z2080 u120 120),Z3862,(R Z7736 u28 28)⟩,⟨Z859,(R u126 Z2384 126),(R (R Z5121 u20 20) u84 84),Z859⟩,⟨Z1386,Z2694,Z5709,Z1386⟩,⟨Z1758,(R u126 Z3197 126),(R Z6861 u4 4),Z1758⟩⟩,⟨⟨(R u65 Z431 65),(R Z2159 u44 44),(R (R (R u3 Z4157 3) u20 20) u84 84),(R u65 Z431 65)⟩,⟨(R u53 (R u29 Z1032 29) 53),(R u108 Z2481 108),(R (R Z5151 u20 20) u84 84),(R u53 (R u29 Z1032 29) 53)⟩,⟨(R (R u29 Z1472 29) u61 61),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z5841,(R (R u29 Z1472 29) u61 61)⟩,⟨(R (R (R Z1893 u5 5) u33 33) u39 39),Z3449,(R (R Z6925 u35 35) u99 99),(R (R (R Z1893 u5 5) u33 33) u39 39)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z1956,Z3713,(R (R (R Z7258 u11 11) u35 35) u99 99)⟩,⟨(R (R Z650 u69 69) u93 93),(R u108 (R u107 Z2271 107) 108),Z5014,(R (R Z650 u69 69) u93 93)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z2586 u54 54),Z5275,(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R (R Z1655 u80 80) u94 94),(R u121 Z2961 121),(R (R Z6448 u19 19) u55 55),(R (R Z1655 u80 80) u94 94)⟩⟩,⟨⟨Z247,(R u71 Z2023 71),Z3806,(R (R (R Z7598 u19 19) u35 35) u99 99)⟩,⟨(R u16 (R u12 Z770 12) 16),(R u62 Z2354 62),(R (R Z5090 u20 20) u84 84),(R u16 (R u12 Z770 12) 16)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z2661,Z5609,(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z1741,(R u121 Z3059 121),(R (R Z6762 u4 4) u11 11),Z1741⟩⟩,⟨⟨(R u71 Z363 71),(R u57 Z2089 57),Z3873,(R Z7796 u55 55)⟩,⟨(R u90 Z899 90),(R u126 Z2393 126),(R (R Z5128 u20 20) u84 84),(R u90 Z899 90)⟩,⟨Z1391,(R (R Z2715 u84 84) u120 120),Z5725,Z1391⟩,⟨Z1762,(R u126 Z3207 126),(R Z6876 u4 4),Z1762⟩⟩,⟨⟨(R u90 Z472 90),(R u108 Z2164 108),(R (R Z4909 u20 20) u84 84),(R u90 Z472 90)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R u108 Z2497 108),(R (R Z5166 u20 20) u84 84),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u62 Z1515 62),(R u56 Z2897 56),(R (R Z5964 u4 4) u11 11),(R u62 Z1515 62)⟩,⟨(R Z1919 u69 69),Z3594,Z6973,(R Z1919 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1968,Z3739,(R Z7278 u11 11)⟩,⟨(R u16 Z654 16),(R u108 Z2279 108),Z5040,(R u16 Z654 16)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z2598,Z5435,(R u57 (R u29 Z1248 29) 57)⟩,⟨(R u65 Z1694 65),(R u62 (R u57 Z2966 57) 62),(R Z6532 u55 55),(R u65 Z1694 65)⟩⟩,⟨⟨Z292,(R u56 Z2047 56),Z3828,(R (R Z7626 u19 19) u55 55)⟩,⟨(R u65 Z843 65),(R u62 Z2362 62),(R (R Z5095 u20 20) u84 84),(R u65 Z843 65)⟩,⟨Z1370,(R Z2665 u99 99),Z5625,Z1370⟩,⟨Z1749,(R (R Z3093 u28 28) u64 64),(R (R Z6816 u4 4) u19 19),Z1749⟩⟩,⟨⟨(R u71 Z370 71),(R u121 Z2119 121),Z3877,(R u71 Z370 71)⟩,⟨(R u90 Z910 90),(R u107 Z2428 107),(R (R Z5136 u20 20) u84 84),(R u90 Z910 90)⟩,⟨(R u90 Z1433 90),(R (R (R (R u53 Z2740 53) u54 54) u55 55) u61 61),Z5761,(R u90 Z1433 90)⟩,⟨(R u108 Z1855 108),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6891 u28 28),(R u108 Z1855 108)⟩⟩,⟨⟨(R u90 Z485 90),(R u108 Z2175 108),(R (R Z4915 u20 20) u84 84),(R u90 Z485 90)⟩,⟨Z1082,(R u57 (R u53 Z2512 53) 57),(R (R Z5176 u20 20) u84 84),Z1082⟩,⟨(R u63 (R u29 Z1557 29) 63),(R u57 Z2939 57),(R Z5988 u4 4),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R Z1923 u69 69) u117 117),Z3616,(R Z6991 u55 55),(R (R Z1923 u69 69) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1973,Z3763,(R Z7492 u19 19)⟩,⟨(R (R Z702 u80 80) u94 94),(R Z2318 u61 61),(R (R Z5062 u20 20) u84 84),(R (R Z702 u80 80) u94 94)⟩,⟨(R u121 Z1276 121),(R Z2607 u122 122),Z5457,(R u121 Z1276 121)⟩,⟨(R Z1706 u99 99),(R u57 Z3020 57),(R Z6715 u4 4),(R Z1706 u99 99)⟩⟩,⟨⟨(R Z296 u69 69),Z2061,Z3858,(R Z7695 u28 28)⟩,⟨(R u65 Z851 65),(R u62 Z2368 62),(R (R Z5115 u20 20) u84 84),(R u65 Z851 65)⟩,⟨Z1376,(R u56 Z2672 56),Z5691,Z1376⟩,⟨Z1754,(R u126 (R u121 Z3156 121) 126),(R (R (R (R Z6841 u4 4) u28 28) u35 35) u99 99),Z1754⟩⟩,⟨⟨(R u65 Z422 65),(R u121 Z2126 121),Z3882,(R u65 Z422 65)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z2454,(R (R Z5143 u20 20) u84 84),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u29 Z1461 29),(R u126 Z2815 126),Z5772,(R u29 Z1461 29)⟩,⟨(R u108 Z1864 108),Z3333,(R Z6911 u11 11),(R u108 Z1864 108)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R u108 (R u107 Z2216 107) 108),Z4924,(R (R Z540 u67 67) u76 76)⟩,⟨(R Z1124 u94 94),(R u121 Z2542 121),Z5209,(R Z1124 u94 94)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R u57 Z2948 57) u61 61),(R Z6020 u4 4),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z1929,Z3670,Z7059,Z1929⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z1950 u54 54),Z3708,Z7107⟩,⟨Z632,(R u107 (R Z2241 u99 99) 107),Z5002,Z632⟩,⟨(R u56 Z1197 56),(R Z2581 u54 54),Z5240,(R u56 Z1197 56)⟩,⟨Z1639,(R u121 Z2958 121),(R (R Z6268 u35 35) u99 99),Z1639⟩⟩,⟨⟨(R (R Z190 u67 67) u84 84),(R u71 Z2013 71),Z3801,(R Z7566 u55 55)⟩,⟨(R u71 Z746 71),Z2346,(R (R Z5068 u20 20) u84 84),(R u71 Z746 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z2640,Z5492,(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z1729,(R u121 (R u107 Z3047 107) 121),(R Z6732 u4 4),Z1729⟩⟩,⟨⟨(R u71 Z331 71),(R Z2081 u120 120),Z3863,(R (R (R Z7781 u35 35) u55 55) u99 99)⟩,⟨Z864,(R u126 Z2388 126),(R (R Z5122 u20 20) u84 84),Z864⟩,⟨Z1387,Z2695,Z5710,Z1387⟩,⟨Z1759,(R u126 Z3198 126),(R (R (R Z6864 u4 4) u35 35) u99 99),Z1759⟩⟩,⟨⟨Z436,(R Z2160 u44 44),(R (R Z4904 u20 20) u84 84),Z436⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R u108 Z2485 108),(R (R Z5152 u20 20) u84 84),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R (R Z2874 u87 87) u117 117) u120 120),Z5855,(R u62 (R u29 Z1504 29) 62)⟩,⟨Z1899,Z3589,Z6950,Z1899⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1961,Z3733,(R Z7263 u11 11)⟩,⟨(R (R Z651 u69 69) u93 93),(R u108 (R u107 Z2273 107) 108),Z5015,(R (R Z651 u69 69) u93 93)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z2590,Z5296,(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R (R Z1656 u80 80) u94 94),(R u121 Z2962 121),(R (R Z6468 u35 35) u99 99),(R (R Z1656 u80 80) u94 94)⟩⟩,⟨⟨Z267,Z2030,Z3808,(R Z7600 u19 19)⟩,⟨(R u16 (R u12 Z771 12) 16),(R u62 Z2356 62),(R (R Z5091 u20 20) u84 84),(R u16 (R u12 Z771 12) 16)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z2662 u99 99),Z5610,(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z1743,(R u121 (R u107 Z3060 107) 121),(R Z6777 u4 4),Z1743⟩⟩,⟨⟨(R u71 Z364 71),(R u121 (R u107 Z2112 107) 121),Z3874,(R (R Z7830 u35 35) u99 99)⟩,⟨(R u90 Z907 90),(R u126 Z2394 126),(R (R Z5131 u20 20) u84 84),(R u90 Z907 90)⟩,⟨Z1393,(R Z2716 u84 84),Z5730,Z1393⟩,⟨Z1764,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R Z6883 u4 4) u55 55),Z1764⟩⟩,⟨⟨(R u90 Z476 90),(R u108 Z2166 108),(R (R Z4910 u20 20) u84 84),(R u90 Z476 90)⟩,⟨Z1076,(R Z2504 u80 80),(R (R Z5170 u20 20) u84 84),Z1076⟩,⟨(R u62 Z1516 62),(R (R u56 (R (R Z2899 u54 54) u55 55) 56) u64 64),(R Z5968 u4 4),(R u62 Z1516 62)⟩,⟨(R (R Z1920 u69 69) u117 117),Z3596,Z6980,(R (R Z1920 u69 69) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1969,Z3759,(R (R Z7286 u11 11) u55 55)⟩,⟨(R u16 Z663 16),(R u108 (R Z2294 u76 76) 108),(R (R Z5058 u20 20) u84 84),(R u16 Z663 16)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z2599,Z5437,(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u65 Z1695 65),(R u62 (R u57 Z2970 57) 62),(R (R Z6568 u28 28) u55 55),(R u65 Z1695 65)⟩⟩,⟨⟨Z293,(R (R Z2052 u8 8) u39 39),Z3829,Z7634⟩,⟨(R u65 Z845 65),(R u62 Z2364 62),(R (R Z5096 u20 20) u84 84),(R u65 Z845 65)⟩,⟨Z1372,Z2666,Z5632,Z1372⟩,⟨Z1750,(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6818 u4 4),Z1750⟩⟩,⟨⟨(R u65 Z415 65),(R u121 (R u107 Z2121 107) 121),Z3878,(R u65 Z415 65)⟩,⟨(R Z913 u84 84),(R u107 Z2434 107),(R (R Z5138 u20 20) u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R (R u53 Z2741 53) u54 54) u55 55) u61 61),Z5762,(R (R Z1445 u76 76) u84 84)⟩,⟨(R u108 Z1858 108),(R u126 Z3303 126),Z6892,(R u108 Z1858 108)⟩⟩,⟨⟨(R u90 Z486 90),(R u108 Z2177 108),(R (R Z4916 u20 20) u84 84),(R u90 Z486 90)⟩,⟨Z1088,(R u57 (R u53 Z2518 53) 57),(R (R Z5178 u20 20) u84 84),Z1088⟩,⟨(R u63 Z1560 63),(R u57 Z2940 57),(R (R Z5992 u4 4) u28 28),(R u63 Z1560 63)⟩,⟨Z1924,Z3619,Z7007,Z1924⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1974,Z3776,Z7503⟩,⟨(R Z703 u94 94),(R Z2320 u61 61),(R (R Z5063 u20 20) u84 84),(R Z703 u94 94)⟩,⟨(R u121 Z1277 121),(R Z2608 u122 122),Z5466,(R u121 Z1277 121)⟩,⟨Z1712,(R u57 Z3022 57),(R Z6717 u4 4),Z1712⟩⟩,⟨⟨(R Z297 u69 69),Z2067,Z3859,(R (R Z7696 u28 28) u55 55)⟩,⟨(R u65 Z853 65),(R u126 Z2377 126),(R (R Z5116 u20 20) u84 84),(R u65 Z853 65)⟩,⟨Z1377,(R u56 Z2677 56),Z5693,Z1377⟩,⟨Z1755,(R u62 Z3193 62),(R (R Z6843 u4 4) u28 28),Z1755⟩⟩,⟨⟨(R u65 Z424 65),(R u121 Z2128 121),Z3885,(R u65 Z424 65)⟩,⟨(R (R Z967 u67 67) u84 84),(R u16 Z2458 16),(R (R Z5146 u20 20) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R (R u29 Z1469 29) u61 61),(R u126 Z2816 126),Z5777,(R (R u29 Z1469 29) u61 61)⟩,⟨(R Z1867 u99 99),Z3335,(R Z6912 u11 11),(R Z1867 u99 99)⟩⟩,⟨⟨Z599,(R u108 (R u107 Z2219 107) 108),Z4930,Z599⟩,⟨(R Z1126 u94 94),(R u121 Z2547 121),Z5212,(R Z1126 u94 94)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R u121 Z2954 121),(R Z6024 u4 4),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z1931,Z3671,(R (R Z7061 u35 35) u99 99),Z1931⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14035 ok14035)
