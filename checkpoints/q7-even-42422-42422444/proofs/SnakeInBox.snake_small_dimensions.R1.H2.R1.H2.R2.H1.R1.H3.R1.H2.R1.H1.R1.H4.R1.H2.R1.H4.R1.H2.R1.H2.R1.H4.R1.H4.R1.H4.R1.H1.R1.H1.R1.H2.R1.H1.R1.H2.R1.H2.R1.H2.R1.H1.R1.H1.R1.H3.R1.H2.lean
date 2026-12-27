import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s41664 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457353) (lf 999900283755282474) (lf 155653)) (node (lf 11476983971) (lf 1008900880974135340) (lf 11476983971) (lf 11476983971)) (node (lf 99740291179273090748661770) (lf 1130488178931875862) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15504023779) (lf 6272586616372495335436) (lf 15504023779) (lf 15504023779))) (node (node (lf 81000834017446539126980612) (lf 3408249) (lf 999917876880851032) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 136352864600136) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 1130514568956166192) (lf 1712209) (lf 1712209)) (node (lf 13355938164705535475786) (lf 7231817312605183361044) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 945840594210685075) (lf 704523) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 32439015923739) (lf 954875276960628812) (lf 32439015923739) (lf 32439015923739)) (node (lf 103367511405016791359471638) (lf 675621309442588680) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 974951) (lf 7674638250666331865110) (lf 974951) (lf 974951))) (node (node (lf 33537319477269) (lf 119857237147676) (lf 33537319477269) (lf 33537319477269)) (node (lf 125908377215173) (lf 9150621011627589025888) (lf 125908377215173) (lf 125908377215173)) (node (lf 14832853197) (lf 1071953475719790600) (lf 14832853197) (lf 14832853197)) (node (lf 3383707) (lf 7674593220167616217120) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335431) (lf 3473749) (lf 1044939578966261808) (lf 1335431)) (node (lf 127005338427555) (lf 837769593363054646) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535388921869) (lf 1130500273828397082) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906709733) (lf 1044923083875680268) (lf 15906709733) (lf 15906709733))) (node (node (lf 647179) (lf 3383707) (lf 8191291221909447508030) (lf 647179)) (node (lf 16040452267) (lf 14630469718) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229322191048) (lf 1130514569895690302) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 15906676909) (lf 7674638249566820237332) (lf 15906676909) (lf 15906676909))) (node (node (lf 84023517546408279781031942) (lf 16643981323) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228341815) (lf 8412724216084984234060) (lf 4228341815) (lf 4228341815)) (node (lf 66526426865737) (lf 747680004065902600) (lf 66526426865737) (lf 66526426865737)) (node (lf 141303956299961) (lf 1044939577221431318) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 990879889489084556) (lf 8412634117704157593628) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 98530627489893313900199942) (lf 82471224000520) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6376087583) (lf 1071961172301299720) (lf 6376087583) (lf 6376087583)) (node (lf 3326231) (lf 7231979448788838760480) (lf 3326231) (lf 3326231)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 8781623053369664536624) (lf 10000375941)) (node (lf 58827831894059) (lf 8486457137089800208438) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912724033677) (lf 1130512368859136032) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407277777063) (lf 7453277316283856453644) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7600842271574581133446) (lf 954857688062918700) (lf 8191327254005001420868) (lf 7600842271574581133446)) (node (lf 3959873587) (lf 15301689444) (lf 3959873587) (lf 3959873587)) (node (lf 981901281160872082) (lf 1130534361642156102) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 131407076245678) (lf 7674728321559367811092) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1261056276323024916) (lf 123151745466379) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 6644359235) (lf 981901274113589332) (lf 6644359235) (lf 6644359235)) (node (lf 1794139) (lf 936833390257324040) (lf 1794139) (lf 1794139)) (node (lf 892989) (lf 1044949472826228758) (lf 892989) (lf 892989))) (node (node (lf 12819112095) (lf 981870487788011548) (lf 12819112095) (lf 12819112095)) (node (lf 48933703852103) (lf 138003608223752) (lf 48933703852103) (lf 48933703852103)) (node (lf 53332287299617) (lf 999913472794427400) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375401) (lf 1044953871543894048) (lf 3375401) (lf 3375401)))) (node (node (node (lf 139273) (lf 3391851) (lf 1071964475802632260) (lf 139273)) (node (lf 33538124898317) (lf 8486421110491804434490) (lf 33538124898317) (lf 33538124898317)) (node (lf 6375989323) (lf 1130525563401519142) (lf 6375989323) (lf 6375989323)) (node (lf 9076870067985174806694) (lf 8781559983183671934988) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14027071633) (lf 981886982408585274) (lf 1044957173300052048) (lf 14027071633)) (node (lf 135802505322663) (lf 981894675970048072) (lf 135802505322663) (lf 135802505322663)) (node (lf 121510330671253) (lf 138004683096174) (lf 121510330671253) (lf 121510330671253)) (node (lf 13651122103079349665842) (lf 7010483406417541988374) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 120407060603027) (lf 6715389547731715719196) (lf 120407060603027) (lf 120407060603027)) (node (lf 55530505183301) (lf 1035951066443415638) (lf 55530505183301) (lf 55530505183301)) (node (lf 9224371956933029609626) (lf 891803990382395400) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 210014640521278) (lf 7674611231267590848538) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 123705863938193) (lf 126455380754476) (lf 123705863938193) (lf 123705863938193)) (node (lf 119311039013061) (lf 1130514566540247052) (lf 119311039013061) (lf 119311039013061)) (node (lf 141302345441489) (lf 7010429357724455305228) (lf 141302345441489) (lf 141302345441489)) (node (lf 3522875) (lf 8781505954281794551846) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 286731) (lf 3244363) (lf 1044943976610185258) (lf 286731)) (node (lf 15369347235) (lf 8486484153190006341676) (lf 15369347235) (lf 15369347235)) (node (lf 120410416455883) (lf 1130500273559961622) (lf 120410416455883) (lf 120410416455883)) (node (lf 15504007331) (lf 7231817308207136849932) (lf 15504007331) (lf 15504007331))) (node (node (lf 112711552868493) (lf 3506553) (lf 1071978769453793374) (lf 112711552868493)) (node (lf 3154468903) (lf 123158993305676) (lf 3154468903) (lf 3154468903)) (node (lf 5436448841) (lf 138004279984176) (lf 5436448841) (lf 5436448841)) (node (lf 1941613) (lf 828750302298767380) (lf 1941613) (lf 1941613))) (node (node (lf 10537312403) (lf 15033491552) (lf 10537312403) (lf 10537312403)) (node (lf 11584825526706189451290) (lf 8486457149184428113996) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 48934106603593) (lf 792714901499052040) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986798647) (lf 8781442895090918227990) (lf 7986798647) (lf 7986798647))) (node (node (lf 85837127663781805736230924) (lf 10469851164) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 117111747289221) (lf 137998105485324) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101304989) (lf 111063023042568) (lf 15101304989) (lf 15101304989)) (node (lf 3260685) (lf 828759099197227040) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597579) (lf 3408215) (lf 7674737344151785357360) (lf 1597579)) (node (lf 1035923583015338118) (lf 12214517814) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939109294114947084) (lf 1130512368456482842) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1892455) (lf 1044926382410612748) (lf 1892455) (lf 1892455))) (node (node (lf 1302673) (lf 3506559) (lf 1044953873557159998) (lf 1302673)) (node (lf 1450033) (lf 868438) (lf 1450033) (lf 1450033)) (node (lf 1008921229322158224) (lf 138004280098878) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7449960551) (lf 891813891221798932) (lf 7449960551) (lf 7449960551))) (node (node (lf 100066162565254) (lf 109960223178824) (lf 100066162565254) (lf 100066162565254)) (node (lf 105015911309471) (lf 1026932872340865100) (lf 105015911309471) (lf 105015911309471)) (node (lf 8120967257) (lf 882787994900283400) (lf 8120967257) (lf 8120967257)) (node (lf 141303956185305) (lf 7674728322658879438870) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 2214846491) (lf 954848888681562140) (lf 2214846491) (lf 2214846491)) (node (lf 113812943986883) (lf 137999849668616) (lf 113812943986883) (lf 113812943986883)) (node (lf 123710025195727) (lf 972885277557686280) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162395) (lf 1044939577892519968) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 882809992917844030) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 112162668904506) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707854109071898132676) (lf 999887086058979360) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131407143526599) (lf 909828289194442764) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 3288473613) (lf 1026915282100977708) (lf 7969930297422576746566) (lf 3288473613)) (node (lf 30239992635415) (lf 16643981418) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762974726248130400632900) (lf 1130534361910591562) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7315529777) (lf 7969885233938512265236) (lf 7315529777) (lf 7315529777))) (node (node (lf 1269787) (lf 136348770959446) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 1008922871877861460) (lf 13624713411) (lf 13624713411)) (node (lf 52232909840411) (lf 101165807435784) (lf 52232909840411) (lf 52232909840411)) (node (lf 2056429) (lf 1044957169407737878) (lf 2056429) (lf 2056429))) (node (node (lf 14966579355) (lf 1026906484061798428) (lf 14966579355) (lf 14966579355)) (node (lf 44535120437257) (lf 666609718516678668) (lf 44535120437257) (lf 44535120437257)) (node (lf 12986944727638820388896) (lf 127557845057544) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3244331) (lf 828759099599880230) (lf 3244331) (lf 3244331)))) (node (node (node (lf 106507) (lf 3285391) (lf 999907981276201030) (lf 106507)) (node (lf 11068532865974057410572) (lf 8265123232001670463546) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 7449862223) (lf 138001058709546) (lf 7449862223) (lf 7449862223)) (node (lf 136904835899593) (lf 6124994653782087483412) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1812111379) (lf 1116994971498381370) (lf 1071984269159415896) (lf 1812111379)) (node (lf 1107989974287310998) (lf 109958277021768) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 990909030104334484) (lf 720652908340805640) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056419) (lf 7969714098252183502870) (lf 2056419) (lf 2056419))) (node (node (lf 6862900449933387776138) (lf 774704903586414620) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 97926090784102505085681668) (lf 126450951569494) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510321755) (lf 127554489204744) (lf 6510321755) (lf 6510321755)) (node (lf 3187075) (lf 8781415875692177211418) (lf 3187075) (lf 3187075))) (node (node (lf 1008894837821505680) (lf 900814490588217388) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 972891882211819716) (lf 1130485979774369812) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 9445746397716005191888) (lf 7674512144379207122956) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3309887) (lf 8191246172719034187814) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490125) (lf 891813893100847152) (lf 77978150488493595035746308)) (node (lf 15369347205) (lf 1008900881645305900) (lf 15369347205) (lf 15369347205)) (node (lf 927853687049044106) (lf 1130512368188047382) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1603345246266892386) (lf 8191048000041778364428) (lf 1603345246266892386) (lf 1603345246266892386))) (node (node (lf 6346382602072256233604) (lf 3375485) (lf 1044942878440718398) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 136353133035596) (lf 7449468967) (lf 7449468967)) (node (lf 101553310987325458780586000) (lf 138002266783818) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7315742765) (lf 7674566191972782178324) (lf 7315742765) (lf 7315742765))) (node (node (lf 117108525670533) (lf 15301640203) (lf 117108525670533) (lf 117108525670533)) (node (lf 137451705688218) (lf 1008918473160179788) (lf 137451705688218) (lf 137451705688218)) (node (lf 66526963769431) (lf 891794094777597960) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577781943) (lf 936849887629803542) (lf 16577781943) (lf 16577781943))) (node (node (lf 86322065875085) (lf 8043681221830785957916) (lf 86322065875085) (lf 86322065875085)) (node (lf 7822338331541218279556) (lf 138001460928574) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1826911) (lf 15570763784) (lf 1826911) (lf 1826911)) (node (lf 3211535) (lf 855785095008075808) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 8781541988576371720240) (lf 7158066364012550996100)) (node (lf 3288653833) (lf 126456051843126) (lf 3288653833) (lf 3288653833)) (node (lf 130306155323595) (lf 138004279803930) (lf 130306155323595) (lf 130306155323595)) (node (lf 65427854647335) (lf 7305676342096147333132) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1433739) (lf 10470121500) (lf 7674737355146901635140) (lf 1433739)) (node (lf 401453) (lf 126458467762266) (lf 401453) (lf 401453)) (node (lf 6107603027) (lf 1130522266879852612) (lf 6107603027) (lf 6107603027)) (node (lf 909359) (lf 127555698065428) (lf 909359) (lf 909359))) (node (node (lf 5972877333) (lf 1117002668079775816) (lf 5972877333) (lf 5972877333)) (node (lf 105015844126878) (lf 981901273039814740) (lf 105015844126878) (lf 105015844126878)) (node (lf 136903762026697) (lf 999881586956746760) (lf 136903762026697) (lf 136903762026697)) (node (lf 1153058410315186392) (lf 7674737329858134196246) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 2080595991) (lf 954848890023739420) (lf 2080595991) (lf 2080595991)) (node (lf 8486430125394151096454) (lf 16845832200) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1008928926708908190) (lf 972886377069330440) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293467) (lf 8191237162221244547104) (lf 3293467) (lf 3293467)))) (node (node (node (lf 188423) (lf 3457381) (lf 972881985465417790) (lf 188423)) (node (lf 783720904639398026) (lf 123157785346106) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8707854107422429315212) (lf 1130500274633703462) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 135805726941351) (lf 8781505939988143390732) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 5435957257) (lf 12214255627) (lf 1044953874094030918) (lf 5435957257)) (node (lf 11437512784544503578646) (lf 8265060189303468556360) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510599237843) (lf 138004280246352) (lf 121510599237843) (lf 121510599237843)) (node (lf 202317387923504) (lf 7969930269934786052116) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 85231410240267290920763402) (lf 1117012563684425818) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161600707) (lf 1035944469642133588) (lf 14161600707) (lf 14161600707)) (node (lf 12765570287955624935450) (lf 936836688792256520) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 1941725) (lf 7010483408616565243930) (lf 1941725) (lf 1941725))) (node (node (lf 1318945) (lf 837764095804915756) (lf 1318945) (lf 1318945)) (node (lf 12101460473106039095304) (lf 1130491476795719692) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 141302345490649) (lf 130857453862920) (lf 141302345490649) (lf 141302345490649)) (node (lf 3391789) (lf 909828290939273254) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1155211) (lf 3457393) (lf 972888582535184458) (lf 1155211)) (node (lf 11611234445) (lf 112163608428616) (lf 11611234445) (lf 11611234445)) (node (lf 16040730831) (lf 1130514568553513002) (lf 16040730831) (lf 16040730831)) (node (lf 1117020816129425608) (lf 7231799298206673846292) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 3422773267) (lf 13690830859) (lf 3422773267) (lf 3422773267)) (node (lf 16644513974) (lf 8412724213885960978504) (lf 16644513974) (lf 16644513974)) (node (lf 48934106488855) (lf 101164465094664) (lf 48934106488855) (lf 48934106488855)) (node (lf 991349) (lf 7305658333195195957270) (lf 991349) (lf 991349))) (node (node (lf 8043618172539877081226) (lf 8486276978811053899804) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 117111478853827) (lf 8486511200076538052698) (lf 117111478853827) (lf 117111478853827)) (node (lf 6510321749) (lf 127554757672968) (lf 6510321749) (lf 6510321749)) (node (lf 3252619) (lf 972878684917268506) (lf 3252619) (lf 3252619))) (node (node (lf 2886000675) (lf 8412634126500250615852) (lf 2886000675) (lf 2886000675)) (node (lf 1044953874766045380) (lf 1130496974890811412) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 9445746397715736690848) (lf 8781316788803793485836) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3227973) (lf 8191291208715307974694) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335429) (lf 3342673) (lf 127555698294832) (lf 1335429)) (node (lf 3691307043) (lf 1116987273641803820) (lf 3691307043) (lf 3691307043)) (node (lf 1679437) (lf 1130534358420930582) (lf 1679437) (lf 1679437)) (node (lf 15638241507) (lf 7010483400919983849484) (lf 15638241507) (lf 15638241507))) (node (node (lf 7527046286980775231620) (lf 3473789) (lf 8191246185913173721150) (lf 7527046286980775231620)) (node (lf 12819243183) (lf 125358553464916) (lf 12819243183) (lf 12819243183)) (node (lf 123709085556937) (lf 16846225592) (lf 123709085556937) (lf 123709085556937)) (node (lf 7315693645) (lf 7674593213570546450452) (lf 7315693645) (lf 7315693645))) (node (node (lf 1237015) (lf 1106026) (lf 1237015) (lf 1237015)) (node (lf 4094124061) (lf 8265123241897275113548) (lf 4094124061) (lf 4094124061)) (node (lf 8120901719) (lf 999880487445102600) (lf 8120901719) (lf 8120901719)) (node (lf 1693419988264583256) (lf 1071957876451164182) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 121506840682637) (lf 7822338307344378200092) (lf 121506840682637) (lf 121506840682637)) (node (lf 8412670172896167501956) (lf 138004682154094) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 53332690001951) (lf 936853181466918920) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326223) (lf 972878685319921696) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630585349) (lf 3490139) (lf 1044949474571059248) (lf 4630585349)) (node (lf 19864616968) (lf 8412616117599299239990) (lf 19864616968) (lf 19864616968)) (node (lf 112713566560397) (lf 1130500274231050272) (lf 112713566560397) (lf 112713566560397)) (node (lf 128108608643271) (lf 8191120057635816423436) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1695879) (lf 11543085063) (lf 7969903274725300846660) (lf 1695879)) (node (lf 97318457409680) (lf 126458870415456) (lf 97318457409680) (lf 97318457409680)) (node (lf 14295916739) (lf 1130517868967493702) (lf 14295916739) (lf 14295916739)) (node (lf 7449927759) (lf 1044939577087213588) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214764553) (lf 1117004867103031372) (lf 2214764553) (lf 2214764553)) (node (lf 4765294659) (lf 116555346788436) (lf 4765294659) (lf 4765294659)) (node (lf 136354476007636) (lf 765696601867108360) (lf 136354476007636) (lf 136354476007636)) (node (lf 1153058409375531192) (lf 7674755344256643710998) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 6375596055) (lf 1026906483659030556) (lf 6375596055) (lf 6375596055)) (node (lf 1646665) (lf 138002265882632) (lf 1646665) (lf 1646665)) (node (lf 53332690051161) (lf 936859778536783880) (lf 53332690051161) (lf 53332690051161)) (node (lf 3211559) (lf 1044943975939096608) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1368199) (lf 3408231) (lf 891820490707484740) (lf 1368199)) (node (lf 1417261) (lf 136351925076026) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 1130512369261789222) (lf 5436465223) (lf 5436465223)) (node (lf 9076870068535266394278) (lf 7674755338759085572108) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10805715085) (lf 1008906381149601846) (lf 8781623067663315697738) (lf 10805715085)) (node (lf 101717107859607) (lf 954873077937373256) (lf 101717107859607) (lf 101717107859607)) (node (lf 117112149942421) (lf 1130534362850115672) (lf 117112149942421) (lf 117112149942421)) (node (lf 974931) (lf 8781650059574266019860) (lf 974931) (lf 974931))) (node (node (lf 87421711769747) (lf 125353654567012) (lf 87421711769747) (lf 87421711769747)) (node (lf 8338874188302428700867) (lf 1035947767908483158) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 122610245001371) (lf 765703198936973320) (lf 122610245001371) (lf 122610245001371)) (node (lf 7986733119) (lf 8191102050933888303130) (lf 7986733119) (lf 7986733119))) (node (node (lf 53328528777233) (lf 11543429164) (lf 53328528777233) (lf 53328528777233)) (node (lf 128106595147973) (lf 1130500272888872972) (lf 128106595147973) (lf 128106595147973)) (node (lf 141302345490593) (lf 6124985642184786214924) (lf 141302345490593) (lf 141302345490593)) (node (lf 3522871) (lf 127555698212902) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1155085) (lf 3391859) (lf 972891881070067792) (lf 1155085)) (node (lf 15906250925) (lf 123158724870216) (lf 15906250925) (lf 15906250925)) (node (lf 14966972615) (lf 1130534359763107882) (lf 14966972615) (lf 14966972615)) (node (lf 59930564976683) (lf 7969669061156398088212) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 14161191059) (lf 14227767307) (lf 14161191059) (lf 14161191059)) (node (lf 33539064422427) (lf 9150611991234194735176) (lf 33539064422427) (lf 33539064422427)) (node (lf 52232641372183) (lf 936825693675814920) (lf 52232641372183) (lf 52232641372183)) (node (lf 991351) (lf 1044926383081701398) (lf 991351) (lf 991351))) (node (node (lf 51129505521691) (lf 109961632350236) (lf 51129505521691) (lf 51129505521691)) (node (lf 125908377182403) (lf 9150621008329054142554) (lf 125908377182403) (lf 125908377182403)) (node (lf 6241820701) (lf 936845484885409800) (lf 6241820701) (lf 6241820701)) (node (lf 3449251) (lf 7969903251635556663322) (lf 3449251) (lf 3449251))) (node (node (lf 6644129827) (lf 8265096202707324796972) (lf 6644129827) (lf 6644129827)) (node (lf 58829979623499) (lf 1130514567077117972) (lf 58829979623499) (lf 58829979623499)) (node (lf 7181475939) (lf 7453160222693544607756) (lf 7181475939) (lf 7181475939)) (node (lf 3227975) (lf 8781623047872106397734) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 286725) (lf 3490121) (lf 127555698245674) (lf 286725)) (node (lf 15235080355) (lf 94565114232876) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385855918090) (lf 1130491477466808342) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15369789635) (lf 6493947545257412608012) (lf 15369789635) (lf 15369789635))) (node (node (lf 81000834017453136398098442) (lf 3424633) (lf 127557845844056) (lf 81000834017453136398098442)) (node (lf 3288719399) (lf 116561923440716) (lf 3288719399) (lf 3288719399)) (node (lf 53331750412365) (lf 936845487368699952) (lf 53331750412365) (lf 53331750412365)) (node (lf 13355938164705535475754) (lf 7305604288900155785236) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1220629) (lf 14630469639) (lf 1220629) (lf 1220629)) (node (lf 11584834534455804051498) (lf 8043735291414593568844) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 103367511432038389123694614) (lf 693635708220506120) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 974935) (lf 7969786155846221561878) (lf 974935) (lf 974935))) (node (node (lf 51129505521685) (lf 123155772080156) (lf 51129505521685) (lf 51129505521685)) (node (lf 117111478853765) (lf 1117015860944126048) (lf 117111478853765) (lf 117111478853765)) (node (lf 14832853149) (lf 104465953177608) (lf 14832853149) (lf 14832853149)) (node (lf 3178765) (lf 7969741125347505913888) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597575) (lf 3490133) (lf 8781505959779352690736) (lf 1597575)) (node (lf 127005875298467) (lf 109963377180726) (lf 127005875298467) (lf 127005875298467)) (node (lf 42336231399437) (lf 138001058578458) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638241477) (lf 828753600296828940) (lf 15638241477) (lf 15638241477))) (node (node (lf 81605370723245044590002182) (lf 3408255) (lf 1044949475510583358) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 15033172054) (lf 12819226791) (lf 12819226791)) (node (lf 8265082710607389065360) (lf 1130517868430622782) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 15906480301) (lf 7969786154746709934100) (lf 15906480301) (lf 15906480301))) (node (node (lf 819742003734659206) (lf 16644137080) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4228341791) (lf 8486511192379956658252) (lf 4228341791) (lf 4228341791)) (node (lf 5973385289) (lf 792716001010696200) (lf 5973385289) (lf 5973385289)) (node (lf 136905775456473) (lf 8781505945485701529622) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 990878240020267148) (lf 8486421093999130017820) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217785703672605851654) (lf 137998775795720) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6376054863) (lf 891820483057057800) (lf 6376054863) (lf 6376054863)) (node (lf 3424537) (lf 7674701306558673305632) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1155205) (lf 3440993) (lf 1044957171152568368) (lf 1155205)) (node (lf 90067113590792198824411146) (lf 1008906378532274230) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510062301325) (lf 1130514567882424352) (lf 121510062301325) (lf 121510062301325)) (node (lf 135805324288199) (lf 1044931879968833548) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1187857) (lf 981879282806915079) (lf 1044953873959813188) (lf 1187857)) (node (lf 1515669) (lf 136354743648356) (lf 1515669) (lf 1515669)) (node (lf 1744981) (lf 1130517869235929162) (lf 1744981) (lf 1744981)) (node (lf 131407076245678) (lf 7969876226739257507860) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1261056275651919880) (lf 125353386082390) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 5570650179) (lf 9150566961834990714964) (lf 5570650179) (lf 5570650179)) (node (lf 52233044189259) (lf 127553683800072) (lf 52233044189259) (lf 52233044189259)) (node (lf 761917) (lf 8191327228716233981974) (lf 761917) (lf 761917))) (node (node (lf 14966595743) (lf 9150566931048665137180) (lf 14966595743) (lf 14966595743)) (node (lf 44535120453641) (lf 15570214920) (lf 44535120453641) (lf 44535120453641)) (node (lf 12986944728738600517712) (lf 127557308121096) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3424553) (lf 1044957170078826528) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4899086345) (lf 3441003) (lf 909835988728627270) (lf 4899086345)) (node (lf 11068532865974057410602) (lf 918836585679126586) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 7449731147) (lf 138004279902246) (lf 7449731147) (lf 7449731147)) (node (lf 136904835916005) (lf 1044953870201716748) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14027202705) (lf 981886982677020730) (lf 1071984268622544976) (lf 14027202705)) (node (lf 135801968320663) (lf 1008916274136924232) (lf 135801968320663) (lf 135801968320663)) (node (lf 990910679573217476) (lf 666609712007053320) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2056439) (lf 7231844335302459260950) (lf 2056439) (lf 2056439))) (node (node (lf 120409073885339) (lf 94568469331996) (lf 120409073885339) (lf 120409073885339)) (node (lf 55531042054213) (lf 123152416637014) (lf 55531042054213) (lf 55531042054213)) (node (lf 9224362949183415074970) (lf 936839987327189000) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 210014103650366) (lf 7969759136447480545306) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 88521290514576) (lf 11543593004) (lf 88521290514576) (lf 88521290514576)) (node (lf 128107132035269) (lf 1130517865075179532) (lf 128107132035269) (lf 128107132035269)) (node (lf 123709622460577) (lf 7231790286609372577804) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309885) (lf 7969876236634862157862) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 286739) (lf 3260747) (lf 1044953872214982698) (lf 286739)) (node (lf 1876131) (lf 981879283881033772) (lf 1876131) (lf 1876131)) (node (lf 120410282221763) (lf 138001058545686) (lf 120410282221763) (lf 120410282221763)) (node (lf 1035953273856082082) (lf 7305604284502109274124) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 112710479093893) (lf 3539321) (lf 130857454469230) (lf 112710479093893)) (node (lf 4228243499) (lf 125358016593996) (lf 4228243499) (lf 4228243499)) (node (lf 6510223437) (lf 1130534360165761072) (lf 6510223437) (lf 6510223437)) (node (lf 893035) (lf 7010483405318030360596) (lf 893035) (lf 893035))) (node (node (lf 117108525670547) (lf 15033171979) (lf 117108525670547) (lf 117108525670547)) (node (lf 11584834533905444192282) (lf 954875278302806092) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 66526426882133) (lf 101165002031112) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986667575) (lf 855785094336987158) (lf 7986667575) (lf 7986667575))) (node (node (lf 88521223397525) (lf 136349911810076) (lf 88521223397525) (lf 88521223397525)) (node (lf 125907840311429) (lf 137998776573974) (lf 125907840311429) (lf 125907840311429)) (node (lf 14832804045) (lf 114361557975048) (lf 14832804045) (lf 14832804045)) (node (lf 3293453) (lf 7674638256163890004000) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335443) (lf 3424599) (lf 7969885249331675054128) (lf 1335443)) (node (lf 1035927981061849222) (lf 119858981978166) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939107644646129676) (lf 1130514567479771162) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 56631493189671) (lf 828755799320117260) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1433745) (lf 3539327) (lf 8781623061066245931070) (lf 1433745)) (node (lf 3288719405) (lf 16643981398) (lf 3288719405) (lf 3288719405)) (node (lf 1008921229187940496) (lf 1071961172771455038) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 909419) (lf 936849887495585812) (lf 909419) (lf 909419))) (node (node (lf 819742003734659206) (lf 109960491614280) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 860289795624386718) (lf 9150611993433217990732) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 8120901705) (lf 891795194289242120) (lf 8120901705) (lf 8120901705)) (node (lf 141303956185273) (lf 7969876227838769135638) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 2214846487) (lf 8043735265026314502172) (lf 2214846487) (lf 2214846487)) (node (lf 127007083520195) (lf 138000118136840) (lf 127007083520195) (lf 127007083520195)) (node (lf 123160269373646) (lf 999906875724562440) (lf 123160269373646) (lf 123160269373646)) (node (lf 3195163) (lf 7305793446681575456800) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1613957) (lf 3375461) (lf 891817192172601406) (lf 1613957)) (node (lf 102816082665643) (lf 116560715481146) (lf 102816082665643) (lf 102816082665643)) (node (lf 8117504253868195217548) (lf 1130525562998865952) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407143526567) (lf 972878683977744396) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5435957261) (lf 1116987274916986924) (lf 8191291226307494019142) (lf 5435957261)) (node (lf 34638307581975) (lf 7822338331533634011208) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762974726248130400632852) (lf 1130522267685158992) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 202317522370640) (lf 1044943975133790228) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 50029725442067) (lf 1008926169741606923) (lf 50029725442067) (lf 50029725442067)) (node (lf 14161584323) (lf 9150593983432754987092) (lf 14161584323) (lf 14161584323)) (node (lf 50033349713947) (lf 855771894291628040) (lf 50033349713947) (lf 50033349713947)) (node (lf 2056413) (lf 8781650060673777647638) (lf 2056413) (lf 2056413))) (node (node (lf 12819095703) (lf 100067101294636) (lf 12819095703) (lf 12819095703)) (node (lf 48933166948361) (lf 1130484879725854732) (lf 48933166948361) (lf 48933166948361)) (node (lf 123710025212121) (lf 1071975465952673800) (lf 123710025212121) (lf 123710025212121)) (node (lf 3260715) (lf 855785095410728998) (lf 3260715) (lf 3260715)))) (node (node (node (lf 221195) (lf 3375473) (lf 127556637884486) (lf 221195)) (node (lf 11879686315) (lf 8486484160886587736122) (lf 11879686315) (lf 11879686315)) (node (lf 14027448523) (lf 1130507971483648042) (lf 14027448523) (lf 14027448523)) (node (lf 1117020816129425608) (lf 6493929535256949604372) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1812127763) (lf 13422878792) (lf 1812127763) (lf 1812127763)) (node (lf 1107986675685179542) (lf 1117002666804428872) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 990910679573102740) (lf 747674506507681800) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2056403) (lf 8191075027137100775446) (lf 2056403) (lf 2056403))) (node (node (lf 8043492070650799079562) (lf 8043555121041219354652) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 97926681079912863791333380) (lf 1117019159478976598) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6241869909) (lf 101166478606344) (lf 6241869909) (lf 6241869909)) (node (lf 3195139) (lf 855785094605422618) (lf 3195139) (lf 3195139))) (node (node (lf 123156108132496) (lf 7822338316140471222316) (lf 123156108132496) (lf 123156108132496)) (node (lf 1044949476249747652) (lf 1130488178797658132) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8302034753247350751392) (lf 7969660049559096819724) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3350935) (lf 1044943976341749798) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3178833) (lf 936849889374634032) (lf 1106053)) (node (lf 1876101) (lf 9150593961442522431532) (lf 1876101) (lf 1876101)) (node (lf 981897982156300426) (lf 1130514567211335702) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1603345245797105732) (lf 8781343810401557757964) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 7526974222789667537028) (lf 3391869) (lf 8781532989073698357310) (lf 7526974222789667537028)) (node (lf 7449600047) (lf 14227783764) (lf 7449600047) (lf 7449600047)) (node (lf 114912858317001) (lf 138002669437008) (lf 114912858317001) (lf 114912858317001)) (node (lf 893029) (lf 7969714097152671875092) (lf 893029) (lf 893029))) (node (node (lf 14295474325) (lf 15436144742) (lf 14295474325) (lf 14295474325)) (node (lf 1126004372998013082) (lf 1026932871938097228) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510288983) (lf 909808493555515400) (lf 6510288983) (lf 6510288983)) (node (lf 2039929) (lf 972878684648833046) (lf 2039929) (lf 2039929))) (node (node (lf 121506572230805) (lf 8265042150715703230492) (lf 121506572230805) (lf 121506572230805)) (node (lf 8412634141899923931268) (lf 138001997799494) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 53332690034775) (lf 130854232637448) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244303) (lf 882806692772347936) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1089541) (lf 3391835) (lf 8781560002974881234992) (lf 1089541)) (node (lf 19864616998) (lf 12214681654) (lf 19864616998) (lf 19864616998)) (node (lf 114912724082829) (lf 1130534358689366042) (lf 114912724082829) (lf 114912724082829)) (node (lf 13208400242012121219142) (lf 7453250294686092181516) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1695883) (lf 1008892087498440732) (lf 7969885260326791331908) (lf 1695883)) (node (lf 401425) (lf 14630600794) (lf 401425) (lf 401425)) (node (lf 5704933395) (lf 1130525565414785092) (lf 5704933395) (lf 5704933395)) (node (lf 7449960551) (lf 7231979442191768993812) (lf 7449960551) (lf 7449960551))) (node (node (lf 2214780937) (lf 112159246434380) (lf 2214780937) (lf 2214780937)) (node (lf 105015575691422) (lf 1008922871206690900) (lf 105015575691422) (lf 105015575691422)) (node (lf 136904298930377) (lf 127553415331848) (lf 136904298930377) (lf 136904298930377)) (node (lf 1153058410315186360) (lf 7969885235038023893014) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 4228112411) (lf 9150539909450900865052) (lf 4228112411) (lf 4228112411)) (node (lf 1035937878814244998) (lf 138001460477960) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 123160269275294) (lf 999907975236206600) (lf 123160269275294) (lf 123160269275294)) (node (lf 3473693) (lf 1044942876427452448) (lf 3473693) (lf 3473693)))) (node (node (node (lf 319495) (lf 3506533) (lf 999903583229689918) (lf 319495)) (node (lf 837765199746654346) (lf 125356808634426) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8707854109071898083468) (lf 138001058676774) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407143297191) (lf 7969876222341210996748) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288604689) (lf 12214951990) (lf 8781623065464292442182) (lf 3288604689)) (node (lf 105015777091751) (lf 8486421118188385828936) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311307530437) (lf 1071971068376105040) (lf 119311307530437) (lf 119311307530437)) (node (lf 974965) (lf 1044949472692011028) (lf 974965) (lf 974965))) (node (node (lf 85232590831888008332066826) (lf 1035951068658057312) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235342531) (lf 1117009263874359380) (lf 15235342531) (lf 15235342531)) (node (lf 12765561280206010400794) (lf 972865486348091400) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 140754267504860) (lf 7231844337501482516506) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 53328528793629) (lf 109962706092076) (lf 53328528793629) (lf 53328528793629)) (node (lf 12101460473106039078920) (lf 1130494775330652172) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 123710025179297) (lf 5534689831825006821388) (lf 123710025179297) (lf 123710025179297)) (node (lf 3457325) (lf 936849888703545382) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1269899) (lf 3482023) (lf 999910180299456586) (lf 1269899)) (node (lf 15906218155) (lf 116561655005256) (lf 15906218155) (lf 15906218155)) (node (lf 13893198023) (lf 1130517867088445482) (lf 13893198023) (lf 13893198023)) (node (lf 136355080093896) (lf 7305586274501646270484) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 5570256915) (lf 13691347020) (lf 5570256915) (lf 5570256915)) (node (lf 1531963) (lf 1008916274808094792) (lf 1531963) (lf 1531963)) (node (lf 52232641470535) (lf 882782497342062600) (lf 52232641470535) (lf 52232641470535)) (node (lf 958565) (lf 7674593214670058078230) (lf 958565) (lf 958565))) (node (node (lf 1286173) (lf 774704904928591900) (lf 1286173) (lf 1286173)) (node (lf 125907571876035) (lf 1008926170412744794) (lf 125907571876035) (lf 125907571876035)) (node (lf 6510321741) (lf 101166881308680) (lf 6510321741) (lf 6510321741)) (node (lf 3285391) (lf 127555698114586) (lf 3285391) (lf 3285391))) (node (node (lf 3422871587) (lf 918828889097732140) (lf 3422871587) (lf 3422871587)) (node (lf 1663051) (lf 1130500273425743892) (lf 1663051) (lf 1663051)) (node (lf 9445746396616225063072) (lf 5682272791614206427148) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3342661) (lf 1044949473899970598) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 1071957878195994672) (lf 1597573)) (node (lf 6912532515) (lf 102266795671606) (lf 6912532515) (lf 6912532515)) (node (lf 44535388921925) (lf 1130491477735243802) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676963) (lf 7231844329804901122060) (lf 15906676963) (lf 15906676963))) (node (node (lf 253969) (lf 3506557) (lf 1044943977952362558) (lf 253969)) (node (lf 16040468655) (lf 126458065109076) (lf 16040468655) (lf 16040468655)) (node (lf 114912724066449) (lf 138004682702958) (lf 114912724066449) (lf 114912724066449)) (node (lf 7315693613) (lf 7969741118750436147220) (lf 7315693613) (lf 7315693613))) (node (node (lf 5838725143) (lf 868363) (lf 5838725143) (lf 5838725143)) (node (lf 4094009373) (lf 8412697194487219961932) (lf 4094009373) (lf 4094009373)) (node (lf 53332287332425) (lf 127553281097736) (lf 53332287332425) (lf 53332287332425)) (node (lf 206716307144792) (lf 7305766419586253045782) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 121506572181645) (lf 918820091662532636) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630279) (lf 137998104625160) (lf 1630279) (lf 1630279)) (node (lf 6510338127) (lf 972881979022753800) (lf 6510338127) (lf 6510338127)) (node (lf 3227927) (lf 999900283084193824) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1409392645) (lf 3277151) (lf 8781587024572645507120) (lf 1409392645)) (node (lf 1400875) (lf 7822338321638029361206) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 138001058627616) (lf 130305886871693) (lf 130305886871693)) (node (lf 128108608643239) (lf 8781415867995595816972) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1433759) (lf 11543830572) (lf 7969930296323065118788) (lf 1433759)) (node (lf 97318457409680) (lf 15033253984) (lf 97318457409680) (lf 97318457409680)) (node (lf 14295916691) (lf 1130522267014070342) (lf 14295916691) (lf 14295916691)) (node (lf 16040902862) (lf 8781505944386189901844) (lf 16040902862) (lf 16040902862))) (node (node (lf 5972959253) (lf 116557292945492) (lf 5972959253) (lf 5972959253)) (node (lf 5033730115) (lf 1117009263874195540) (lf 5033730115) (lf 5033730115)) (node (lf 136354006204616) (lf 101165404733448) (lf 136354006204616) (lf 136354006204616)) (node (lf 2056411) (lf 7969903249436533407766) (lf 2056411) (lf 2056411))) (node (node (lf 6375858207) (lf 85769021210652) (lf 6375858207) (lf 6375858207)) (node (lf 44535120453701) (lf 138002668584968) (lf 44535120453701) (lf 44535120453701)) (node (lf 53332690018385) (lf 999910174259494920) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227943) (lf 8191291205416773091360) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1630343) (lf 3424615) (lf 936856486981271620) (lf 1630343)) (node (lf 33538393350187) (lf 8043681238323460374586) (lf 33538393350187) (lf 33538393350187)) (node (lf 6376005711) (lf 1130514568285077542) (lf 6376005711) (lf 6376005711)) (node (lf 8781695141208057757862) (lf 7969903243938975268876) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 11879456909) (lf 12482723851) (lf 8191327260602071187536) (lf 11879456909)) (node (lf 135802102669479) (lf 8265096218100487585864) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510599237829) (lf 127558247948382) (lf 121510599237829) (lf 121510599237829)) (node (lf 811091) (lf 6125039690877872898070) (lf 811091) (lf 811091))) (node (node (lf 102815008792731) (lf 1117018060974129252) (lf 102815008792731) (lf 102815008792731)) (node (lf 1613893) (lf 119853881704534) (lf 1613893) (lf 1613893)) (node (lf 120410684874907) (lf 792724797103849480) (lf 120410684874907) (lf 120410684874907)) (node (lf 7449862207) (lf 6494019610548032061466) (lf 7449862207) (lf 7449862207))) (node (node (lf 6509830161) (lf 119858310889516) (lf 6509830161) (lf 6509830161)) (node (lf 119311039013063) (lf 1130507969470382092) (lf 119311039013063) (lf 119311039013063)) (node (lf 123709890961617) (lf 6272559594774731063308) (lf 123709890961617) (lf 123709890961617)) (node (lf 3359035) (lf 1071957877524906022) (lf 3359035) (lf 3359035)))) (node (node (node (lf 42334217805837) (lf 3424627) (lf 999913478834339920) (lf 42334217805837)) (node (lf 15906218125) (lf 125357748158536) (lf 15906218125) (lf 15906218125)) (node (lf 16040714439) (lf 1130507971886301232) (lf 16040714439) (lf 16040714439)) (node (lf 61030076801099) (lf 1044917586854330388) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 10403111059) (lf 14228217940) (lf 10403111059) (lf 10403111059)) (node (lf 34638576115755) (lf 1035937872572366920) (lf 34638576115755) (lf 34638576115755)) (node (lf 65426780905495) (lf 972854491231649800) (lf 65426780905495) (lf 65426780905495)) (node (lf 8121147495) (lf 8781397859094644441110) (lf 8121147495) (lf 8121147495))) (node (node (lf 15944730714125) (lf 112160655638556) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747322053) (lf 1117012562409242714) (lf 117111747322053) (lf 117111747322053)) (node (lf 6241755165) (lf 972874282441244680) (lf 6241755165) (lf 6241755165)) (node (lf 3482023) (lf 1044953871141240858) (lf 3482023) (lf 3482023))) (node (node (lf 1368227) (lf 8412670155297269645356) (lf 1368227) (lf 1368227)) (node (lf 58829979639883) (lf 1130517865612050452) (lf 58829979639883) (lf 58829979639883)) (node (lf 6778806339) (lf 7674521151578461880332) (lf 6778806339) (lf 6778806339)) (node (lf 3260743) (lf 1044957170481479718) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 548869) (lf 3162443) (lf 7969876238833885413418) (lf 548869)) (node (lf 15235113123) (lf 1116987273641639980) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 1130494776001740822) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15369789603) (lf 828747003226963980) (lf 15369789603) (lf 15369789603))) (node (node (lf 95118293082253) (lf 3449251) (lf 1071975470918910040) (lf 95118293082253)) (node (lf 4228259887) (lf 13690912844) (lf 4228259887) (lf 4228259887)) (node (lf 6510223439) (lf 1130517867491098672) (lf 6510223439) (lf 6510223439)) (node (lf 13355938164705535279146) (lf 7453178241490100633620) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 5704491029) (lf 14630469643) (lf 5704491029) (lf 5704491029)) (node (lf 11584834534455804051482) (lf 8265096220299510841420) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1777753) (lf 720657306387382280) (lf 1777753) (lf 1777753)) (node (lf 974903) (lf 8191147084731138834454) (lf 974903) (lf 974903))) (node (node (lf 85837127537679366701088780) (lf 125354795368476) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 125907571875973) (lf 1117018059967381604) (lf 125907571875973) (lf 125907571875973)) (node (lf 15101305045) (lf 107764488110088) (lf 15101305045) (lf 15101305045)) (node (lf 3195149) (lf 8191102054232423186464) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204363) (lf 3539285) (lf 7305793455477668479024) (lf 1204363)) (node (lf 127005875364007) (lf 112162400469046) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388872717) (lf 1130507970409906202) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676933) (lf 7453232280287582666764) (lf 15906676933) (lf 15906676933))) (node (node (lf 1187979) (lf 3441023) (lf 8781587032269226901566) (lf 1187979)) (node (lf 16040452263) (lf 15301640278) (lf 16040452263) (lf 16040452263)) (node (lf 941365585509941392) (lf 1130522266477199422) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 130307430383788) (lf 1044931880505704468) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 86871553228934) (lf 918844280247222283) (lf 86871553228934) (lf 86871553228934)) (node (lf 11732412989545260630046) (lf 1008918473831350348) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 8120901717) (lf 101165136265224) (lf 8120901717) (lf 8120901717)) (node (lf 136905775456441) (lf 7305793441184017317910) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 990879889489035404) (lf 918820093004709916) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 98531217821735768226848774) (lf 137999044263944) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6376054815) (lf 909834881834975240) (lf 6376054815) (lf 6376054815)) (node (lf 3490073) (lf 7969849211738563002400) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221601413) (lf 3473761) (lf 8781650074967428808752) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 1116992771199778870) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323533) (lf 936836691275677728) (lf 130306155323533) (lf 130306155323533)) (node (lf 135805324288167) (lf 882806691430170636) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1140957193) (lf 981879286095626284) (lf 1044957172494745668) (lf 1140957193)) (node (lf 1507476) (lf 15435907174) (lf 1507476) (lf 1507476)) (node (lf 48933972254741) (lf 999910175803162698) (lf 48933972254741) (lf 48933972254741)) (node (lf 7449976913) (lf 1044942875622146068) (lf 7449976913) (lf 7449976913))) (node (node (lf 1261056276323024904) (lf 7114244107) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 6644392003) (lf 8412724220483030745172) (lf 6644392003) (lf 6644392003)) (node (lf 51133398212635) (lf 747685501624123400) (lf 51133398212635) (lf 51133398212635)) (node (lf 1711431637323710524) (lf 1044953870872805398) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 10671579287) (lf 8412724189696705167388) (lf 10671579287) (lf 10671579287)) (node (lf 48933166964745) (lf 16846225416) (lf 48933166964745) (lf 48933166964745)) (node (lf 12986944728738600517664) (lf 1071971067906097160) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3457321) (lf 1071984265401319456) (lf 3457321) (lf 3457321)))) (node (node (node (lf 598025) (lf 3457387) (lf 936857586492899398) (lf 598025)) (node (lf 11068532859376786292748) (lf 981886979388653626) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6375989319) (lf 1130534359494672422) (lf 6375989319) (lf 6375989319)) (node (lf 128108608659657) (lf 8781623033578455236620) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1204243) (lf 1035930177937129530) (lf 1044957173836922968) (lf 1204243)) (node (lf 855785096552431766) (lf 1026930672914841672) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 990910679573217428) (lf 675616911396012040) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2023651) (lf 7305631311597431685142) (lf 2023651) (lf 2023651))) (node (node (lf 102815008776339) (lf 7527046286976412385308) (lf 102815008776339) (lf 102815008776339)) (node (lf 55531042086981) (lf 1117015860944044118) (lf 55531042086981) (lf 55531042086981)) (node (lf 9224371956382669815962) (lf 972868784883023880) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249018081) (lf 8191120065332397817882) (lf 17249018081) (lf 17249018081))) (node (node (lf 1008894837821505680) (lf 136350985551916) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 128107668906181) (lf 1130525561656688652) (lf 128107668906181) (lf 128107668906181)) (node (lf 141302345441441) (lf 7305577262904345001996) (lf 141302345441441) (lf 141302345441441)) (node (lf 3244351) (lf 7674737338654227218470) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548883) (lf 3342667) (lf 855785096081817648) (lf 548883)) (node (lf 1417349) (lf 9150566939844758159404) (lf 1417349) (lf 1417349)) (node (lf 120410416439491) (lf 1130507970141470742) (lf 120410416439491) (lf 120410416439491)) (node (lf 1876069) (lf 7453178237092054122508) (lf 1876069) (lf 1876069))) (node (node (lf 112711552835717) (lf 3187075) (lf 7305793463174249873470) (lf 112711552835717)) (node (lf 7449468971) (lf 126457528238156) (lf 7449468971) (lf 7449468971)) (node (lf 5436448785) (lf 138001461477438) (lf 5436448785) (lf 5436448785)) (node (lf 7315742821) (lf 7231844334202947633172) (lf 7315742821) (lf 7315742821))) (node (node (lf 14295408787) (lf 15301640199) (lf 14295408787) (lf 14295408787)) (node (lf 105015911211163) (lf 9150539935839179931724) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973401685) (lf 855765297221763080) (lf 5973401685) (lf 5973401685)) (node (lf 16712130791) (lf 882806692101259286) (lf 16712130791) (lf 16712130791))) (node (node (lf 88521223397517) (lf 7527172387765978988572) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377182341) (lf 137999850315814) (lf 125908377182341) (lf 125908377182341)) (node (lf 14832803997) (lf 118759604551688) (lf 14832803997) (lf 14832803997)) (node (lf 3326221) (lf 8191147090228696973344) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597587) (lf 3473751) (lf 8191246178216592326704) (lf 1597587)) (node (lf 1035927981531652230) (lf 123157516910646) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912724082885) (lf 1130517866014703642) (lf 114912724082885) (lf 114912724082885)) (node (lf 65428391780423) (lf 7010528436916257636364) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1695889) (lf 9060401163) (lf 1044957172092092478) (lf 1695889)) (node (lf 401455) (lf 123159932829786) (lf 401455) (lf 401455)) (node (lf 1728595) (lf 1130534361105285182) (lf 1728595) (lf 1728595)) (node (lf 909415) (lf 972878684514615316) (lf 909415) (lf 909415))) (node (node (lf 2214780949) (lf 1008916276754251848) (lf 2214780949) (lf 2214780949)) (node (lf 105015844192430) (lf 1035940071595622476) (lf 105015844192430) (lf 105015844192430)) (node (lf 123709622493385) (lf 936831191234035720) (lf 123709622493385) (lf 123709622493385)) (node (lf 141303956054201) (lf 8191237156723686408214) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 4228128799) (lf 8412670146501176623132) (lf 4228128799) (lf 4228128799)) (node (lf 127007486189767) (lf 138000520839176) (lf 127007486189767) (lf 127007486189767)) (node (lf 1008928926708908190) (lf 127556502716424) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244315) (lf 7674728328156437577760) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1105927) (lf 3391845) (lf 909831590682116158) (lf 1105927)) (node (lf 102815948431523) (lf 12482953274) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707800064226900869260) (lf 1130534359092019232) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 127008828350631) (lf 127555697999884) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 2214731785) (lf 837769595577647158) (lf 1044949476047454278) (lf 2214731785)) (node (lf 65424633159703) (lf 918844280918343752) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974708232082422267924) (lf 999913474338046032) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 202317522370608) (lf 7674755343157132083220) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 50031738724379) (lf 119853881704459) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235326147) (lf 1026937270387376212) (lf 15235326147) (lf 15235326147)) (node (lf 12765570287955625001034) (lf 882793492458504200) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 2105581) (lf 1071984264730230806) (lf 2105581) (lf 2105581))) (node (node (lf 14966579351) (lf 102266124582956) (lf 14966579351) (lf 14966579351)) (node (lf 48933703852041) (lf 1130485979237498892) (lf 48933703852041) (lf 48933703852041)) (node (lf 123710025212113) (lf 127558247759880) (lf 123710025212113) (lf 123710025212113)) (node (lf 3309867) (lf 882806693175001126) (lf 3309867) (lf 3309867)))) (node (node (node (lf 352267) (lf 3408241) (lf 1071965575314260038) (lf 352267)) (node (lf 97318390292621) (lf 981886980462428218) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448519) (lf 1130511270018580522) (lf 14027448519) (lf 14027448519)) (node (lf 136355080093924) (lf 828744804740546580) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 3422740499) (lf 13422362635) (lf 3422740499) (lf 3422740499)) (node (lf 1107989974220062870) (lf 8265123239698251857992) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 52232775721031) (lf 765688905285599240) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859795) (lf 1044923084546768918) (lf 1859795) (lf 1859795))) (node (node (lf 8043618172539944263818) (lf 8264916049926136627228) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 97926681115941660810297348) (lf 136347495776342) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6241869901) (lf 891806189405683720) (lf 6241869901) (lf 6241869901)) (node (lf 3219847) (lf 909828290133966874) (lf 3219847) (lf 3219847))) (node (node (lf 123156108116112) (lf 8043699245025388494892) (lf 123156108116112) (lf 123156108116112)) (node (lf 1044953874296258756) (lf 1130491477332590612) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 9445746397716005191840) (lf 8191020978444014092300) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3547567) (lf 8781541983078813581350) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3211601) (lf 972878686393663536) (lf 1138821)) (node (lf 125355869618308) (lf 1026915280154820652) (lf 125355869618308) (lf 125355869618308)) (node (lf 981896882577490058) (lf 1130517865746268182) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1603345246266892356) (lf 6272613637970259607564) (lf 1603345246266892356) (lf 1603345246266892356))) (node (node (lf 7527046280383705464964) (lf 3416479) (lf 7674737351848366751806) (lf 7527046280383705464964)) (node (lf 11879702699) (lf 119860995244116) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573325) (lf 118759604789336) (lf 123709085573325) (lf 123709085573325)) (node (lf 893005) (lf 1044923084412551188) (lf 893005) (lf 893005))) (node (node (lf 14295408773) (lf 15435874315) (lf 14295408773) (lf 14295408773)) (node (lf 137451504222362) (lf 112157300277324) (lf 137451504222362) (lf 137451504222362)) (node (lf 66526426882121) (lf 936830091722391560) (lf 66526426882121) (lf 66526426882121)) (node (lf 1693419988264583256) (lf 999900282413105174) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 88521223348365) (lf 900805694495195164) (lf 88521223348365) (lf 88521223348365)) (node (lf 8412670170696942895236) (lf 138002668888144) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6510338139) (lf 882809985133166600) (lf 6510338139) (lf 6510338139)) (node (lf 3260687) (lf 891813892027105312) (lf 3260687) (lf 3260687)))) (node (node (node (lf 872488965) (lf 3440987) (lf 7969930285327948841008) (lf 872488965)) (node (lf 19864535048) (lf 136351656640566) (lf 19864535048) (lf 19864535048)) (node (lf 121509793849541) (lf 1130494776672829472) (lf 121509793849541) (lf 121509793849541)) (node (lf 13208400242012121219110) (lf 7674611223571009454092) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1302663) (lf 1116978478823964700) (lf 8191246189211708604484) (lf 1302663)) (node (lf 97318457409680) (lf 136354072559706) (lf 97318457409680) (lf 97318457409680)) (node (lf 6107619411) (lf 1130534361507938372) (lf 6107619411) (lf 6107619411)) (node (lf 7449960527) (lf 7969849205141493235732) (lf 7449960527) (lf 7449960527))) (node (node (lf 5972959255) (lf 1008918475777507404) (lf 5972959255) (lf 5972959255)) (node (lf 860289795624386718) (lf 1026937269984608340) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1117015867454554312) (lf 1071939182068416520) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 1153058410315055288) (lf 8191246163922941165590) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 6375596059) (lf 981870486714236956) (lf 6375596059) (lf 6375596059)) (node (lf 1035941177416278150) (lf 138001863180296) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 122610177917086) (lf 127556636950536) (lf 122610177917086) (lf 122610177917086)) (node (lf 3522845) (lf 7969885240535582031904) (lf 3522845) (lf 3522845)))) (node (node (node (lf 581639) (lf 3539301) (lf 127556101013566) (lf 581639)) (node (lf 837764100167843978) (lf 126456320278586) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1695823) (lf 1130507971215212582) (lf 1695823) (lf 1695823)) (node (lf 135805189808295) (lf 7453376395475658784780) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5436088337) (lf 900819990092513334) (lf 1044957172628963398) (lf 5436088337)) (node (lf 105015777091735) (lf 918844282260521032) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311307530389) (lf 1130534362313244752) (lf 119311307530389) (lf 119311307530389)) (node (lf 958563) (lf 8191327227616722354196) (lf 958563) (lf 958563))) (node (node (lf 85232590957989897477251082) (lf 123152416636939) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14161633475) (lf 1008926169741606998) (lf 14161633475) (lf 14161633475)) (node (lf 12765570287405265141786) (lf 999887084514967560) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 7986864223) (lf 7305631313796454940698) (lf 7986864223) (lf 7986864223))) (node (node (lf 6509830175) (lf 112161729380396) (lf 6509830175) (lf 6509830175)) (node (lf 114912455614661) (lf 1130496974353940492) (lf 114912455614661) (lf 114912455614661)) (node (lf 141302345490641) (lf 5682263784414951669772) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522861) (lf 972878685722574886) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1400971) (lf 3506545) (lf 127556906319946) (lf 1400971)) (node (lf 130303739125901) (lf 13422477384) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972619) (lf 1130525563669954602) (lf 14966972619) (lf 14966972619)) (node (lf 136355080077512) (lf 7453160227091591118868) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 10134659219) (lf 14227767303) (lf 10134659219) (lf 10134659219)) (node (lf 34638710399019) (lf 9150593976835685220424) (lf 34638710399019) (lf 34638710399019)) (node (lf 47834326425623) (lf 891789696731021320) (lf 47834326425623) (lf 47834326425623)) (node (lf 958549) (lf 7969741119849947774998) (lf 958549) (lf 958549))) (node (node (lf 18143888236565) (lf 100066027552796) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111747289283) (lf 9150593986731289870426) (lf 117111747289283) (lf 117111747289283)) (node (lf 6510321693) (lf 855780690384781320) (lf 6510321693) (lf 6510321693)) (node (lf 3318163) (lf 7674737332057157451802) (lf 3318163) (lf 3318163))) (node (node (lf 6644097059) (lf 954857684774584364) (lf 6644097059) (lf 6644097059)) (node (lf 58829174317131) (lf 1130507970007253012) (lf 58829174317131) (lf 58829174317131)) (node (lf 1859683) (lf 6272568601973985820684) (lf 1859683) (lf 1859683)) (node (lf 3162439) (lf 8191327237512327004198) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138823) (lf 3391829) (lf 7674701315354766327856) (lf 1138823)) (node (lf 6912663591) (lf 837769592020877366) (lf 6912663591) (lf 6912663591)) (node (lf 51132727140427) (lf 1130494776270176282) (lf 51132727140427) (lf 51132727140427)) (node (lf 15369789637) (lf 7305631306099873546252) (lf 15369789637) (lf 15369789637))) (node (node (lf 647185) (lf 3539325) (lf 8781560010671462629438) (lf 647185)) (node (lf 11745452199) (lf 14227947604) (lf 11745452199) (lf 11745452199)) (node (lf 123709085556881) (lf 1130511271360757822) (lf 123709085556881) (lf 123709085556881)) (node (lf 7315497005) (lf 1044926382947483668) (lf 7315497005) (lf 7315497005))) (node (node (lf 5838921751) (lf 1138794) (lf 5838921751) (lf 5838921751)) (node (lf 1423171021246398492) (lf 981896876067078220) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 66526963769429) (lf 1071938082556772360) (lf 66526963769429) (lf 66526963769429)) (node (lf 141303956300009) (lf 7969849206241004863510) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 720662262378037388) (lf 8043699236229295472668) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 56630687899719) (lf 81371712356360) (lf 56630687899719) (lf 56630687899719)) (node (lf 6510338079) (lf 999903577189629960) (lf 6510338079) (lf 6510338079)) (node (lf 3277079) (lf 127555698163744) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 8191327243009885143088) (lf 4630618117)) (node (lf 58827026571307) (lf 8265060179407863906358) (lf 58827026571307) (lf 58827026571307)) (node (lf 121510062301381) (lf 1130507970812559392) (lf 121510062301381) (lf 121510062301381)) (node (lf 135805726957799) (lf 7231916387398939181068) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1695903) (lf 11543085067) (lf 8191291225207982391364) (lf 1695903)) (node (lf 11879694480) (lf 136354475212896) (lf 11879694480) (lf 11879694480)) (node (lf 14698569923) (lf 999907976779907142) (lf 14698569923) (lf 14698569923)) (node (lf 16040902830) (lf 7305793440084505690132) (lf 16040902830) (lf 16040902830))) (node (node (lf 5972860937) (lf 119855827861590) (lf 5972860937) (lf 5972860937)) (node (lf 5033746499) (lf 8265123246295321624660) (lf 5033746499) (lf 5033746499)) (node (lf 136354476007624) (lf 882790193923571720) (lf 136354476007624) (lf 136354476007624)) (node (lf 2056379) (lf 7969930271034297679894) (lf 2056379) (lf 2056379))) (node (node (lf 10805829787) (lf 8265123215508996046876) (lf 10805829787) (lf 10805829787)) (node (lf 48933166964805) (lf 118755108257800) (lf 48933166964805) (lf 48933166964805)) (node (lf 53332690018337) (lf 127556905418760) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260711) (lf 1044949473497317408) (lf 3260711) (lf 3260711)))) (node (node (node (lf 73733) (lf 3457383) (lf 972885284000301124) (lf 73733)) (node (lf 26941055131661) (lf 8486403096093294919738) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 1130517866820010022) (lf 7449747535) (lf 7449747535)) (node (lf 9076843046387410583718) (lf 8191264172823892541452) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14026940557) (lf 12483387450) (lf 1044953874765119568) (lf 14026940557)) (node (lf 135802102669463) (lf 954873079279550536) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510599237781) (lf 1071978764957499486) (lf 121510599237781) (lf 121510599237781)) (node (lf 811059) (lf 6493974572352735019030) (lf 811059) (lf 811059))) (node (node (lf 120407194837147) (lf 1117019160754192486) (lf 120407194837147) (lf 120407194837147)) (node (lf 55531042021443) (lf 1117012562409111638) (lf 55531042021443) (lf 55531042021443)) (node (lf 9224371956933029675210) (lf 101166210138120) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 210014640652382) (lf 828755800259641370) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10625756950164884652048) (lf 123156845821996) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 128107132035271) (lf 1130511268005314572) (lf 128107132035271) (lf 128107132035271)) (node (lf 123709890961569) (lf 6493920523659648335884) (lf 123709890961569) (lf 123709890961569)) (node (lf 3391803) (lf 7674701309857208188966) (lf 3391803) (lf 3391803)))) (node (node (node (lf 80999653353768227677749252) (lf 3252619) (lf 127557308973136) (lf 80999653353768227677749252)) (node (lf 1062946280693907596) (lf 126457259802696) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040845519) (lf 1130511270421233712) (lf 16040845519) (lf 16040845519)) (node (lf 61030076604459) (lf 6272586620770541846548) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14161207443) (lf 704519) (lf 14161207443) (lf 14161207443)) (node (lf 34638576115739) (lf 9150620998433449492552) (lf 34638576115739) (lf 34638576115739)) (node (lf 103367511432038939215151174) (lf 999876089398525960) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147479) (lf 828759098526138390) (lf 8121147479) (lf 8121147479))) (node (node (lf 51129237069837) (lf 116558702215196) (lf 51129237069837) (lf 51129237069837)) (node (lf 125907840344261) (lf 1026943867457142880) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305051) (lf 999895880608120840) (lf 15101305051) (lf 15101305051)) (node (lf 3514795) (lf 8781650062872800903194) (lf 3514795) (lf 3514795))) (node (node (lf 1400995) (lf 954857686116761644) (lf 1400995) (lf 1400995)) (node (lf 58829979607107) (lf 1130525562193559572) (lf 58829979607107) (lf 58829979607107)) (node (lf 6778806307) (lf 8191029985643268849676) (lf 6778806307) (lf 6778806307)) (node (lf 3293511) (lf 828759099868315690) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155659) (lf 3195211) (lf 7969885246033140170794) (lf 155659)) (node (lf 1417379) (lf 8265123224305089069100) (lf 1417379) (lf 1417379)) (node (lf 113813212455107) (lf 1130496975025029142) (lf 113813212455107) (lf 113813212455107)) (node (lf 15504007363) (lf 7010456379322219577356) (lf 15504007363) (lf 15504007363))) (node (node (lf 112710479126669) (lf 3473785) (lf 127558248497246) (lf 112710479126669)) (node (lf 7449485359) (lf 119860458373196) (lf 7449485359) (lf 7449485359)) (node (lf 53331750395977) (lf 1130525564072607792) (lf 53331750395977) (lf 53331750395977)) (node (lf 13355929156955920744490) (lf 6493974571253223391252) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 5704425477) (lf 14630871130) (lf 5704425477) (lf 5704425477)) (node (lf 11584834534455803985946) (lf 8412670172889455689804) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 53332287348821) (lf 747678904554258440) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986798679) (lf 1044931880639922198) (lf 7986798679) (lf 7986798679))) (node (node (lf 85837127663781805736280084) (lf 126454307012636) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125908377247941) (lf 1117019159479009382) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101305037) (lf 108863999754248) (lf 15101305037) (lf 15101305037)) (node (lf 3244301) (lf 1044926383752790048) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335435) (lf 3359063) (lf 7969876242132420296752) (lf 1335435)) (node (lf 819750800901554310) (lf 116560447045686) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 100344827939109294114947140) (lf 1130511268944838682) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1062977070778040516) (lf 7969741114352389636108) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 1187975) (lf 3473791) (lf 8191327250706466537534) (lf 1187975)) (node (lf 16040583343) (lf 15435874390) (lf 16040583343) (lf 16040583343)) (node (lf 1008921229322190992) (lf 1130525565012131902) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1957999) (lf 855785094202769428) (lf 1957999) (lf 1957999))) (node (node (lf 100065692762246) (lf 954873077803057163) (lf 100065692762246) (lf 100065692762246)) (node (lf 105015911309487) (lf 9150593979034708475980) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510288969) (lf 855766396733407240) (lf 6510288969) (lf 6510288969)) (node (lf 136905775325369) (lf 7453367393773962166294) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1302559) (lf 9150503880653881835548) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768159698950) (lf 137999446966280) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 105784551419033653416149022) (lf 936856480001851400) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522841) (lf 8191210140623480274976) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1220741) (lf 3490145) (lf 1071984266475061296) (lf 1220741)) (node (lf 90068884532267570048622602) (lf 109963645616186) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130305886822541) (lf 1130517866417356832) (lf 130305886822541) (lf 130305886822541)) (node (lf 128108608413863) (lf 891813890684928012) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 2214731789) (lf 1008900883591462956) (lf 1044946177512521798) (lf 2214731789)) (node (lf 1499191) (lf 136354877866086) (lf 1499191) (lf 1499191)) (node (lf 51132995510293) (lf 1130525565817438282) (lf 51132995510293) (lf 51132995510293)) (node (lf 7449747505) (lf 7674737328758622568468) (lf 7449747505) (lf 7449747505))) (node (node (lf 1261056276323008520) (lf 136348502523990) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 13356277955) (lf 8486511196778003169364) (lf 13356277955) (lf 13356277955)) (node (lf 52232909905995) (lf 792721498568917000) (lf 52232909905995) (lf 52232909905995)) (node (lf 2105595) (lf 8781623039076013375510) (lf 2105595) (lf 2105595))) (node (node (lf 12819095707) (lf 1008892085552283676) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852101) (lf 138004682096648) (lf 48933703852101) (lf 48933703852101)) (node (lf 12986944728738600452128) (lf 999917870841004040) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3195179) (lf 828755801064947750) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1138699) (lf 3506539) (lf 972886383511928902) (lf 1138699)) (node (lf 90673421238059478307651596) (lf 1008908577555529786) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7449731143) (lf 1130500274902138922) (lf 7449731143) (lf 7449731143)) (node (lf 136904835915977) (lf 5903633724897170210836) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1543675923) (lf 102263910383674) (lf 8781650096957661364312) (lf 1543675923)) (node (lf 1107989974287311014) (lf 1035937872303800392) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 972894631594852500) (lf 693631310173929480) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2023635) (lf 7674566193072293806102) (lf 2023635) (lf 2023635))) (node (node (lf 120409073868947) (lf 7822194192156302082076) (lf 120409073868947) (lf 120409073868947)) (node (lf 55531042021381) (lf 125351439925334) (lf 55531042021381) (lf 55531042021381)) (node (lf 1810525) (lf 999890383049900040) (lf 1810525) (lf 1810525)) (node (lf 17249009888) (lf 1044928582373425178) (lf 17249009888) (lf 17249009888))) (node (node (lf 123156108132508) (lf 900814489246040108) (lf 123156108132508) (lf 123156108132508)) (node (lf 128107668971721) (lf 1130534357749841932) (lf 128107668971721) (lf 128107668971721)) (node (lf 141302345375905) (lf 7453151215494289850380) (lf 141302345375905) (lf 141302345375905)) (node (lf 3277119) (lf 7969885243834116915238) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 548899) (lf 3375437) (lf 882806693846089776) (lf 548899)) (node (lf 1876141) (lf 8486511174787770613804) (lf 1876141) (lf 1876141)) (node (lf 8043708269824413548682) (lf 1130511268676403222) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13134604257418382426180) (lf 7969687071156861091852) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 112711552966797) (lf 3219847) (lf 7969876249829001691198) (lf 112711552966797)) (node (lf 4228243495) (lf 13691076684) (lf 4228243495) (lf 4228243495)) (node (lf 6510223433) (lf 138001998348358) (lf 6510223433) (lf 6510223433)) (node (lf 7315742797) (lf 7305631310497920057364) (lf 7315742797) (lf 7315742797))) (node (node (lf 10537312389) (lf 15301927012) (lf 10537312389) (lf 10537312389)) (node (lf 137451705688234) (lf 981896874993303628) (lf 137451705688234) (lf 137451705688234)) (node (lf 53332287348809) (lf 882786895388639240) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130743) (lf 891813891356016662) (lf 16712130743) (lf 16712130743))) (node (node (lf 121506840682651) (lf 900805693153017884) (lf 121506840682651) (lf 121506840682651)) (node (lf 8412670172896167502018) (lf 138000118751274) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14832738461) (lf 122058139484168) (lf 14832738461) (lf 14832738461)) (node (lf 3162383) (lf 1044931881311010848) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597603) (lf 3490135) (lf 1044943977012838448) (lf 1597603)) (node (lf 8486322024707295297670) (lf 125356540198966) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510062301387) (lf 1130525562596212762) (lf 121510062301387) (lf 121510062301387)) (node (lf 61029808136231) (lf 7231889365801174908940) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1302667) (lf 10469212171) (lf 1071984267414585406) (lf 1302667)) (node (lf 3288702993) (lf 125358956118106) (lf 3288702993) (lf 3288702993)) (node (lf 5839167571) (lf 1130512371275055172) (lf 5839167571) (lf 5839167571)) (node (lf 909391) (lf 999900282278887444) (lf 909391) (lf 909391))) (node (node (lf 1543675913) (lf 1026930672914726923) (lf 1543675913) (lf 1543675913)) (node (lf 105015844192414) (lf 1117004865827848268) (lf 105015844192414) (lf 105015844192414)) (node (lf 136904298930389) (lf 972859988789870600) (lf 136904298930389) (lf 136904298930389)) (node (lf 136904835801273) (lf 1044942875756363798) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6375612447) (lf 8486457122796149047324) (lf 6375612447) (lf 6375612447)) (node (lf 927851487757353094) (lf 12348989448) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 123160269373598) (lf 936857579513495560) (lf 123160269373598) (lf 123160269373598)) (node (lf 3277083) (lf 7969876233336327274528) (lf 3277083) (lf 3277083)))) (node (node (node (lf 73735) (lf 3424613) (lf 936853188446388286) (lf 73735)) (node (lf 6862972516324592599178) (lf 119859250413626) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898132620) (lf 1130496976098770982) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 135805726941383) (lf 7453340366678639755276) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 3288473609) (lf 12214919222) (lf 8191327255104513048646) (lf 3288473609)) (node (lf 11437512784544503578662) (lf 8043699260418551283784) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 102762974726248130400518164) (lf 1130525566220091472) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1657385143260282928) (lf 7969903248337021779988) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 50031738740763) (lf 119856096428122) (lf 50031738740763) (lf 50031738740763)) (node (lf 13624729795) (lf 9150611997831264501844) (lf 13624729795) (lf 13624729795)) (node (lf 12765570287955625000986) (lf 891800691847462920) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 2105565) (lf 6272613645666841002010) (lf 2105565) (lf 2105565))) (node (node (lf 14966841503) (lf 8043618180232095678508) (lf 14966841503) (lf 14966841503)) (node (lf 12101460469257547055112) (lf 1130488178260787212) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 123710025179345) (lf 1071978764487606280) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375405) (lf 891813892429758502) (lf 3375405) (lf 3375405)))) (node (node (node (lf 614411) (lf 3441009) (lf 936859785516154954) (lf 614411)) (node (lf 130304007577771) (lf 1035930175990972474) (lf 130304007577771) (lf 130304007577771)) (node (lf 14966989007) (lf 1130512369530224682) (lf 14966989007) (lf 14966989007)) (node (lf 128108541542600) (lf 7010438369321756573716) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5570224147) (lf 13422911560) (lf 5570224147) (lf 5570224147)) (node (lf 16711622839) (lf 981894677043822664) (lf 16711622839) (lf 16711622839)) (node (lf 52232775720983) (lf 792710503452475400) (lf 52232775720983) (lf 52232775720983)) (node (lf 137455464104146) (lf 828753600967917590) (lf 137455464104146) (lf 137455464104146))) (node (node (lf 8043618171440365453450) (lf 8412490002516081475612) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 112713432342723) (lf 8412724223781565628506) (lf 112713432342723) (lf 112713432342723)) (node (lf 6241869853) (lf 999892582073188360) (lf 6241869853) (lf 6241869853)) (node (lf 3227907) (lf 936849887898239002) (lf 3227907) (lf 3227907))) (node (node (lf 1335331) (lf 8265060173910305767468) (lf 1335331) (lf 1335331)) (node (lf 1044953874766045382) (lf 1130494775867523092) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 9445746397716005126304) (lf 1044916486805815308) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3178821) (lf 7969930279830390702118) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 999900284157935664) (lf 1204357)) (node (lf 1368103) (lf 1035922479409578028) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 1130525562327777302) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 128108474425541) (lf 828750301761896460) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 7527046286980976582794) (lf 3441021) (lf 7969885257028256448574) (lf 7527046286980976582794)) (node (lf 11879702695) (lf 123159530176596) (lf 11879702695) (lf 11879702695)) (node (lf 123709085573321) (lf 138003608961118) (lf 123709085573321) (lf 123709085573321)) (node (lf 892973) (lf 828753600833699860) (lf 892973) (lf 892973))) (node (node (lf 954848892909928580) (lf 15436177510) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4094124077) (lf 1117004865827684428) (lf 4094124077) (lf 4094124077)) (node (lf 5973401673) (lf 972858889278226440) (lf 5973401673) (lf 5973401673)) (node (lf 206716307161204) (lf 127555698081814) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 121506840682645) (lf 9150485866255372320796) (lf 121506840682645) (lf 121506840682645)) (node (lf 8412670172895966150788) (lf 138003608412254) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6510338135) (lf 891817184522125320) (lf 6510338135) (lf 6510338135)) (node (lf 3293455) (lf 936849888300892192) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1409359877) (lf 3473755) (lf 8191291214212866113584) (lf 1409359877)) (node (lf 162730942447624) (lf 7527172402059630149686) (lf 162730942447624) (lf 162730942447624)) (node (lf 130305886871749) (lf 1130496975696117792) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407277777123) (lf 7969759128750899150860) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1433735) (lf 837764098019508268) (lf 1044943978355015748) (lf 1433735)) (node (lf 11879694508) (lf 125359358771296) (lf 11879694508) (lf 11879694508)) (node (lf 14698586323) (lf 1130514570432561222) (lf 14698586323) (lf 14698586323)) (node (lf 7449960495) (lf 8191210134026410508308) (lf 7449960495) (lf 7449960495))) (node (node (lf 5972877321) (lf 1008918473160097803) (lf 5972877321) (lf 5972877321)) (node (lf 1597507) (lf 1035944469373567060) (lf 1597507) (lf 1597507)) (node (lf 123159866671304) (lf 720660604922314760) (lf 123159866671304) (lf 123159866671304)) (node (lf 1121531562716496056) (lf 8781541974282720559126) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 4228112407) (lf 1008892084881113116) (lf 4228112407) (lf 4228112407)) (node (lf 1035941177349128326) (lf 138001997414408) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1843297) (lf 1071965570347876360) (lf 1843297) (lf 1843297)) (node (lf 3178785) (lf 8191246169420499304480) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1237127) (lf 3359079) (lf 1071961177267748926) (lf 1237127)) (node (lf 837765199679471754) (lf 12483117114) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5436465227) (lf 1130511269750145062) (lf 5436465227) (lf 5436465227)) (node (lf 9076870068535266394310) (lf 7969885229540465754124) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5436219409) (lf 954863185621057590) (lf 1071984267951456326) (lf 5436219409)) (node (lf 135802505339063) (lf 9150503904843137646664) (lf 135802505339063) (lf 135802505339063)) (node (lf 121510330785989) (lf 138004280311896) (lf 121510330785989) (lf 121510330785989)) (node (lf 974947) (lf 1044953870738587668) (lf 974947) (lf 974947))) (node (node (lf 85232590957989897410068490) (lf 1117015861950873696) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235375299) (lf 1026940568519524438) (lf 15235375299) (lf 15235375299)) (node (lf 122610245066955) (lf 127554086502408) (lf 122610245066955) (lf 122610245066955)) (node (lf 7986864191) (lf 828753601236353050) (lf 7986864191) (lf 7986864191))) (node (node (lf 6509830173) (lf 116559775957036) (lf 6509830173) (lf 6509830173)) (node (lf 119310502125765) (lf 792710508083281932) (lf 119310502125765) (lf 119310502125765)) (node (lf 123710025113761) (lf 5903624713299868942348) (lf 123710025113761) (lf 123710025113761)) (node (lf 3424567) (lf 999900283486847014) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1663115) (lf 3359091) (lf 1071967774337515594) (lf 1663115)) (node (lf 11879686285) (lf 119860189937736) (lf 11879686285) (lf 11879686285)) (node (lf 16040714443) (lf 138004279935018) (lf 16040714443) (lf 16040714443)) (node (lf 61030211084363) (lf 7674521155976508391444) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 10403094675) (lf 14228185172) (lf 10403094675) (lf 10403094675)) (node (lf 34638710399003) (lf 1026930673317609544) (lf 34638710399003) (lf 34638710399003)) (node (lf 65427317907527) (lf 909804095508938760) (lf 65427317907527) (lf 65427317907527)) (node (lf 2023543) (lf 8191102048734865047574) (lf 2023543) (lf 2023543))) (node (node (lf 18143888236557) (lf 102265050841116) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907840311491) (lf 1035947768177016922) (lf 125907840311491) (lf 125907840311491)) (node (lf 6241820749) (lf 891809487940616200) (lf 6241820749) (lf 6241820749)) (node (lf 3350935) (lf 8191246166121964421146) (lf 3350935) (lf 3350935))) (node (node (lf 3422904355) (lf 8043735273822407524396) (lf 3422904355) (lf 3422904355)) (node (lf 50032947060803) (lf 1130512368053829652) (lf 50032947060803) (lf 50032947060803)) (node (lf 6913040483) (lf 7231799293808627335180) (lf 6913040483) (lf 6913040483)) (node (lf 3211591) (lf 1044953871946547238) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 7969849220534656024624) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 8043618185729653817398) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928820162635) (lf 1130496975293464602) (lf 59928820162635) (lf 59928820162635)) (node (lf 130307766132933) (lf 7453205258689818394636) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 253963) (lf 3359103) (lf 7969930293024530235454) (lf 253963)) (node (lf 12819226795) (lf 136353669906516) (lf 12819226795) (lf 12819226795)) (node (lf 123709085524113) (lf 1130512370872401982) (lf 123709085524113) (lf 123709085524113)) (node (lf 15906676941) (lf 828759098391920660) (lf 15906676941) (lf 15906676941))) (node (node (lf 47830836371475) (lf 16644104312) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564735) (lf 9150566957436944203852) (lf 1564735) (lf 1564735)) (node (lf 6510288981) (lf 720658405899026440) (lf 6510288981) (lf 6510288981)) (node (lf 141303956299993) (lf 8191210135125922136086) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 990879889489084564) (lf 8265060165114212745244) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 56630687883331) (lf 137998641561608) (lf 56630687883331) (lf 56630687883331)) (node (lf 6376087639) (lf 127556100014088) (lf 6376087639) (lf 6376087639)) (node (lf 3293463) (lf 1071957877122252832) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 1044953872617635888) (lf 4630683653)) (node (lf 58827831877675) (lf 8265096208204882935862) (lf 58827831877675) (lf 58827831877675)) (node (lf 130306155323589) (lf 1130511269347491872) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407277777095) (lf 7305703363693911605260) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1695919) (lf 11543863340) (lf 1044949475913236548) (lf 1695919)) (node (lf 11879678096) (lf 126459138850916) (lf 11879678096) (lf 11879678096)) (node (lf 14698569875) (lf 1130525565549002822) (lf 14698569875) (lf 14698569875)) (node (lf 16040706222) (lf 7453367392674450538516) (lf 16040706222) (lf 16040706222))) (node (node (lf 5972959241) (lf 123154362794070) (lf 5972959241) (lf 5972959241)) (node (lf 5570617411) (lf 8412697198885266473044) (lf 5570617411) (lf 5570617411)) (node (lf 1117015867454554312) (lf 909811792090447880) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 893021) (lf 8191291199919214952470) (lf 893021) (lf 893021))) (node (node (lf 10805829783) (lf 8412697168098940895260) (lf 10805829783) (lf 10805829783)) (node (lf 40136939708425) (lf 138003205521416) (lf 40136939708425) (lf 40136939708425)) (node (lf 53332689952801) (lf 972891874627551240) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309863) (lf 8191327234213792120864) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4899020805) (lf 3359083) (lf 127556503666756) (lf 4899020805)) (node (lf 59926672416811) (lf 900822187169611834) (lf 59926672416811) (lf 59926672416811)) (node (lf 5302214727) (lf 1130522264866586662) (lf 5302214727) (lf 5302214727)) (node (lf 9076870068535266164902) (lf 1044946173620207628) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11879587985) (lf 918836587893719098) (lf 8781623070961850581072) (lf 11879587985)) (node (lf 105015642742935) (lf 9150539933640156676168) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311307415701) (lf 1130534363252768862) (lf 119311307415701) (lf 119311307415701)) (node (lf 679987) (lf 828750302432985110) (lf 679987) (lf 679987))) (node (node (lf 102814874558611) (lf 136348770959466) (lf 102814874558611) (lf 102814874558611)) (node (lf 46734412161093) (lf 1026943867054456918) (lf 46734412161093) (lf 46734412161093)) (node (lf 9224371956933029675162) (lf 882796790993436680) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 210014640652350) (lf 7010528444612839030810) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 123705863954589) (lf 125355869110316) (lf 123705863954589) (lf 123705863954589)) (node (lf 128107668906183) (lf 1130512367516958732) (lf 128107668906183) (lf 128107668906183)) (node (lf 123709890896033) (lf 828743704692031500) (lf 123709890896033) (lf 123709890896033)) (node (lf 3473723) (lf 1044939578295173158) (lf 3473723) (lf 3473723)))) (node (node (node (lf 81000833945388945089052676) (lf 3375481) (lf 1071971072872398928) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 13422641224) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297862) (lf 1130512369932877872) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 58830516477995) (lf 7010456383720266088468) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 14161240211) (lf 1106006) (lf 14161240211) (lf 14161240211)) (node (lf 34638576050203) (lf 1117002666804592712) (lf 34638576050203) (lf 34638576050203)) (node (lf 103367511432038939215151126) (lf 127552744161288) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147447) (lf 7305703369191469744150) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143888187405) (lf 10469687324) (lf 18143888187405) (lf 18143888187405)) (node (lf 112713432342661) (lf 1035951066711900256) (lf 112713432342661) (lf 112713432342661)) (node (lf 14832853205) (lf 127555160375304) (lf 14832853205) (lf 14832853205)) (node (lf 3547567) (lf 828753601639006240) (lf 3547567) (lf 3547567))) (node (node (lf 1859747) (lf 981879282807259180) (lf 1859747) (lf 1859747)) (node (lf 99739700883462732043010058) (lf 1130534358286712852) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7181492323) (lf 6125012663782550487052) (lf 7181492323) (lf 7181492323)) (node (lf 3342663) (lf 972878685991010346) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p41664 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b843a2911110ed49163b0889f8e8a444444f5243a1ea212a920ccb92472333a898d131174d475e30886e123ae212a91fc0dd247b010c048523b911e1f1a91cc479243d48de3558a16a46b06a40bb9233814601fc918c78f111a1e0a917c73d0d5629ba89ec46b227948b62318467196d1dde3ff80a30eee1e62915c77124531e4c051522781460e8c3c9922590fa1fe2911c1ef04ad44f6038873b2279488619e84f9074d487e39d85b4a43b18bc1d1521ba3520a7c90cc02b04ad485e8f88c38a42b1cec2318467242732048a98c7e939f01cc4e75211a2a632fa907c0e501d6230c60f520d80ee482e23580c0a40b0a8c02c82d3236147b6151805903f647b490081cb03824812904c87d0f35481e3cd887d0f2548166058bb1240704cc61d5201854647aa8ffc6c7177547f60d881b5182d47ee035806d183d47e606b80cf177547de60f81b1180d47d60388195237947ce27c8120a3db0b4c11347af90d21eba8d1c629074d1dce39e82d306590cbe8f6877304ee322c1978059054607ec8d18226a3e306348e151ef8462322a8f6c77323ce476c62691ed039630640998bc6a3db1dcc8ec91e6a3d71cf419851e9911e1eaa8f3c7490e7a09f403a829f23c946b605491aca3cb07f412b51e388ea16d28f0c88d0fe9477e22c8055036a028c3c787930ed21dc440987f90922164c1d051dd8f56223c3c851db8382476639e91d385320cc23b9c7731935202e051880b0f6d470e39e873b237f01cc0b651b7a37e05dc0388be6a3431cf48cfc1c1066123161188c649187071c8d4412381ea048a3cec79d10d21ef23b9c8c30ee6475463c874b0e7a0cc405480af038e070415a8c8b04ba2f9c1618043033e0242461d1b705a6467a3b9c7730e7a46841984773a3a61cec46288c32386475463c80a9039e072c0e381c119be306461980eb0ee633248a98cc109f227fa8ebc8a110ed475639e91c980ea472289ec43308251efe03b913c8eeb1dd43df51d38e961d1c39d80a9015e02f40e781c70382337c6198c4d0b3e16542a491bf1992104c4b48a01034210cc2f751d19146473e44a8860a39b0b5409151cb8f7e028c3ba8796939f1cf439d89cea3930a7c12951c3a38630cc0d88c191936471e39e91c585aa0cb28e1d1c3189a069c39e873b00e605b40b8818b01f62ffc60c812f178d470e0d3873d0e7606a40d58c331832470603989cf81f605c2405c88d0f1d1dce6198c4d237e46ec035874b0e7a1cec2a48a0b139e09044b581530342067c3d587af008202543b6877308321e4440583ff01460cec06a8cb5088233528dfc17302ea05dc5ff8be7237b010404851bb8e76119423091b99982454c66451b78e7a0cb28dac73d015202ac19a51b380b20a8c8d8c1fb044d46be02c82a303f608a2438c8a70d9a1dee3bd8870a35b02ac19850f78df21d7c87b8714a357120422451a98e7a1cec8d3c07302e1469623c85b4a1f31be487c51a385a6326a8d0c2a3233f0a64645832f98ca08c45e3432d865e02ec196519d86f61f662c584e28eff1dfc3ec420384061bba8cdc5310efb199c39847198996208c38c877d111146662ba81d70b89465e37d8714a32b21fc3c0c781113e464e37c8760a30b073c8c28330a2fb1d142e3917d11254646387918f85de1cd28c6c10322ed462e8a180309087171437a84af1086207c265518983fa010c10a51878e0a1d828c2c0bf0b65460e0e78332a303170c8bfc81d22fb2254420517b817e0cca8bcc5810ea545de17782c4903f221440f47a58efa1e928bac047042945ce40d8831914220c28b8c0df05691de63bc87d705a121ee2a786e1106a221443d516f9036209e450882686231cf4188516d8b1e021c0f081a0a2d708141508250a2d31c2c289811d09fd459e14e8250a2cb162c34f83870891458e29787650e6145863ae86cb113e2284435515f8b8612ae44188851085128625080ad09554576313875109c5456e37a8509095e13228acc017005a0e428abc1fd06294556188831500ea07f414f8250a2470d3c891515380ee11cc1a78416a2a31d9439c514f8eca19d218ac73d0629453605680bd03c9452e1e08db4875f016c1d747fb8ff621a43ce51498c72190c3775147816602e401851458e8a213c4428896a28707fc377514180b611cc1d7513f80ee2f0489ec475082d44ee02d87310e1a0eda89cc1bf03c544de2c3844ea26b1c3439b51338b2a171a898c5412232446a897c0f5022d07b62c3845283cf07b405481e6a25b14cc39c512b8d461d4a894c6750cde1c3439a87470ddd449e06f82bca24b0a6c360512380ee11cc20751218bce177c3a9511f8baa17343a9511d88de12a405485b0a2372ee42a48bc0a22f01dc1a491168b5f11b402d83d5068e0ec22d5c5af017a16aa88cc1c30bae11bc2d85117885a11ac20751158426082c01851138b1e1d4a888c8a11121443e1508252849f0804127510d8d1e0fe4342510b8de21c5c30891099102213644a884c8fa71d143e988731131441e35191058b0e1d4a881c6e7038a071c17451018ada0fe42a950ff8ad2153a87ec0f901fe067a24fc497093e030287dc6f10df2198435390f98e2e1d7c87bc87f21eb228444f50f381fe05aa878c6ed0dce197432b82a5044d43be25c84bb006143b6100829d045d43ae2b48593096a153238ac6f10e29) (q (ReplayFast.packedGroup 6 0x28a8eec2ff014647740a852c398ce0bfc63d52c180ea4a5a95fc73d00ea4ab2954c12f25514af606680c5187248f45e852bb85fe090a95cc569096a164c2a7527b81be49ea95bc73d256b071c8e9527b939e1b8c8ed92a105d9308e03682428f8b4a045f587c524f6308a119d28504664a34443527b939e01cc3718749037a47c493d82ed252e09f4959c0df25414a16378928482db01cc3a5873b0e7a0a5c15a80a901b605b4958d1a901ee06923e2cbeb00e64a0439d873d0f8a308c0de816d03160b141778ac88f8b1bc45f589cf00e64a0439d873d184606f40b6818b250a221c43987c513c61b8c1588233042e0bb48ed92af97e604bc60452ad852a095a94bc73d252d4aae45187dd912a1f72954c1391805308e5f589cf25021b8c39e8c2305d20bac0e3929b85460cc2611cbeb139e308c4e7929aa54f308c94dcc03025e2fb61618bec984704e409982c317d12fae94d8c2317d54a9640c92a38fd61e323c5c7cd107a1e2a950c29705794a7e06d929d84ee0ad2611c2c3184548f603880db04ee48f294dcc23174a4a04081874b025e04e46008c1b037e0b6460e82311842037c0f181a3253309dc15f529784020a7412b528b939e4a2a94acc170eb63062949c297044d4a4638b928f8e8a220444a8892a51b21cc3e2480b90160772945c0bd0392305c3ad92898d7e3062940d27525011c6637884b10a4a15ac38c5287852e46c2942c6f90e2d4a0639e832d191a49f4161928098bf317c6285283914620ce44a8832a5032fd40978bb291072214441527f8f2e028a93ecc25139e303293dd1db23cd49e641788491151207644a881ca4ef095c63552758e7a49be9378a56a4e730cc938c75b185d49be1908a32a4cb1c0c2cb8760a4c732842318caca4ab01cc39e825504a600ac05d91a8a4a306f48f849cf838a273a927c0730e761cf407b819102dd48de1608321060947d606c91f4a41f00ac00b8214a3f30a9c8f9c4710d7d473660f867d185500fe8f6803f18a608c45d8511ba2362e928dac47d0d7d274623880c092c3014463a8c6f241e06e48f9403f807e317c8e682c312c11da63b4833492c30a9c8f591a10e961cec39e819f23f2016416991b5066a089c05781cf003202444e8896b12c225a408e859f182d47e66028c35025a2fba8f5c73d03960b5419a51cd98be0a9c39e91bd838e0cc289fc2a70d7d44c605480af237927464e89131179605d45e7513182fe05dc5f549d197da306c0bd8bd08f93015c0e591cc8f7b0b0c5cf409f88aa1afa01fc03f054e027c3b4c0bd0d7d027e01f82a723d500fe050809f034e0a0c02991d50e761cf43b48a0b13a208c40a785a117562f145d281f1235209140158017005a039407b87c9042a44fc5cf887d0c462ee43b78bb5067600fc00847698142069c19791d50e7a44c48e391f9243601cc3b487bca437493c60081a9180547e60509131034e273c93181a924a9471e0d38c37035206ac60f89cf180d44c6050832f23aa471c8d080b1017e49943dec67d0462069c39d8ba3177206c420b8ba5005a46a235cc0530f2a1ef405186b9043d028615480a08edb02f43b4c0bf066102861978c5f046202842318467238902861978c5f014208c40698053050e47b43b48bab00da028c3c8876d0f8e44c414382b103e201b439d86e90dc6091433e8bb9238a454c3178661246d44c60f8806d050e09648f382450cfa2ee489e91fe8ed31cf403a829f04a609c48f342af8e7631c48a98c6e8143317c197925524ce0a1c39d81c1234202ac05880bf053e078c0b980a1055e479c04791f108261da490d80cf23f22eac5d291310cfa2aca90dd1fb24dd1da68fd8c2b18262ee407580cf24a1028639d809d01421174231846908ce471490d87690f061dc46619119198d1dc639d841324a6106401a807e855f1cf419682c723420a7c05f80b100a60a1c39d82af07e6105c92b802d118647ec05187930ee21eec1188bab238a49b60f8862f043d0abe1578231177147de43e87ba855f05cc8d0829f017e07049338053050e01bc93691f123ee19f4157926f84622e8c5d280eb24a10abe39d80cf23f22e9489882af14154946029873b01461e44118876d174a16d43d5911b02a547de603920f24a247da936c06f02e60704029828724d2028c3c8876d0f8e49b4603920f23ee062c935526d80de0a1c0f8867d0462091412e8b9aa4d7301c5f8812f175549a606780c91735499e0e582d524c149961188baaa4c708c45d2526180ae04a292ac231174d486e02982870f1e028c23184670462471639d8bb922a62eda62fc73d238a47b490d9255065e1cec6028c5f035606e461a8c612232498a90dc73d00ce01ac0368c1d189e071c90d5255819e2ea262fd1ed180a4954197925d050e1cf439d9261186a07048d080ab017e0cb416392070b6a07ac63084ef18be178c931c6c718b949860998ba8a4bf19f462d525d8e76118c2338c5b22a63162903c0510146481c090525581ca03ac92a525b81ae028a3edc8a10fb5496607085e303d5495e06780c923f244f45cd525591863072929c73b00ee454c2098bdf086632e28fbc06f0e7647dc60f80a30f221db43d581530a9216d463a5251a3aa033c5d5524f835606c460d524d89de2d6a925cc5b0c5e32da924c88f0f09491e39d8c1d185618bc8a98c28a223) (ReplayFast.packedGroup 6 0x4b0490e9247253207ec02f80bb016a089c64d82d90266306294cc05f23622fb402f92c123f6069c02786af01461e5443487e703a20b1c19286ab17d60bfc63482d9254d491e02f924702663032916d22d1982117c66452898f1e028a93bd13d1941491e64682d92361487697e828518d5017e05e80bb0d7e017a908cc890c7e31fa5eec2ff14d1287639d846108ca328435cd153193d017e35c81cb00be1fd63fa8291052631523facc65051e32b202fc7f50d7206fc0e58a1d017602bc39e805f18ca31346568cdf17ba303e8f28c7897bb2fb4619806b034e013c8dd80a30f22223c3e387ab017a02a4057873b05fe07c41218259236e05440aa800d0002152466491530826105c6608419069248d465a8be7077e44f48ef8cd480bf1fd435c81cb143a2fb439d805f18c2329c6178bdd18ea0bfc607846308ce32ce9088cc6981f2f7463a81f117da30bc03581a7017a02bc027873b01461e443c9888f10fa1f1c3fc82490cfa331c8a98417197e0cdc1a4862f17d34bcc6594bdd817602bc3b8c73d23c9017e35c81cb0ee2017c98480bb04624b4a02fc77117da017c5c5cc1d046230823b8c4690fea2fb40d380bd015e013c39d87710f8a4afc8fd8c1f239a028c33e9153082e1e4c9238c29066e0d2443e8c270ff24bca3b8c6b9037e072c3b8875b18791dc623487f5034e013c03580a300be1e3c44687830d72072c3ad806b017602bc39e8c6b04a609b412c92ff17b505e63ad8c6a80bf11a43fa81a7009e01ac051879310fa1fe43c8888f100e1f1c3d5878f111a1e0c35c81bf039602f4057873b02f2454c209841708320cdc5c58349090244f45f48bdd00be2f7c0bb877097bb01ac62b8bd3007205dc03f405f80d6013c31783a300be0efc91a8bdc97d3013c61a8c41187e2f3631792f2971702bc05e873b0d72072c0df8469034e013c03580a30f22223c3d587c7100e05e420b833722a61e4c43e87f9171630d46238c41078648725c5c6b9037e02bc39d80bd039611a40d3804f00d6028c3c8888f0f561f1c4038179082610648a9878f111a204c3ad8ca3193e16fc1e1849082f301ac23481a70e761cf43f2875b18aa49dc5c88ca10a9219f453682450806101417c83010eaa05e23f2c73b0e7a1f9461e4a1f8cfa29b23fac6b9037e072c50e8bed01761cec39e80cd019e03140688c1b187a312c6268c3917a2311c136913d186e1f9662182ff0cfa152453646b98d7202ec057873d0fca479460347e58d7202f405d92890d7230141448a1d182e4b643f28bed180201ac5c581a70176013c39d873d0fea304c2a4867d14da1d543ad82f9060230348d08c03019a028c3c8888f0f561f1c4038245080610140bcc69d001a0d0c1a2911102f2054a3fac7e517da300403581a7017a02bc027873b22a6104c20b8c11083200b400d8337069218bc6078039077e0e8c3fa87f70ff22234447887d0fde1dac3c983690022028c26180e9019a03145f48c03179a065408b4a1d8d722fb4371873d039e07341768c0d180230141188c09257e301c17f93051832287410e86b31441287635c81cd180a08c4604930517da30040e78c0d257e301c17f87e500d60a3c0e18c03019a069c0278a1d18321cec37486e30e7a092453787c70cc2223c8a987911826118c0514a1d839a1ae498286ab18311f9605d80af0e7a07bc0f88257180d1ae6371811902664bdc987831f05da1ae23cbc73b08c6119c97446b985960a3c5f681a7017a013c11886b92616308495f929911a21e5c60f46b984620b2c14781a7017a02ec027806b143a30e494e92e103e20bfc19287e50fce21f443487bb0d72087c9808c4c943b0b2c0e19313143a4c340a6859512ea077c5164a1d8e761cf450e8a1ea63319f463553178386073c61e530fa5ee04cc05480bb04624c5c8d0930ea62f02a405d82bd18f54c5608984e890f3225443c86e0a62702a405d8231057a321a988c1f105fe0964121530f857a30e2985cc2f0386306a50ec73d0b3e287297bc0bb017a4c2c97b530d8e761cf45158321149d4c2e0998c350386318405d91a126131d6c62a530785fe0c92982c0bd01761afa93bc0bb015e1cf40f781f124ed4c0e2db85aaa5ff00d497f53018c521b0a97fc17700f94aa695f8c78a5171d2c3a3806d00d201bc61b8bd518e20abc89e84f90bde31cc2df894097db4a2c0de89cf255204cc5f68c3aa5fb0a2c1408c7aa5f7194c36152f98cfa331a97bc6bf18c9493e01a803717a6493c5f751a3852631e2117c0bd017602d4057873b1942454c20b8c9f005e0cdc27c91a3045d4bd616391b1817602d48d852f3877e0e8a978c62904514bbe05e80bb25db190436152eb88d246ea974cc4322a63102973c0a905794b963ad8c78a5c721a43f352e1a57e30da94ec0a901760334062929d17a14b7e05480bb05794b7619088daa517273c0e38c0d01764a2a96dc25905694b6639d846108ca304c8a98c10a5af31ec1658c08a533030c0629299179d4b5607a82c48f9b20f43e652d38e7a319c968c07523c91e5e0f88797064a0bfc3ad92c718651e5e3f287e910fa20f43dd8797043e028c3148469224a46ea965d2cb18654afe0fe92bea59f02fc25452cd80ae073409252cb85fe31e23f8c87d0fe14b263f587fe84db01c439e826d04a54b1e14d86bea46348c405152c58f22))) (q (ReplayFast.packedGroup 6 0x4bcc50e828b263e15240da801d00d6013c9948cc301d6034422d80a30f1e1e443c9888d111e21f440987ab0f8e1fe40a886bf1986116c06880b3017202b423d8cb707864bc46528242943b152439d8a1d17da01dc23b8023082d4c7e8f9931ea6771cf4968531f80ae00745f6828b25e61afc0358549198603440da804f08b6028c3c9887d0ff21e4444787c70f561e3c446881300ae017c05980ad08f632dc1e192f1048632940a880e502494bc602781ef001e07c41d192f118b532960b9874b0e9209646528091012e01142244ca59986116c5f0807b0b2a12425f6c549143a48d465282ae943b1cf49688c70803b007450e82a7263e329a50ec05f0e7a4c7c1988ca6803b05340a7806b009e00745f68481267609fc14d82a7054249dc6358a1d18f6031401a825d267b48c403e4c1b804603025f6c01d00d61d2c39d8749183601dc23b8413082e106419b834908a601e499d827f054e49dc5f69322a6774bcc60dc01d0a92017c39e8ca1179f0a9c198401d8a921cec39e82ff179e008400e8023016e02e412b8c1aa66b47ac64b531f8e7a0bfc1178c74a5e711dc35f528799420a9c8f58c90979f1cf417f8bcf045e4c8291ac73d00ea0a8412b802f0e7611dc20b4bcf85fe15240a6814f00d6017c027873b08ca48d45e7848101c211c49268c71187601dc20980c5006a030420c807f04fe48c25e7c54900be1d2c39d87490fca01dc23b8413082e106401783370692114c5e780d9181a03041508c72a46b11942a4806b009e1cec652848108e249346388c37187601dc20980cd006a106491a827f0d7d493623891df85421afa652c54900be1d2c39d87490e7a1f9403b84770826105c20c802f066e0d242298079179e303461d82a104ad30360358bed81a20f0c8ef4bcf8e7a09fc14280c104ae036c63347e58e7a31c4117c0750542479202fc0bb017a2fb411780c501a2017c5e78c2d227a1afc979405f845e034406280bd01761cec39e87e50382070c99a9253250e1afc02f8c0d194e331c66f82ff143d303602f9287045e031406880bd266a494c3f281c10e761cf46068a6d194a1d6c98f4ca5a50e1cf439d8c0d017602f411780d10d7e1f940df8c1919aa2994277859719b2178c5344c0d80be02ec05e822f01a24cd435f9287018a494c3f281c1037e1cec17f8c0d195a328433e933b249a329299dc7e5038202f411780d1266a017c17f8ca32676327a02fc0bb017a017c35f87e503860704960932aa67702a41ed93378bc612a299ac7e5038607040df822f01a2031402f92c10e761cf4982928726564cdc17f8a6d14ca4ce433e933525794ce666f84f918314cde39d8ca7181a32b46518bdb09f244f498f8b5aa50f4c143f281c3038208bc06880c5019e49dc99a92bd0a924a1c6435335a6621d6c999cbe5227a333a998cbe7227a335295ed2f719914a1e11780c50fca070c05d8549253e2f9293bcca719462f6c2a49276987731d45ea8c730a9244f463847e5845e033402f87e50ee630ea3f2c22f019a03145e880d1188e44f402f92c1186e4c1462680cf18722fb405a874b0dc61f9462581cd257a4a1c0cf532f99823104916845d02ee494a996c77318d14be63ad92f8a36f313465691b705fe09640ab800b04854cae98e8c6a8f331e6405152f78eb6331a5cbc56f05fe19f42a4854b07fa091c1248401172e1d5c18d92f6a653305c2a48c12a64f33043ad8cbea64b4c94145828d193e4bec6565325a58231ac63792fb19354a9e64d92a6a3731cec8dc53238e76327c65391530a923282990c2af0a9231d298fc67d19414a9e635828d195930fe20b8c3f0692327294ad1fb254e055c0759294a54f4b2c17f92a6a63b4a9c63c5287a50e0b0c174531b8832104a98bcc3702ea2fc2989c419092108be96f822ea61f02a4985c0bb05694c2602780a30f2621f43fc8791111e1f1c1df8339074618a411481ef25b6090a97fc01904514bde0fc81f70d3a444297ac4f918254bce02f92c117da4ba63e292d9a39a30ca94ecbe117ce15248ddc67d0809468e17e82f72221326e14591a2987f1e4c43e87f9066e00bc02783bf25e20e8a60dc41718e11e5e3b98c96845f017c117879723da31ea5f4c31b22210ff614582ff001a003c0ab83fd04911e5e1178c89045e017c9778c8b0f2e30e43ad8c87039a04cc60447978386097e3ad8c86845f02f405d86bf19362fb402f92c123f6069c02791ed243a2fa498b8c3d184a2e446568c6b194e06fc3cb8c0d014603ac3c8822f111e19f42a487ab0f8e201c0ab81530806101418082f90af61d5400783450686097c1224be980be4b048f6921d19362fb48fd81a7009e1cf48dd8797014630fc3c98c1b186e21f417f8a570ff219f45f4479788c61e5a61fc1c31936017c8f692c1243a46ec5f691fb034e013c051879510d21f9c3ad930b18ea0bfc61f51bb97da017c96091fb034e013c62692cb0386337c8dd80a30f2a21a43f38c3fa5ea0c925f4c797017a02bc027873b0eb61acc5f481c31886454c20b8c41066e0d241d183bf187d2fa605e80af009e1cec6639153082e32fc19b834917d11e5e39d879708d24a72953c75b18e94a7623381c319654a668a98cc684bf097c888422f834e2874051879310fa1fe439d8ca1045e454c1638c9f248f13e49034c9b80be02f405d86bf23da) (q (ReplayFast.packedGroup 6 0x32fc2338077009e028c3c7888d0f0604a464386c7199e44f4235931b17c904a639d915319be32fc233828d009e028c3c9887d0ff21eec09480590f22223c3e3805f052e31a466788e5267e18a411481ef0d660922472c28d001e1aac124412999be0a3465f805f009e1ba4371873d18c219840f8862f043e239416382cb0252305a1fbcbcd029631d403b929718c20fdc03b82950ee1052e00e8bcd19be331c0a580cd019e03146258c8717ca476c653826d18ea19f417f92b301a2333c66f91d90d5a1ba4371873d14de018c32c83dd14bd47666308cdf0dd21b8c39e8cbf19271984607c62f14dd09b614a826c82972f34663814b194e303c3cbc79718c1303e5e68c0d87ee2e5e02f91d8829700745e68cdf08c601ac02781b30526028c3c8888f0f561f1c403814b258231d433e82ff172e09240058150829700745e68cdf08c601ac0d9804f0526028c3c8888f0f8e31840a58c750cfa0bfc0f8824882972f34630801d19be118c03581b3009e0a4c051814b07ef08c4643414b80ea1e44447876b0f1e22343c18bcd00d6013c39e829504da094c12b8be504b207bc01a934d00fa0fdc0a58010979b00749a58c0d179a47ac60780c501a247b493b4c0f981a00749a58bcd23d630ec146807725d606d4035804f0e76028c3c78793111a21f43c188130ff2324c8f68c7b2646303c651934524ed4c6e12e931a99270074975806b036a30349a58bcd23d630ec146804f01461e4c43e87f90f1e2234409805f052e31a49af8c92a6af1aa4990c3c300ee013c39d935a9927328c3b98c92a3d706d403591eb052e4d648f5829726ad47ae990828b23d64d5e3ad9356a6b74cfc1d283370b264c4e9898414a6af4bac145804f01461e4c43e87f90f1e223440987830e76454c6608c8b181e01dc39d933119aa4d1612e846b26374c6c9a651eb8eb6017c63492eb009e028c3c9887d0ff21e3c44688130e76454c6608c0f19a9315e05682bc979b4d2c00e8c5723d62f3406780c501a249dc14c9356979b00749a58c5723d630ec03b873b017e105c1a4833704fe454c97581b500d6013c051879310fa1fe45e6829917da4d143178c5e979b007461d804f264631545e68c9ca3d701dc39d80bf082e0d2419b827f22a64bac0da806b009e47ac0519321818a03443ad9330a3d71d6c3c9887d0ff24bac0278cc1196a0efc2cf83a098af4d2c02f91eb18ae033406780c501a249dc9ab8c6923b6311a62bcc0d003a47ac61d828d0e764d2c8a992eb036a01ac02780a30f1e1e4c446887d10264d6c62b8bec98bf317c6294c578f761fe403b873b181e4c8488b846b082e0cdc3568c56a6b70074975806b036a30348f58c3b051a013c051879310fa1eec3fc878f111a204c39d934b22a6017c634935b26bf1cec8a9805f0e7a303c9aec331193d4d6e9908cb8a6ab017c39e9351866231529a7c2c7066931a603b873b18d14c86146805f009e1cf462e8ca303e218bc19a82c7043d47ae00e934b181a06d4035875b23d548ae1a480db08a547ae8f580c501a24cc28f5c28b25d6013c051878f0f26223443e88130ff24d4c39d9153198201dc975805f181e3354634c46b01c6306e60d8416981f013c1e180770e76167c2ca83a109220cdc20c8414981b017c39e8c0d181e4b0494d8c6a981f30346078c69053e0a54656cc55046231ea634cc0f269601dc3b84c3b865e32b2607cc0d0e764d2c8a9801d25d606d4035804f18f2313c635829118764d3c9158c0e9877303463582992685303e3cd805f0e7a0cd41638961180e47ac6344c0da69601dc00e92eb036a01ac027873b0e92303c05f827f0826105c20c802f00360cdc1a4935125820a5c9908c6d18ce303401c83bf019e30ec05180790f1e09f444687ef06d6183410a5351981e4d4414a9354a6b3033c068935797b244f46425355803a1d6c9a9d1ef18c94d4600e92e4a69f01dc02f873d0186033c06280d11876095c01080c108d632141368be2981f00749a5875b181d4d3601a8080981f01dc39e8c0ea69715249a5934d19420a8c14c8a66a69b152400e9328a69700742a4805f0e7a4ca49a4c33119414ca63ad8cc8803b0074994934925e54ca600e934923e60074994934985360a949a3cc8704623182994d3290d7d4cd622b804f067a4cd299fc04f266b0f0c1d15329803a331c66780b308f632fc9a38ca70ee231d4994933523f94ca639e805f066a0f0c00e8cc7067a115c027933f198e115c068806b009e1fe443e879301460a041448c8718c2476c16f8c4b02664ca29a3c01d08f632fc1e1833d0166115c068806b009e06cc3b88c750516028c3c9887d0ff24cfe1d18ca58c521af200ecca5003a0a9414d827f017e02c42a481b500d61cec99f9153082644f42168417066e2f6435d862917da4d1602784652456315a5ecc0cf018a2f6262bc04f0ff20e8c1df8c57046231f29a1cc67268308c4627533f854a0a6c533531f84b64442652c01d054a0a6c13f80bf0162152439d8a6722a6104c20b8419066e3294943cc5d23cb08c46424ca5981a2fb662c823118fd299e6408a1d8462316a00ed1f30d7e007450e8bed0a9206d4035805f0e961d1c39e845508f611dc65b8ca1250e330c19a932901a20b1c07584f90b2a481c53382810bde476c6404bed8a921afc39e80b308ee47946384a1da3e6) (ReplayFast.packedGroup 6 0x2fc05983c308b201ac027873d23de028c145828f0fca313c19e826d04a60e845e982590ffe1084951934ca3df013c3c88793111e21f43d587f900c60e828e9c477017e11643c88793111e21f43d587f900c6329499f4c398172053e09281b3017e02cc035873d0056039407a825702ae054c17f931680c706cc00e806b001a0cf40ab82ff0fc9007602f873d003a018c0a780cd019e034461e91d31871471e89f8c3a829f007439d805f029e16d261ec73b1946446461e4cb18d7e0a9c6564c9382921cf40d4921b187a324616f833498831cec88c91db194529be39d8a6380ee105a52ec23118b1053e02f80bf0e7a018c00e8479029e4d72316c23118b9053e02f80bf0e7a018c00e846f029e0cc4651414f80c6007423e8c3b029e29748f686c718f5091e3c9887d0ff2298c99a414f80c6007423a8a5d029e32843b98c90829f053c031801d08fa30ec316828d015a02fc035873d0cfa091c3568a6e848f18a499a87f70572223c12c87c7048d053e00e8475017e018c02f873d269211540358063003a11f461d862d051a013c0a780a30f2621f43fc935e94bb018c00e862d08ea02fc02f873d14ba4d2400e847d0dc611e4374866100c630ec05f805f0e7a19f4537862f26a12976031801d08fa30ec316828d08ea115405f806b00be013c39e814f01461e4c43e87f90f764d540f8862f266a087c9a78ca08c5b018c52e801d0c5a4d2c9a14a638c5e1b1c6284a61850e0a44628462d80c618b452ed2c1265a31aa316c063003a11f461d847508f211bc22a806b009e1ba437186610c5a2e3452e8c4104da31ac62791db052247bc8e3877694bb1d2c3a480790842113c39e8a630d662982316c063003a115405f806b00be1cf40a68a5d0c5a3104136833118d5310695f8bd494bb007423a92bf18e118b601a842100fe1e14447881524ed018e00e805f0e7618b406680d100c6297488c923918812f461658a218cfa288252ec591248107e623784791971018e00e862d019a03140688bd100e2033c61c81f905fe030c02f873b0dd21b8c39e839b00c616c49b192c719264cc4330913d0826311c62e84390ba618bc65883e914b94d8e02c82970181018e00e847500c52f4639d8be322322f42649c39b0e761ba4371873d258e198464991191886313461a867d181d324e6618cd50cfa324a61cc73b1872446464241f98e76027488c8c3704da2f4204ecbe304da31ca031c62d01a20314067809d003a013c2379303198632145f1833d04da31cc0fc888f0fee018c35683a283f31eac3e3880703f1324e1cd86e90dc61cf46498c5ca6b7117462591b8a5ff01dc39d8475082e0d2402f85b108260bfc39e92c7250e173c24c8a4719630f141df8cb08c5b1cec00e805f23c618b297dc3c90921476603b873b082e0d2401184130e920a5c63480c101b607b2316c01d00be1cec31684550b69239615292fa8c5b476414581b3003a01ac02f804f0e76028c3c8888f0f561f1c403862d11ca07e48d28cb691cb18b447252f1852e1afa472c73b003a017c47285b4a4231aec5c4c23124210fde0d9806b07ed239623c847d198118b600e805f0e7616d48ec828b00d606cc02780a30f22223c3d587c7100e23940fc862d00b21e4c43e87f905fe007405f846f19860f0c978824304b21d5c3638c808eaf02b405f82b883f30bfc14581b300d61cf42a5854507fa19f4200824911ce091c20c869d001607e40fb82590eae05440b9831b00f644445c48043013118b647286a707364764145806b0366013c0518791111e201c3e387ab05fe1ba437186610c5a2e36925922e8c5b1a9c371839b0dd2198417f828b036601ac39e854b0a8a0ff433e8401049229bc123869d001607c40fc81f70c5a05445c68be891cb007447292ff19924cce23e8c4aa5ff007402f873b26664bfa472c8e526c6299a430c861112a46d6451875c91cb0074472829725fe46d466452ff80b24764145806b0366013c051879310fa1fe43c8888f0f8e1e3c446881305fe007402f873b0e7a4d6c99a92770c5210641fc842125fe239c12385b504b202b423e809517cd239600e936311ca33229b1d1d9051601ac0d9804f01461e4444787c70f1e223440982ff003a4d6c02f873b24ee0fe412485b503e211f4632535b80be1cec2da930388de11f466a52778e760f0c9818490a3b3007493b91d898db01dc39d8475082e0d2402f85b108260fcc0a4874b055e31b422c83bf18e644f488c849917aa068461b817712f149de39d805f23c5476600e805f181a476491c922ca3b3476414981b3003a01ac02f804f0e76028c3c9887d0ff24d6c9608c7124ee4d869b0921f80be487a9b0d2c108de31cc9afc6ad26694d6e8ec801d26964c8a9acc05f0e76469462c534b80be4d1639d933b266702fc2da51e5809e028c3c9887d0ff2017c39d862f266a16d423791e4a6470a4c03581b3009e028c3c9887d0ff2017c39d8c71189e47bc93bd1a518dd47be02f873b0c5e4cd463991eb88de16d28ecc01d181a31e403a929718ca4aa48f74c0d88fa3034625c2a50d7d303623e88e523be4d0a5e6c45f08b231c49268cc294bf0a141478c5091cb11f496343f781d6052e1659206803b00745e6814b07ee04a46538797981a1e5a094c8e500d606cc17f812891cb031406893328253337c146873b22a6)))) (q (q (ReplayFast.packedGroup 6 0xd0c1a2830105f21d5434e8153197715ec8884caf8e7601d498c894e993b30ec62a873b0dd21b8c1cd921a82fb00140a78ca318aa007439d86e90dc611b42389241193d053e02f873b029e11542da817c94b71cec22a805f0b6200740a4874b245a32e403b8413227a445c88c85cf09320684657932f19760f2c4c8417d8e7605f49758cdf08ce118c94c932682fb1154963414f829e001490f801d0e761ba4371846f08f211f498181f9243631720a7c14f258e4a540d9806b009e00140a792c70fea028c00e873b0e7a05f41cd915314b6327417f92f914d9327602d805f0eb6333c63a80e30fc9296e0d9806b009e028c3c8888f100e1f1c3d5801d0e761cf466a92a92372038c17f81f107fa0ffc47181550486106403d817304b2025c5f3417d8fea001400e873b0dd21b8c330932723de1e4444787c70f5606cc00e806b0e761cf466f8b9919aa4aa407182ff03e229b40aa8157048629ac3ac91b701d203cc078825906361a44315911117fe05f48fa8be6829f00140a787f514b64c9c2368c39999e1d6c66a4a5b8dd21b8c1cd8661252a06cc035804f01461e4c43e87bb017e02cc00e873b0e7a296c3178a6b05fe0c843ad8c752446087a52dc1b300d6013c0518791111e201c3e387ab003a1cec39e8cdf17323354954846b26520bfc0f883fd14da05540ab824307fe19e433f87590af603cc0788be8829f02fc0d98005003a01ac02f804f08ee11c423d8cc3199e317465c828f01461e443c9888f10fa1eac3fc8ca5244230548938c38800b296c0a78c55000a017c39d85b5003a01ac23c847d08ea327c61d8ca10c5e0cf499a92a317cb1fdc5efc88f100d053e0a78a5b88aa116422e8457258e46e20a7c00500be1cec0a785b48fcb01d414a80c084db01dc209414f8366001400e806b009e11e423e84750fea028c3c78791111a223c4098807029e316462d8c65067a336493b414f80d606cc02780a30f22223c40387c70f561b8c23e86e908f2198423a80b9003a053c65b8a5b0fca0ffa0a7c06b0366013c0518791111e1eac00e805f0e761cf40a782ff02ae29ac07280eb0c5e049460c414fa5524afc991400589020074035804f0e76053c002877104da329c64f81b522a6328496387f51876028c3c8888f0f56201c64e92a28ee31cec22d8457196509b6002814f258e1fd4993806b0366013c051873b22a61e4444788070f5606cc00e806b0ee22f7c17f815502e62f9402f826d17b92f7e39d91530f22223c403801d00d62f7c95447718f22223c3d581b3003a01ac02f800d02ae054c17f817325523384136c0df03c500160a7801d00d6013c39d80b3017e11543b88ca71722327c0da915308f632843fa8c3b01461e3c3c8888d111e1e0c3d587c7100e4a8c002800d001e0d0c1a2815702a60c641368c6b060219f412284030eaa1a7420e911084db1cf4136825317b609642108080a54746ec1ff8c6b084209b45ed4c9d8e76454c650801d00d61d2c3a48337001a0cec0a98c9d02e632a41ec8623009648f4227839297cb46ec97b4bdf8eb6331c63a83ff04da10845f24771829e013c00e8bdf08aa01ac0d987f501461dc4993529598c2492e3ad8c648ee31cec8a98791111e201c92587710f22223c40387ab0366115405680b3003a01ac8dc92a907fe0bfc20c841b0842055465a8be702e60114049477188aa02fc059801d00d61d6c3b88cc7237631d2925c791111e1eac0d980ad003a01ac02f800d02ae054c17f81732552078c670c4810e961cec3a385ef25c2075c3558b7297bf06cc22a80bf016601ac39e847708f632dc62c828f01461e3c3c8888d111e1e0c3d587c7100e296c1ff800507fa31bc136825317be09640404a5b851e02b4059806b0832106c2108caf17be09b40228c6f262202523f2c1b300d60ff495f8c6e829f007439d86e90dc60e6c0a792c70cc21f9462a91ef18751f960a792c70fea0f0c22c801d00d6052402f804f0e7606cc05187910f26223c43e87ab0ff21f9495180df14b601dc20b8023005a030414a81252529296e3c9887d0ff21e4444788070736116400e806b257a4cfc52d924b0c5e0ffc66cd1bb0842313c1368bd294b7116400e92bd0f22223c40383c300d61cec39e8cdf19924aa427683ff05fe336420d8ce114b60f9465a52bd867a4af2951c04f08b20f0c1cd92c70f2621f43fc87e50f22223c40387ab03661b8c37486610e762f749518077082e0cdc356933ea54712043a3874b0bde11641cd801d00d64a8c99f924b0d5210125eec4810e8e1d2c2f7801d0e761cf466f8c4d255216fc5ee52a3803a01ac39d800d067a0e7c0a98c4303ae2dc23f2c39b07420e9419b833d14de492c664414f8736007439d86e90dc6053c6538c55036a1f94920cc3b243719848f7c62f0d562dda3f2c0bf08b20074035804f08ee328419e87e523a7329499a47e58fee1fe4447887d100e1e4c1ff80a308420a245ed826d18d5053e1e1845907361204035805f009e06cc3f287f508fe028c3c78791111a223c40987ab23a6053c05c80b30e7604943ff802d0b6e4c4a0a7c0b9003a017c0a751d380d606cc02780a30f22223c3d580bf016600740a4877125291f960d980bf017202cc22c806b00be013c39e87e523a6028c145828f18c2313c27c8257180a00ac09247ff815a07aa3f2c4770366) (q (ReplayFast.packedGroup 6 0x4bf40518791111e1eac3e382410f2e0c0617f824784623152120c06b009e001497e80a30f22223c3d5823b003a017c39d873d258623840ab80e501d604946044063800a09040318a5f05063152031c24102f201ac02780a3268248d4150930100c509060028c7b18ce48d4150830082f3001400e8247258205e48f6841f048206cc3cd4241803a001412392c102f247b420f92a700d6013c0518791111e1eac3e382410f2e0bfc3cdc6c718751e5e00e806b02ae002c1588242883f1cec39e92c3236e322a120cc6702fb1b1c63c4179848e02fc02f873d08fa05e464e8c9123f905e623b847d048e4b0405f83c3000a007402f804f0e761cf40bc8335058e0b4c16f817d083e0a0435b8b5b0482299220fc3c300d6013c051879310fa1fe43cd841f192e253c97a46b7990e13e4604417d873631d46388c07067a258427c87a125920e820bcc477017e0014035804f02fa11dc12392c1017e0014035804f18d6319c1428178848f0e6c002801d0e761ba437186b70cc2091c0d981b518761b1c6288c870f2e18bc23a8b770cfa299a123c0050d6e298405f806b00be013c39e80a317ba1e4c43e87bb048e0cd419782c724da317a123c0050d6e29845ee823b00d6013c051839b0dc61ba4330801d17d230fc1188c6118aa319423a82ff048e2e3261fc39b0dc61ba4330873b0e7a31449618c8b0c5e29aa5f4c00517d208c49258c5497d331ec3ad8c8a94c31fd4530832e97bb001405f86b725a61b1c9a946b7800a11f435b81b5268d1ade02f80bf0e7a0cc435b494f80d6013c051879310fa1fe48e94797817e4b4a35bc477017e00146568301800a01ac0278a5f02f105f697e817982fa028a002c01d00be1cec002805925820a5c0bc845506021e5c35f92eb17ba30ec23186b701c6030435a894e97bb4bac00e805f143e2e6691c8a5a8f2f0c0422a82970736117c23286b718d24b1c91646b78e76333c66191d90b610c0622a873b08b2117422b8771237216c447291d9196d05e6002829700be0c040bc81b31926476c6208c9c82f3001414b805f0e7a0cc435b8301000a0a5c9608059003a017c0fc86bf17322f743cb81789733328c61d80e318d2337c06047978e761cf45f4417982f231e20fcc1f90d721e5c5cc875b143d2e66651846d193d1e5e35c8cd508da330235cc47108f632e235bc005052e007402f873b0e7a1ae419a82c717324b1c1978cb50d6e16d43cb4b998d72001402f82970e7a0cd416f82c723b60c04960801d00d6013c5cc832f196a1adc3cb846f08ea31cc661828d187d32d635c800500be0a5c39e833505be0c04960801d00d6013c60a8c0718d20a346098c3f81461d545ef87908d6f01ac39d80eb09f22d6c35b9206973301ac3a5873b0e8e11f42388b950bde31cc60a834301d613e45ad8241240d1ae61808005052e4b0400e806b00be013c35c86bf254e028c3c8888f100e2e649118005052e0c0435c86bf00b2007402f873b0e7a33645f4c2ff11c61d6c06080e319a91ae61808005258201ac02786b9172a4a9c0518be9194611bc6534be98f22223c4038301172a0014960801d00d63384094846f08ea4c0c3aa8cc2972b11f42388cce8d730c04002829725820074035805f009e1ae495380a30f22223c4038b95173331ac6518c3b18d21d546504b9580d6013c0518791111e201c3e387ab015a0c04002829700b2007439d873d19b20bfc536930902ae05543ad8759196a003400580f301e22e6466a911704864ca418d86910cfe32ec1ff46b980d61cec39e847708e2330c6518b9518e60cf414582ff014629b43c886790cfe1d6444787ab0f8e201c0ab8be902a90c06002829700be1cec35c83010366324c8ed8c0b8b6a3272180c301000a017c14b873d066a0b7c3b991db18150c0635c800500be30fc1808c4b17ba329c91c8c9e99bf32bc6504bdda582007402f873b172316d450fc73b0e7a32fc63a8cdf22a60bfc50f8cc6860301ac02786b9000a0a5c61f932501461e4444788072582007439d873d24062f745c88c6b1876327c8a98301194130fe35c800525820074035805f009e1cec61f9111254e028c3c8888f100e488c6358c3b194e1d542d891d91941488e3c8888f100e0014960805f0e76486e2da8129803a01ac66f8c7502521d546634c3f8d72001414b92c100b20074035804f0e76480c95380a30f22223c4038bdd18d630ec3aa8ca100ee30fa5eec6b9000a0a5c9608059003a052402f873b0e7a2f7406f80c111c61d6c9654bdd8b221d6c5ee52038d72444697880049817480c6054c8f88f6323a3aac33d2375107e1d0800d067a0484609434596e6165c5ad43438e761cf4534859714c90c0633e92a314da100c1a1834506020be43aa841d083e44428dbc6ab14d933869608c7508ea1e4c43e87f925824aa49b08c7099b31d6c9544be987fe15ec00580f301e22fa41214c9d836606d465346b9815a4a84002417d994a018e3c9887d0ff21e4444787ab266a4cfc0318ca0800b2e5c002414f8de243e2002c01d0e76053c0028455258e498c64e86b8800b00140a78ca300be1cec0be91eb194d05f6002814f1946038c5c88c55003a01ac02f804f0e761cf40da817d258e1fd461d80a30f22223c3d587c7100e327464f805b22a6328465780c1052a31ac0f8867d237629b41228403001a) (ReplayFast.packedGroup 6 0x1cec39e807300be05c407b81f9825e2fc2094c471258d0276963809d05360014059847708fa11ec123812903f203cc147825e813b0314068809c84bf01bc22a829b000a013c051879310fa1fe404f8c2d172a32944e79221182904a6002805f0e761cf4614812918dd091e002805f0e761cf460e8129189d07e6002805f0e761cf46158c71025348640b840f3836e06ec60b89cf185d027e6528063809e01bc3bb9334803b47a43fb400580c20014079801d00c60cbc8f6815304624972031c01d01e6115489f401d803a1cec39e8129048203cc04f92eb00c61cec9318c3b194e454c2338a5a813f03cc0fc82a5013d07e60fc82470252007439d873d04830bfc52741f981e61154625800518f604a4079805f03f231fc078846104bd07e60798063000a117c2328c8125fe321a094c0f300c6001402f812925d6054c0bc846708c62e640bec73b196505e663c8075252e23120a9d215191504a6079812902a60abc2308c0d18e9054e2328bcd18da31d2094c45523bd03ce00280f30252054c8f6817882ab454c330415382520a9c031805f0e7a0cd40798153050219e48f982c700d6317416f8c4b182a1ae45ca80eb0362491a0a9c0f300c604a48fc8c7300ea4a5c316412981e6018c002801d00d6017c027873b048205f4960921d01461e4444787ab0f8e201c1fe841f025205546518c3b193e454c6508caf0cfa46ec201800d001e10640a9824502e6096412e8bdb01ba025a0aac1f9243a0904035873b0e7a0bfc53688e302ae055433f800b01d205cc121825904ba494c3ac875b0cfa287c91c8cb68253107c1fe8063048201ac02780f3000a05f4960921d01461e4444788070f1e22343c1801d0e7604a46518c3b0eaa328403b913d08d64c6c5ed4129883e0ff4031824100d6013c079800502fa4b0490e80a30f22223c40387c70f56007402f873b0e7a0bfc471815702aa003400580e902e6090c12c825d0cfe04a43ac875b24351d665ff8be7008e1d62094c73d0e76007417f88e300d602b4237846b02524a743ad8091008e2ffa33fc73d0e7629b43558cd4883f0ff4031817d2582007402f873b18f231ac33f81f9083d1dc602c83dd0c8e0ed233fc67f02fa0ff402f92c10e7616d4995467f82fa4b040318c7318d60ff463c824100d6013c0798005243a028c3c8888f100e11bc3ad812887fb018c120806b009e03cc002817d258248740518791111e1f1c3d582a507fa19fc65184710d861904654467f854a018c00e806b0e761cf417f88e302ae055400580e902e6090c12c825d23e62fec5f18c4b008e02b404843fd854a4b0463984710d86190463b4301a4be31920bec0f3048e0c040be867918ca4d641fe430182fa03cc1cd867f06021b8c3748661000a007439d873d14da29ac35993528eb30374048467f81e6091c0be867918ca313c33f921f07f919fe05f933a8cf308c4079417d80c605f4120c1b3035230f464e417d848205f400292fd01e60074035804f0e761cf40518791111e1eac3e3823118aa0bfc471815702aa002c0b9824304b2097491f8bd2848303cc0be924d268105f607980630c5903ce0318005003a1cec64280f30482322c0be8c7f01e219e4633867d19120f740328aee8cf30a7c99d417da3da3144645873b0dd21b8c3a4873d073618bc3308b7714d605f411d867d047e3204504913d04f90906079831f00c6001464286a708e2471a079c00501e6018c64288e108de487a079c00518f606cc0318c85249a09046334063800a017c031845508b2115c3b8935b01e248e422c8a5c81e31cec9094063800a03c407991ed00c605e61188c5e80c7018c00280f101e647b41978bed14c201ac02f804f02f2028c0da825fa472321a0bcc791111e201c0bc817d98ce0a7c96941798e76454c640801d00d619f48dd84030676122463e8c8907b22bba079c0f100c6007402f873b01e605e412f92c10f3605f420fc75b172105f6078825f25824a9c035804f01e61e6c0d980a30f22223c3e387ab029205f212fc0f3048e03cc031825f0eb608c49ac8c6084bf03c446280f282f303cc078841f25824a9c3cd81b300d6013c0518791111e1f1c3d592c101e2018c00e814902f211e412f441f81e6091c03180f102f211e4118929487fb1d6c630425f943e1d6c0becc7925961e5a0bcc6c7198103ce00280f100c631ec63f8c8b01e6487c12f40f3800a11e412f40f180c6017c39e80f1054e0cd40798c4b05a6323a079c00501e605f489f40f398fe11ec89f40f180c6001400e806b009e1cec39e8179083e4b04625921d08fa11dc23d8c9d172632dc65f8c9f18de028c17f879114da223c33c867f0eb21eac3e3880707fa055c1ff800b01e603c420e931f0485107e031817900be1cec0be8c0b00c605e40be8005083e484462a441f80d6013c0318179050a028c3c8888f0f8e1eac4b0806302f205f435f82a1268105f623d8a5c82f3001463f847b11ca48446284063800a007439d86e90dc60e6c031817923da0cbc33086c723de31420bcc17900be1cec6058063129e4b0400e8005083e1e6c031894f25824a9c035804f01461e4444787c70f560074002841f02fa258617f8796929f0014031817900be1cec2da88e10d8e2312470cc7b0f43097c645406382f244fc00281791896018c0d98cb080c70014035804f00c6))) (q (ReplayFast.packedGroup 6 0x38c23680c082fb038c23780c082f300145e381538eb62f0202fd2bf00bd052e9188080813f0bfc002873d17522e8c5e88bc680bf020c02f809f01e34b645f5409f800a1cec37486e30e7a2ea45d98bb9178e0bfc33e8a6d223648e43308c0f176d017e02f92c6813b00145d380d51775020e0028baa80bf02b401bc29b0579001601b800500be4802002c00500ee017c39d873d013a05c40168417017e027a002c03700be1cf494d80050f8a020c01b809f053e0a9c12f832f268619f450e409f8e7a017c1988036813b091c041cb97006f001420f809d000a017c39d80370106016496082af013e03c48f180f281e31cec8a9807707e6001402f873d01e246e46148171005a105c23a817c81e31cec03b805f0e7a03c40a58171005a03dc20b846b08ea1e8423f86c7080630520a5c00500be013c39d8c21180247ec61980cf08ce028c3c9887d0ff2052c53783370692309c1df83a109f216d461740f180be273c0a58a6f005a049204fc4771895020e04e873b006e454c1f9808314ba03c2041c09d006e027c39d807700be1cf41238171005a105c041846b08ea30e20a5c4750cfd027e002805f08ee29bc01691a9171500de01b809f2582238439d873d00e6017c0b880f7139e052c01b809f2582238439d873d00e6017c0b880f7139e00143e292c103f1027e04f809d000a017c39d8247139e054c0db80f3234a30420a9c09d013e054c50e80f082a700dc3fa809d048e0c0411d834302a6118c0bc4343a4aa0964037873b0e7a01cc02f817101ee470c0b983fd139e013c051878f111a1e0c9578231249e01f41388bd2860318b44a7409f806e027c96088e10e761cf4039805f02e203dc4e7830083f30cd40fc867d06850cd633c8c1884bf3204633867d1915027e01b809d000a1fd404f825f01e6104c04186b884bf027401b87f5013e1cec39e807300be05c407b802b139e097c2da80370fea027404f8073139e1cec39e805f02e203dc19a8037013a1fd404f89cf0e761cf4039805f02e203941fe839b245a08c464092d718121adc037920684bf1cf405f82570601027e1cd86e30dd219849168005186630ac60e862f013e0c8c917409f80de001461080cf23ca49c201bc09f1896027c01b825f18b21aec31f8c6284bf027404f8037048e01cc02f873b0e7a05c400f802d0462027463f8b89076d00de04f8c4b013e097c209809d07fa1afc150803714cd104e002805f0e7616d407943fd80be0334067921717b100de19e845f00de297c39d873d00e6017c0b880f7139e013c0518791111e1dac9a18037066b30140978bee806f1cec39e807300be05c407b80e5009e07c4008803704622fca12fc09f18960274123c0051715027e04e805f0e761cf4059847b04be273c0b880f7013e0cd4608409f813a1cf405f80b30e76017c12f81710056095c15780f7139e001423e80f308e202e404f82290c52190412342afa5fa48746334247848e334204fc09d08e24a1c5338455013a297c002847d01e611c415780bf013d097e002847d01e611c4157847b08aa02fc6108c2b185a30a4142809e813b001402f873b0e7a0274612927d00e60ff204ec09d00be1d2c39d87490f361ddc960829704be1d64470848100ee104c20b922b26c51dde3bb809d0f36017c39d88e304be16d414a894f02fa18b639d873d00e6017c0b880f7139e00143e2867d0c59253e39d873d00e6017c0b880f7139e11fa471c00500be30a4619923924e11dde3cd805f0e7616d404e879b000a017c39d877700ee105c01691a924e51dde04e839b0fea1e6c00287c500be48b433f825f052a4c7403692f90e761cf4039805f02e203944e7800501e6306499c8c650596481c06680c50eed097e3a5873b0e7a097a470c00525d1231603692068f3702b43cbc0bf05791d6600287c500be30b46198c6923991ae605f80b3000a1f1402f873b0e7a11bc9818475185a330c0b8867d0056095c639417d8eb605f2180c0050f8a49ac23f867d0295020e39e80bf01661cec02f81710056095c07b89cf000a1f140418475060206dc60c8c130cf319f46034301993600143e282470d720c04317847f98320d0e0978bfe848f034422a80630297091c6094083939e1b8c1cd86e90cc21cf405f80b30e76017c0b8802b04ae326c07b80e5005a470c0b983c301a2120422a80050f8a013c079847f082a106433c814b265601b4051878f111a1e0c40984910b6e16fc1a1823f01061d643548777989a47c45f347598e76165c5ac4679982e04bc5fe414b99360f0c06880050f8a013c33c86b900da028c3c78793111a21f440987f909224d5c2c98c190296319235ccc790c5e313a33ccc9b01a2013c972806d0cf119fe00292728cf3028c3c78793111a21f440987f9264118b60fc8c06813b0274002841fa4fa309439d873d00e6017c1fec17101ee04bc5fa425f80e6470c0b8801f01ee097c060409d853604a4157809d0d7d0abe002805f019a03140688c4717c647c4616409d800a11f4079847b08ee1154059809d051604a414d805f0e761cf41fe82af185a273c0b88c1501ee100e0978bfa87fb001402f873b0e7a30a44e78171182203dc19ac12f17ed0abe002805f0e761cf404f8c2b139e05c460980f7048f04bc5fc409d82520274960824684bf036c06f81a4848f001460f89cf180e) (q (ReplayFast.packedGroup 6 0x1cbc3394677832a19da446c7cb25c60c920a5c0690295018e22f8062910b01b495d487d81a24bea43bc59125151d56037875487ef0a3c1fb487380aa49b2434c4612441219639e915483f3016c0fc485f88b24cfa42ec0692699216e002911a90af0f348a546138de6184a0a8c06b02a102060348080848b01b4122415780d6055a1d1c055074501f6034807c880301bc20043a180aa0e821d3c055074d0e9602a83a4843f014c10f412180a204821ffc06f07fd01fe034807e899b1bd426644cf8dea133a265c6f5099509260368248880b01bc20247178de21c5a38dc6f10e35132637a84c88c2b1bcc30a460f8de6183a308c6f30c21213e442885a9057221441547d7910a1f5a3e1c8850f851e8e44287a29093221442747f9912a1fe23e8c8950fa1004643e8010900b223494447ed911a20123f0c7ed0fc11f563f687d48f6b1fb43da47a78fda1e9a423c849108d20e64248838905f212441748239092208a408c8491021200e424880290a321cc432483d90e62172400c873100120ee43988508dc3228437048199142217a406c8a110ad1fae3f588188fe71fac3f9431d907a0c72405c86910751dae447876a8e8b22743a2480791361d123fcc8930e891fd644887448fc722643a2476f912e1d12370c8770dc10c763f1831c80231dbc008476b8ed600423b8c46d0ee11fa602c92928fcf1c348cd47c780ea45aa3e2c07522cd103e03b840e813301c404c409580e20252113c059044d104603b8410882b01dc20a422b80b208aa114c059045108b602c822c84af01d412b425180ea0942129c07504a5093e03a824e84ab01d412a455f8e76157a2b0c73b0ac1158e39d85628abb1cec2ae43b180b60ec2095c0570255024e0388092812301c4048409780e2025a092c05702490c4e39e8312861f1cf418747bd80e643ca0b5c07302d505a6039816882df01cc0b745658e7615921d9c05b07650ed602d83b48f770fcc05140f3836603ca3d5c00523891ea61a791408f4301648764795800a2f023c9c005177d1e460028bba8f1f00145db4785800a2ed23bbc00517511d660028ba68d7300145d146b7800a2e7a35ac005173519fe34f87528cf706fc091c057024519e607a812780ae049a33bc0d903c518b635184488a9717742a2c5e50ea5100e2e981e6876f016c1db4241838616d20b8c0e10949054e41e87e881e3165c4ff40e98fd62032051c05f0e7a0a649738330813b22343d4405f88fe027402f800501e22ee45d9806f037a470c0c5817323e2273c002873b175a2e8c9348b9b173e0a1402881b70076054c03e8785111e1e4407480a31776118488c8bc082a7001412c825d24aa2eaa078c05f139e00145d18ba7025a1ef204ec0f100b2017c039873b0e7a02740de8171005649ec949409d848e03c414b805900be00145dc8241178e02740a9816d80e607240be409d800a4b045d5867d08c60a2c4e78ba300a22e9c0d6806f052e2eec04e80a30f22223c3e3880702da0964122800f0802108494f8b9a8483100c1fd40f180be01cc39d873d01e206f40b8802b04821cf4956424180be03c44e786e305da00145d981bd23e2052494089cf048111fe0028bb084834c34002874b0e922ea45dc8ba317560b2c1fc867d144a2f1c094844e81e3091c02f89cf0dc60bb40a49281139e01cc002873d17522ee45d38ba3051e06b416580f1178e19f45d5829504ae00ac8d481c902a503c60378053000a1cf414d81291776027422b80a30f2621f43dd80f1043e07bc0f88257175503c614d8ca480bf017c960824101e20a9435e86411861107e14b82b8882f06fc0604403852e190435e4241800a2ecc02f92c10e7a090463882ff14ae100c99986ab19910906120805e882707ec10a43fd815202b42da4241a5820904999841287f700145e2425f88f623920bcc075221d017e180805f048d027e15086c280bf017c04f825f02f20d0c197873b223200148ff433588f2198212fc09f0dc6105c12f8cc92652331c0e682ed0669097e20b80bb00be027c0bc81cd2676097a19ac6ab24e9097e37182ed14be1cf412f8335186a30dc6268c0305960ff219ad30d0a8a152c0d9806b0e7a034c93a83fb066a0144051879510d21f9c20f867d0cf619dc5c78c4f05960fdc50d87032345107e0d98c6518f20b2c983441780be027c52f81b30e76105c62d8cc900a611fc9948cc7083e320462180d300d61d2c39d8be103424cec0bb80bf131216c435a85b7101511fe664873d18e20bfc3558a56882f105c9a28178883f16d403a873d017e09c41294179813e05e220bc09f0827001439e8bc7175619f417f8a5684bf1cf412f92c314ad027e04f873d045d027e9828005013e2ee2201c73b0e7a293c663859f1499027e04f84710e7616d4120432f800a2eb2121c79501450906002873b0e7a2eac88d8240813f017c04f40e988ae496a04fca5f036601ac0028ba917762eac5d6805301ae115c17f81f101461e4444787ab0f8e090c12c825d173601c4021809f23ea03645cf809101d205cc0a8409f85fe1cec201847d0b69017e1808247000a2ee495f86e3065e0bb404f930500bd100e3a3874b0bde001439d873d22362f045dd8ba70b7e29a21fec2ff1441027e002809f17550d0e0028bc6865f017c05e92c7039a05e2180c0051749091e0028bb283f3) (ReplayFast.packedGroup 6 0x4a3e8018e4d04ba4062945c81b104e13fa944c579020a48e2943c6650c4d4a0603b80730b0615826fdd2811bf6106c6fb52818842108c7944c6786b6319a93ec0b3014a12a293dc027044d49de2458890a4eb43cc2e25273893217ca938d0f50ebd49b641184c8a4d7163c22752698df24932931c52d09c5497e4408716a4bb1d4413e525b80e201cc2c681130345494e2858c26a49f02cc057807700e616cc2b0524d8de24a42925c76f248f220c38d524187f2153291fc4b1099548be03b80730afe48ba91cc4af0a1a132a8b7c5790e160474286810509fe45bc2655231804a005408b468787f21a1a917c4b70ac548b63a881a0a43b17e430852158c6e1bba7a8c7e30ef61b2a745c8510fbd39fe3f1883b0c1d234e19088d29c3309f405880a5057930de61b8682913f227c3af488b862e48523bfc88b0efd0b4637f82d091174874745817b1c311de63bc88a48eff39fc7a842d185a21c543bf888aa45712a422752238b2a153a910c77b0fc5310e621876e99033204264521f8de2309a73fce7f02fe381a90ec17502ee378290dc29d040208a290cc2972401485e0228094a42b1a4411f87f50fb60c0a909c2050ddd484641988410b89480e036828124fd48060fd8228a3ff16cc05484a6880b2f9420251fd8ba616ca5d4c347175147ee31783a4a3f301bc2308804a3e3071c1868168a3df1c043af51e581be47760e080c0a3b7161c21b8752a3b3037c0e180c0a3af11ec1da51d388da12928e6c29504d6094a8e3c02d1d9e43bc08b51c58d26331a8e1c5f9221546ee30a91b9a2121c5a8dbc5f90c1d468e0258b8ea33743b40608073062945ae210841b1bc5459e366915d8ef6221a8aacdeb026e374a8a5d2830a9d45061188dd8a237038406c8de8a22f00d4210807e8f17097403e878b184544460d880eb02a1443e14c8332a1e7211c40350ed80ea0a7c06050278546089a812c44519093cee02580309d9f181c73ac7110ddd36060e280fb025532462398c909aeb1a0c670c31f04760c3a66fc839115220dc42886ab0d02336636b875c857f036c04a42b7857e02ac15b4cd58b1e023c0d24cd188fa4492667c6ad0d99332687a875c90871d0c2838842998f17dc3084cc3895e141c2654cc18c6a32fe406884a996b12bc65a4cbb8bee475a65cc59724ca171465bc847115132d628392650996207c4524cb38b0a138a658c6f90e3132be07b8168995b1aac3af4ca9863e4992653c37b09d5329637187529947138c650c6ed0c4d327e25b919c993b0a7c1994c97896e138a649c0dd094d32461a783b0991f183c644c84910c50e665378752871f0e3c00d8398990f1f8c3bd86d0990b037404a4c819046201a63fc7650ea531f608284ce98f715fc25b84e498f322049424c7782c60c52639c81d109a183c36d84c88aab167c2aa4c5d8d163172637c4b709d131b60b181a28d0b1a443fa88190d0931ae2cb85110b8931a61c084ea98cf207c2644c658dda189c025834b0721318e440871a98c316448c94c5f91064a1262ec6ab0d09316e18f8310989f160c6274c599032203a62ac81d0b2e314642085c2989f058c2af4c4d89561c52625c38122b9311e2ca85509887207c2654c41853e0cc261fc8810e2930f624584298d2a10a261dc11109d130e63028603006130de40c87f4986b147426584c902060d6c0d2845303a212042e44c31896e1572617c06f00da1a2c3424c118ad63042616c1e103be0302613d28f0e2930960fe8250983301bc0348c189843220c4314c19891610a260bd2b9106a30564418714982717e4343430b85820c841854c118962154a607c07101b20302606c34707ae0eba605c26d14c60d240f64c09a4921fda600cc011aea0a4c6c047fb80a213e443487fb02413016142927f02a60c92601c0c9084600f40a54c01850e0a146d04bff8b1206925fecbfb20560f2c8124bfb877e0f148134bf98d4611422f8c0ad01561afa2f5c5f10e9e17aa5fbc0f7037a062c0b44bf5819600f4212808097e705a48df80ff0ab92fc605f84a497df06fc0f54bed8bc21d4a5f5c1c103d52fa607a8be7839604925f1c1cf0b652f761f3888e97b7038c15c4bd988de16ca327c02d01f20edc324c6490c9e1bba5e9c0f502492f462a085b48c17182c3774bcd979a04bc09e8f3a979b39d409b8ece978f01c40d14bc58b1a1d4a5e0c0f525992efe14c82ba86a70d4c1a886ee977701b414591dc977344840f34bb785322eb25dac34d07212ece23683b0976312c42a64bad81c60af25d5c479076d2ea61ec83b0974f015c0e580c0974b175c0f5441780ae105a5d1c0bb03c52e7e14c9126973702ec8934b998b161d4a5cbc2ff036605425cac29905792e4e14c81cf02f92e4619c83a0971f0d341ca4b8d8aee1d125c5c47d0f6d2e2623c83b495df11e41d74a6d884a01fa535c58b09c929a623683ae94cf188c532c72f0ce9298613d8752888703740cd84430125297e017839294bb1cbc29e4a5ba2860852510c4f902411ede15386c083bb1edc0ee4a1f868e0eda50ec3390745258689081ea929f072c09148e58d261fe2471c34707b20e52470c813092122863118394913b072c930432b85e60caa44dc0dd0882025244cc7cd0489225e07081e4869b0d341a586ee912b010c13d84470129224e0da88049123201c42385c2911f))))) (q (q (q (ReplayFast.packedGroup 6 0x340c2ac87b083eb016468380b7014e0a0c15e8d0881df06ac93f877501dd07ce68b8d0b0e5e01646838b9d03ea03b4425887f0c46184c38a895a81df087c16382f081db07d40f986e0801b016468380571a022e7402688ad128e0b3419f828f059648a49039225001a03b407783a70c6218ac9b5433f973a43e2166c62f052248a491283a7001a0d0419f9207059a0b249b5c7150dc221fa9b2c5d30bae345c1e08d148cbf16dc247865f26ca34549b4c3b925fd4d962db82c326c94d9e2fc868d0c214d9605c80a70772197c24784a91b154d4600f80132226045a6e2c62f0d823712989c0b7014e19d435082b8a0b72f7c3dc4ec78bee183a32fc65f0586416a32fc48f077202e40538ec709523b4a32dc65f0dca196a763c48f077202e4053805b262612a47635313891e0ee426683bf25fe3b04945c6230ce9416e24783b90172029c82d84a91d55416e247928b091e0ee405c80a720b6016c24783b90172029c1e284a920c94a2e1dc84cd00b614fc26f92ff1ea93c3678681331f25416e25490789eab419470ec3bf20b5228601180131141382e7058f5502f63872705c17f02ea382a7d5c1331f553bde30f87529dcb016c02b8ee5025e3a3a775c6f90eb934de2ac85b0927f0ee449f49538d46023c229493f899a14f229ac4d30a6924a619e83fe91b302d400f911302d5235646a8d0519c605dc68148d591aa33a40bd8d3691ab05fc0ba8ce6899b02d40538ef712a6133439788d511b207ac49483c30776361426f933a92531cbc98948d9816e029c02d805911b23f3c15e930891b30ee4011801307860eec4508d8491af4d5c6c348d5a68a254c266872f11d6199c467805900ae23fc489811d043a3bba266c95326a23bac494811d099a14c446a44cd9dd624a408e9367025e04cc4a985051dee120402d853707d60d6c46c84cd268a235a266c4af099a2074420893e91b34d1446c493f8ae21712494d3671dd604bc099935112a6141477b848100b624a449f853107d624ec1ad85710b8a45fc2674eeba6ce4d4405a80a703d6254c2828ef70902016c9b28eeb11d604e429883eb11ee0d6c47f870b095e4a2c2664eeb817202d402b85b31dd54d9e9b38057016a02e42d98d30a6cf4d9408e88fea6cb4d144675351816a3bdc05c85b326a14d8602b8d32a6bf016c1ce8db4a6bb1a6c30a535b87923c9246ad34511a93af602d935b07860f2475e535b80b6343e68883bb1a1d4cee02b933aa6b30d8c6c2535787860f2482c5355981201fa9a9c69324e94d4602d90d526870f0c6e653318d421d4a4a9d331016a029c0f5934312a6015c7a181331f7d4d0e4a993311b8d348625784c892a734844a98231027e04dc9a153458e1e0bbc9885343816a029c0f580b700ae0af476e49539a423bdc24080b5014e016c02b934305de07ac9a28d2b1a3e0f042e088eb12a6199c1f75345816a029c0f59345026204d41618d049a4302d4053805900ae07ac9a88d21026a35129a8c05900ae04dc09f8edaa69f016c02c83c1079a358277bd3311ded4c8e69181311a1124b6496893f0a4e24a2496c5130a2e24b277bd3231dee436c47f934900b23fd405b8231269b2eb481e4ef7a64623fc02b934d1e7e4d2402b80591dee02dc1188bad1e09254e46c821d12a54d3602d88ff09e2432c991934900b2016c7f480b704624d2e5d6902ca693016c02b8dc71a6213c46d9534780ae016c05c80a70952436c79f90cb078a13c44945345817202d402b9343268a04dc2d98f14a68b02e405a85b321014d0e05c80b50b66363a9a0cd8d026a3492991d33126454cee744933b1a16015c99fc12d1a494cee02b8d491d133a2409981391cd93a26744812f1dbd4ce610f879d02414cce696812d1a294cc605c80b50b654cbe0978f10a64b04cc7cd5323a64a4c8c99280b9014e1cbc995932f09523702997d32f02663f0a997c0571e914cb669893271aa94cae05a9329814e07aa993c12d1a314c9605a80b90b664c9402b8f49016a02e42d993251b9a02d4053813303d63f0a992c72f07ce41ea991d2ff20f54c86834862f21114c7e664883ea63b1afc32f5303a60645a298dc133027239da7fdc2311ff54c6605b80a705794c5e2c18752a627016c02b8f0f1b0e04cc7ca531180b2015c175530d8c021972984c05b1b0e4c1e1189010a607209c41f52ff8172029c25452fd838a049297dc58303494be62c684e2a5ef006c0118029005e43bc27352f58fe220221d8c47b07614bc632392009f0f3e3c1188f868fff02f43ff4885815a02ac36147b188721e2e1a4840e8007080c113400185fe097400181510002002c3c540038f621ebc3e68789110a000c03e52eb8a92055a3c5c2810f154ba60d880eb02414b9e06c818d01214b961ab86eea5c30a2410f52d988ee0d5c20852d7985a4aba969c851106d4b2e09282eca58f0164114802701814b0e440884d0c1d21ee2b782c1029a21ea95fc73d0ea54af6298919ca5770d8c8db52af8b1217ba956c1c121d94a9e3458595254e1b6c36c886190c21a02953c5950d16337c95352a986c631ca65ac57119694a1e3009286991f1a4c35585f9191e1a02953c5690b2a1532951c6a90bfe1a0294ec6a3011e09f21c2c373070a00c294cc04501314a5e8308d93077e41b294acd5d1f9a0efc7e752938d6618d2948c84910dd) (q (ReplayFast.packedGroup 6 0x3dbe4968f6f0a5e00342c881d10b9601947888ebd077224fa7b7c92d00ca00341dc80571ede13e429d872f1a653dbe1dc892d0b96019433f853a9e23007c00985db0b0a162408b8bc29d7b003442d892d0b9601943a985e10f2a3aae02b8d291d530eec6964bc39d7a345242dc591017202d402b8023003e1cec35c8a6f235213e442d893c927f1d343a8893f0bdd0b36034892d0b96019400684f90cfe11943bb8505077201345e18d1b1b5a0fec75483bb1b8617843a98689128e0b346b1c71b22ba1b2a33fc01f00261cbc3b2852f1a3636b41fd893b022e0d8c1af8589128619fc4994d5f8772015c35c8d29077634b469985db0bc21cbc755477780ca172c49683b900b601646b08d5d1abe0eec6b18d690bb6178439780590eee3aae49f87529d53007c00984dd022e162429f493f8172029c49f4bed8e5e18c246cc6010c4d172e49683b90172029c02b80230026172c46c839109be3aa45f683c31cf63b4c25185e302663a525f6c3b90046004c1c884df1a35236646c82c317d93a661188f8a97db0ee449686b71d563a642c38ea917da3b4a754c92d1d522362778cdd91d9708c46ee4e999d560ee476583b925fe3a6498c8ea09d3301641188e989d9702e405384a91a293aae2e583c31a36188c2e583c311b2346c496872f0681172e46c892d0b96016c7658ea98e5e0ee494545cb80b61e3c46c892d0772008c00984df0722172c396853a92b71d4c396853e91b3256c1dc88d908fe24b405c80a709522fb632f8bec9a07178c97f495b925a016c4ad84df1a163aa41e18eaa92b70ee44ad88a120f9256e006895b0772236423f892d0b220f0c6c88d0b1de2340c2f787290a75340e23f8cc91a061d4a4adc05b12b64192778c02300260e442e585e51a071ca429f495b80b6340c6c348d988fe0ee4496805b0e9e136c77888d912b63aa2778c47f09b61d3c4ad8d0a91b311fc3a883b90046004c49684db07221d3c2c088d9086a10f4006805707863c448378f6f09f2152449e4d7d9afa361c1e590589afb0f141de8d84973b1bf438a492da632003402b892d173a0f146be8ef104623c0a778c00d0f2a2e726bec05900ae1e5477a4b9d801a016c02c80571afa3f9c5ce8ef09afb4c64496805b00ae35f41188efe9afb003498c805b1afa2e748154e5384ba401a6bec2311259344e118901499fb4c247e7492d801a016c02b892d1b621e54697492d925a00325fdc0b9016e008c53791a100bd24b602d8057125a34ac5cec4ef11fd24b627688fe8f2b13e447f45d5877224b22e6c0ef1b920f046e144f5a16e0f2c868433f877e0f1486140ef878a0f0c86e400d877202dc00680ef067e1e542ea84f507860efc1e285cd173a2fec89385f297f70ee41e183bf078a17342ea8005017202dc0538cfd094917366be90c10b9a42ea5cec79509ea03bc19f85d51f560f141df8005077202e405b80a700b2015c02680210ea6197c8608f2b1fc62fec2eb8d13019e0a0c7d784a5217206ac20c86a3088a117c1288e53173a40127d5c3c5078601647f7823120693d5608d814a8cbf02e4053865e99fb44ac15c4b9d806a2e722eac0b700b633f47aa8fab0baa4d2a7d5c05b263240a41e6902a9eab02dc1e183c51eaa175498c90349eab4d3486d4cfd80b233f41e183c504623fd42ea8fee99fb016c02c82311fd217540fa4795867e00343ca82c319f936ee8ca928492b7008c009895a9afb008c00984e11adf161c1c84cfd80b6361c6c683c11b151e56077833f0f2a015c2eb8cfd1a4a363409a8d489acf36d41de8dac99fb0b0c0064795a69223fa32fc43f09490cfe077800d0772197c19f85cf0bc6176c2f08d8f1aaa37343ca872f19fa35f4989875299fb015c69881ab01a602e405384a50f2a172c6d58753083201646b3828300b636cc05b804d0042344c35184451b76094467e845f1ade3cfe01e8b9d84ba052a2e5c4df1f550cfe32f800d067e0b0c6c7433f801a03bc32f833f0772172c2e88f3f0776008c0098f5508fe2e746c24fab9f564d427aacf551f5636b43978fad8c4219d27d5c4df19913d563a983fb0ea61e1426f88a09e7f197c00682c31b153cd66dc842319f134660b183109a0f15ac91f433f867e197e077800d1a0e197a689c0b9014e10c42524d07877e0f241ad805b00ae341c2e785e31e6a04cc7db4d0780b60b0c7aa4d038772016c1e188a120d5197e006865f01dd33260118013072a1a7c1c84b9d89be256e1ca83910d3e4d4249fc4a50f631a7c33a46e18046004c1ca867f0721197e00283b900b6015c011801f0026197c26f83950722045c34f91130bca17842e886e102663cd41e18f3e8dc33eec1e18fb68cbf016c02b865f078642d479285d31f55197e32f90bd1e52174c0998fac8cbf173c2f18f2d02663ec2077c93f01dd18c61dc853c81df13d41dc80b9016a03bc1e185b3268d03be05c80b501de16cc6e3462b8e2a332443f44f580ca0cfe19f800c86830ee433a433f80b60b0c6c340ef8cbe133407741f580b601647f3934f1fc907ce86683cd21a10036006805b00ca3442006c065001903be2958956801b34641dc800d099a24b429e8d16801b016468380571a02342c05c804d26ca34140d581351a2e173c68a8ebd1a3611641dd80d50e5e00341ce84f509f607cc0fa80ef00d201bc0358ce31a26) (ReplayFast.packedGroup 6 0x13602681f507860ee42e68d4f0bde039c5fd85e506820e6467f84471a210e663978399086b187c33a439997f61d4a1a0c5cd0bca0ee42f781f50786008c009839307320d0467f439997f6029c00980950d4234421a0c3b90046004c1c98bfb1ded039e1dc83c30046004c6ab853f078633a421c83b91aae1cbc240867522ca14ea026c1f5078612041dc85cd001a039c6a7803b086a0e641a0852f009a355c3ca91650ce91e561dc8023002614fe3118392809b136c1dc802300262fec2f285d3009a0e4c77b83c31b7a4d0c21084f9126501362e980cb00f201a422c83c309020ee405b8059009a008489b86a304a2299c6b48dbd1ae24d0c19e82890dc206e49624341a6560f0c6ab872f0f2a12048b28340873317340fa8d4f086a136c05c802314de0e6429f88a1070e1d4c396932b06830f0c1a08d5691430e6449a479580260ee401183930c46355a29fc0b9004610dc208439983ea17341e180b900460e646ab853f08210e662e681f51a9e10d426d83b90732179429f8023017229bc47b43998b9a07d46a784350046136c1e183b9002622841c9861f073217443ca8d548733008c05c8398914310d401180b914de0ee41c3914f23b510d61dc88a1086914fe01180b914de35b221ac3b90786332401180b900f214fc5378013072210d44ad8d571adb17948ed495b8772256a29fc3b91992008c0098391090202d40538d6d226e163c29f81e50e5e355a6b6c02300260e44664844e9ad743cc2e44d4d8b9e33ee2a085ac926b12242478934977b15640b5494398461f34901493b903a13222f3c4c10ddd1736006812f001a04c43c981f5001a040c05a80a7025a354c2e68da9077636fc0f581e30bce177c2eb84eb1b8e13e449d835f06c624cc4a188ad8d3e444a2e6c00d025a354c05a80a70b9a07aa2ecc6e705d917361dc85ef03ea00340968d531a9a36fc22c85cd00b2359405b80b5014e0134011801303c605cc2ec91270c3e35ec1c9828301ae106422388ff19f6046c034803b246517660fa8dbf08b217345de80591aca1e4c00680e71a9e1d4c98c872b0bb235ec6e3828301ae06e427c88ad128e1b1c90382cb21f135363c9865f1a99353e0068d4f1ad604bc0988d8c9ad7353c0fa80571a4a0f147894d4f801a040c99d81f50772015c6a78d250786340c9974d4f801a040c99d81f5016a029c09788ff09f2363c67ec5d303d523de0098ef7072523261638332918310b4252467fa11241cc33e90008b9717842ed875283eb07d498c8cfc83eb19fc2e583b900b6353c46088c903ea40ac1e688f7205107d646488c10cfe172c1dc88f7046207d247bc65f1ad523261dc88c10b9619fc5338d4f00b601647f58231205d230633f85cb001a2304097805b00ae4d6c79848c19a9e016c08183b9017202dc05380211a062ff49b485df09d635b47d584a50d3e1a8c12888ff11ee232446083630a1242ca47bc05b11ee14247298e569adb0ee46b5c0b9014e12a402d878f2241358685b83c92199353e05b91269a9b02e40539121095134462a5932a8cff172c006867f02063b9267ec05b00b233f25f6c48f116519fe2e581390019172e02d800d00ae34ac2e5867f1a211b8603681f10ed519fe995805b00ae34ac073867f1b6202dc2f185d31b5e36cc45686e100b6015c69581b908b601646b080b7016a0a0c06b9207058e0b2c1998d968dc3449c6bb467f80b6015c0988d2a8b97003402d80571a56172c0988db08bdf008c00985851add172e02d8bed1b5e172c00680571a56361c3c783b90046004c08e812d0236353c2ee85e50ba636cc37087530bde1a8c35083930cea1dda2f7c45b00b2016c6b080b7014e35ac33f82830bdd19fe6b6805900b6358405b804d004248a48fb8d4d0cfd35b605b805b004201b433f4d6b816e029c02d80d70bdd35360f882890772087c314867326bd1b8602d85e50bba1e3c1dc872f0a5e1b843bb4bed801a016c02b8d2b0b962fb4688c12d1a9d2fb602d80571a56175c2f18db309de36c2496c6270dda13a22e5c00d00b6015c69580b5014e04b40f58d4e801b0ee405c80a7001a12a403285cb00b624b46c38d850776362a496c5cb00ca1ddc0068bed12592f0e02d885b9a9a35441dd8d4e8eef016c6da83a79b5a0eec6e142cd99f20eec679400d80ca172c496800d016e02d402d8057009a00843bb82cd1ad60e9c6d18d4f1a5634442f181b91b5e19dc22d8cf5007a032c21291271aee0a0c0a5825904ba19fe1288d6c874f3c441dc805710b60e9c6948d4d09f2151433f8fad1b590e9e1d385e31aae1cbc2f0885b1e220ee449fc7530b2224fa1d3c3390776119405c80b7016a01345e18eab1aa206e427c867719f2449c6bc8ebd25920e9c3148dc49d7b01a414180c90f3135ae16680650b9624b402d8d871b0a35241dd85e31b150b363bb80650b9624b400683b900b606bc166847f1b0e361423283bb0672362c2ed8f6f1ad63af46784d6b8f1a02e4053804d003e01a4063803d0f320a3c14484a51b0635ac20c807f02e605dc8f88d3a9edf016c6c380571a4a13e423280b9016e4b241d386290c5e1b046c942cd80ca016c16682c31a213af62f08fab0ea517be15c8d76859b0ee449680650b963c440068ebd0b2207443a685ef1f5606bc02b8f6f1a6633fc06382cc9f5702e405384450949))) (q (ReplayFast.packedGroup 6 0x17128fdc02d14c547c62cb8b569877162c1c48c3a91d7218c42491b6801b00344754c278dfa309a8f2c02b005a095c05f8a62a1d702ec05e90eaa3b70a7c8de51d3906631428d0c6932495465628e8c350e3545ce24786caa267126c0604023804644ca609c68d182545be40c886aa26702e4531512d86ae298a61ac58f1102222440e8847186921e62ff86fb10f2497a88fc82310a543e623b82a121d500ee01d814aa1e70d5c1a48626a1d7095c0178a6297431bec5d08c2a98bf317c45250d186fa4a1a860c0e1095142f63318601205d236633188d8a173473c85ac86d0d9541be38086ad0eb940be3868656a0531ab456250138d5a2d42803d0131f1216fc80b50058b3e357a800c5950b2e2cc2608c4b1182245cc2644b618b3e2d827f5c5951b753fa6418883e9fcf041438c4fe5817607aa255c4ab0e353f8e355862a9f770d8c8ad4fb78cc2196433383ae9f63126429985e89f5b1aac87b4fab8096114a7b7c51b0a0e2ba279ec37f08a53c4642888a70ebd3bde35691ee9de706f40604c798ff231e2771c5f91dc53ba664486109dcb146c28e8afe9dc71be48854ebd852a0af2755c50f1671394e100829d04ad3716380821d0bb536e63498b84984f14446134001850a00025ddc1b317752fbe23791fe8ff706e43fd464f88f6193a031c0d100c523de24088f68dc3037c5f744f580a61b8219fc33f09e936ae35592a69af306d49754d718d1a4aea66fc68b19bd35be23391fa94db032c5364d6d81c6474a6b0c29923c9357e257916e9aab070c8fe4555896a1552623c569188d306634a8c188eab117c3aa4873851a21ca434c05510d1353e2b491329a8316149314d318b0634c2672c57f19c9228602588a08d7b115c35e465f8392197a5dec1c91779254e2c789529a0706fc0924cc38d1a46da619c0fb25f930ae34592a2985315c4661485d818a217260fc76522593076035873b00de30ac8a98c2900da307c9608c1d246a30cc37486e31a0534f639d873d02de00b48df80bd14c6071c02f44438082110a127c29d049d34de21d82751a22025400c801b04a202fc2084d3182c61582688c0ab015a094401784109a0718bc3308914929b122c2e1494580de2514875894c99d314b42f44ce582c61f12497c1fb044d249e299852f125e0d944934cc98a5e1cd2660c8490c2130862968c2097f72fec9514875902221d2610c4b719652fee8e7886d0d992fb634d8cc6978707ec1154ba198421c525a5c6d122ba1c6a04bc0dd012d2bee23b809e94bb07c4970495b863225fa49ec56b1279255e83a908b0cfa400a4a3c68b0d2a1a4c594493f8d2e27f249ec5790aee267249dc58509c924d607180df0bd524ce38883b291ef0f0c6b048c78d5a1aac57d48578e22180432b41f3862a09ac43240ef81de370c42b8dc881df03bc0f948b3a5221b32450c26b0c461f260fe82148f8b12dc2af47b18dde0d343cac609006118ae37c862a8d930d1c53446bd8676106c1ff46bb84021f1232fc4751a6d18c607d87c88c3f072c19945ef8d7602fc35e45db8d5a1d7c45287d7109e0b3c36e86348bab17dc8e286ad1981173614b8228886b011404843a78a1a144c28c8b4a83eb1a64307404d8df617dc961871680271a64885400d8172029c02b83b903ea013400983a7078a0f0c79e84a9002601340fa800d00ae0e9c1e284350a7f04e4774443587720e9c1e2805707863cf41df8f2b0cbe1ae489043a780ae1ae41dc8d2f07820ef46968d290cbe17542f783a71a6213b421a8c7f128d10d602b852b1a5d0e9e02b86b9223d004e02b804d1a9e07d421a8013074e4cac68f43a7877202e405384a907720f0c02b83a714ce3d02009c43500ae01340fa83b900b2004c1e192ff1de64c641188f008027074421a804d03ea003408183b90172029c02b8023002614fc672817f0b9a128c1d38d2d07222fb426d81a48b9b003402680570a7e33940bf81d1086a040c1dc80b9014e15145f684a91a5915162c781a48a7f013402b8ba1086a14146a781f5001a4da41d38d2d26c2123c397931912ae348c2a2853f116606040c1871b11021b243fc45458f2a4d8229fc04d00ae10d49b48d2d2632348c247808f0562231a21ac04d03ea00341dc84350a7e0efc2ed85e10bc6015c35c87530cbe04e4771453f886a015c02686b91a9e07d42e583b90cbe357a21ac04d1a9e07d41dc83a70a7e4d84397843503ea01341d3853f00ae4d841dc85ef0d721d4c311914e8a7f01340fa8057078614fc98c8f008a7f013402b81f5078601641188ef2874f015c75583bf07863ca21a0c58b09d10136006812f00990b361a0871a809b07d402685cd001a353c096853f02060e9c47b83b90a76161427484b70c3e2f0c2e98631077636ac27c8545127a0eec05c80a70046004c499840f1b4a10842a482cd1a7a1dde0c680928c63174c05c80b50046007c6e08da709f224f42a28933081e36e42a484231a820b340c6816a8a8b1ddc1dc87b10a89187e1d388f7077212042f185e10b9e355449f861e8a7f18c41d3c3b90e5e14fc1d3404d8772353c0268a670b990e662b584b10991013602685cd001a0e6409788a091ef2fec3ac48a18772187e6e1853f9a06355a1ccc12d00190d06440856b096224ea073c6930d950136006812d03ea0f0c1dc85cd1a9e01349958a5d1aad) (q (ReplayFast.packedGroup 6 0xfe455d4fe98832021c432814926da40e4a199435090e149c7f491d307f22ce2a1bd34526513fa629390011fd150d69f28adca867021c20c936d10ca052481c915b02b6057c53f8595096210649b69413106a20cc40f88410b56147c29b8125099617140968f42a6534c540189329016e46e28adc595230140e653b8419090e128415b89db056240e262ac51b18aa456a8c0c35f090e146c8c08398a86320d440f8398a84b165c8375401a84a50045678a370b2a506aa17c6ab22e62b2aa12cad5284a2cb2a16d415285701140d1542989161b3a9fbc3850c4d008ea03858f0d3e008c9fb8626a84f0b4c1874c9d862a32741884ae78e022b9aa12c6ad22e540ee25082b713f22c1456d82b1091240eaa11c2b113b950860fd865ca83f17bc80d4d7590da21ac8e790f50eba1d8c36b8d74a77f21b443591cf21ea317467093bea83b02b42d9541b8d561c143ae51b58ff246d2a0cc4750821465e1af915aa2bb4f4c8ae9196a81b08ec18a52538dfa494a9b6d36d2819505e25890fea82b067c0d180d90129504e2589100a8231aac365540f803200bc1c8540da81a15cc2b48b02a81b2c142b68b3ca817180473a53dda7ba1a3c34889eca44712c49115409a8121a3c34889eea8132c9434e8a10a7ef181430193f6927f1a2c49f54078b1e1a7c00d808b071648caa00c6ab22e54ffe15893d48bb71c142ed53fd8ae215ac55653a585a64e929d0c4750b6548ae0388077014a02cc9154c118ad63042995c1fd2653501c9fb531580e6009c9cf4d139faa344c6c64023814e008a850c12505c9008e05c802309521122043c58d010e0e1c1bc838d02262f1c105886521424fdc0ad9328a3a74ae42c991d2a4bf17fc35486829fd315a42e18fe90aa1021e2c68087096e4c52043c58d27fe021c08984e9178e12e425d8213222a029c99593fc99431d3431340878b1a1a7c9e493a11942459422881112802021c27192bd09521ca405c925f0c4d4ffe08993fea80f02dc12853ff8b1a13ac29e84e9097612e45e393ff0e7a1d9c3a986210416084c88a914700b6029c25383eaa80b4fbc18894038382067a9ffc11327fd500634f858d097221940c89232a7ff1a7c2c684eb09d214f45e386ed097212ec31383e70892008c88a53fd812a06929fdc51314094fe6039807506254fde01893f582be4e7a90bc5190a562b8a850cbc7034a067c90b815f014e00c27d1cfa3214217047d34fa38b7a16ec7d153f39f4a427c2df90a6978f01cc5e353f183d6068292fc69f0b1a180c92f807124654fbe0cf81a301b207aa9f6c3f913a948ce9198450a7d74e9417647c7861e1f1c37752778ae649da9f4c34908214f9e3558eeaa7cb0fe46d549f38d1627ca9f1c5ff0d6635d48f753e18d161a5c50553bd8d164ef29b5c6d9063e1a0c87f823b26d54f7e3318736a7bb282c34e8b1ca7b7165c55053d98dce134c398525f8b1a1bb4302860324be13a2650c4eb09d21ca465053d78b3e3baa9ead16725094f4e35686caa7a3197432c93cf88f60eba9e6c1cf06214f2e34f90d0a7931a7c9ba53a18b1a1cf434f838727421d4c3138729257613ac229819110c94f1e2cb85110c554f1666f854ca787167c3ae53a18dda4e822a9c1490aa5491625a9244a7831c3c965c30f06221aec0ad815f25954efe35586810dae1d7a9dec69714312d062b8856916814eee2cb9198a77315d42b989a4a76f20d44159168a76b0d2420a49f38d2a1a5c4f953b3905620d250ac6970d2628529d0c58b070e13a434f80230c0a0d5c9cf8a6301ee02f423593a102d54ec60208090a75f15d42b489c0995343d465453ad96e615545b151f18b2a47c29d5c5730ad22c6a9d4c7110c121bba9d3c59f0b2a2d929d2c6bb061d4e5637686e727294e8e2c5808b0712114a9d0c58b00ee30ec018834908a60644274539f862a0c4414f8250a73b3f4c1188d8aa73715a42b98a86a7332c842b68b6ea72f26042b48982a72b088c33053938b3e2d7a9c8c35b09d1492e378924aa71f13a41ad8cc2a71b0c9c1875389a71215cc2ba89a0a7174e2c544857b13054e2e2b9857512f54e26590857b13894e1e2bf84b7270b012c02384e8988f165441a88a5188e316e8c9814918b54e0e35992a323a247ba9c0c73d0e1e1bba8dcc333061d457e8af871aa36f1a348dc91b6a6ff46dc936d26d10a54df62b5857716354dee1138660a6f30d941b18ad4a6ef1a641b28c80a6eb1cf4889537380960e529b8c4b119014dbe1b28c72a6db15ac2bb857116314dae0a48312a6d303640484c138476304a411c82310a54d962cb875ca6c315dc3f1535f8bee1bec885535b8e220baa640c6f519014d46670875ea69f047441287a7028102660218098a69b1044972c35525c94d2e3f18851254527c634689f096532ca434d869913e52ca650a869d165127c6348868f13e14d260218092a68f2a0c2bd897ca6771a3c3468b2aa213442438d48239046133a997c4bf02ce157a989c46b08214c261a7847308214bfe0de81c106254bf618781c702d54bae2fc868d25c3451430852c386aa03fc8a38a62a577162c216846b09c612e425b8a62a54f145c57f528b88d612a2931c0ad14c5497e0858030a48b167c2a6523f8e06167c9225235996e170a919ca6308d6114a901c1d7130947fe05e8332a3fb167c5b14c4d989a) (ReplayFast.packedGroup 6 0x3cca6b1c113058a358c15b89dd145a2a8c53c82b1023a145c6ba4f33955a0e645444ee9823a145c1ce8f329b5716346d54c1b80ee306a6d5c113280935d6781872f1e0d33660a4819e99531aac3ae8b79a486487249fccd90d0507560ea8b78907f044c162423d808e104a0edc6d921fd0756011823d141e4e6c4f8911f03aa076c7748dab1aea4fb20edcaa9127e076c28985c3029220fc65483109aeb27c43558d7504b507560ea89da847b008c50a823c9dd315a437987f90fea228c41888190b2a17e4355876326d61d7212dc5f90d9a096c77490d0970304bc7814a158d16285211ec23d16f3008c5078865029247c455281db155d12161ad860e847b21940a48a0f047a1212415c7030d564c7c2e2448581e227640ed89da847b21940af8149141e008c88f823d0ae215a454a8ab3090a1aac453877b1ac645cc53b448595422acc38186ab0eb908f688f858f0e7a07540ed8aa90bf21aac11e870f05de2e041628113152508f688f8a292836228c4268833244643fc5bc84ad02264e3a0edc703096a4ae441a8839105622a4932875d063e1aac9e091691465075688f890315422acc48287030a2617e4355875d114622a442691cf108e434434085c50b8608f40ea81db090a330c9628bdf0d7903c62ca80f0a23f16549ed4f119e2243462fc8682a077160c0b18c4f0ac64f349d04fe38b06058c1888c9d279a07042b0843b03412de65bc8a949ac7163c2988113194d31462ff87090d52305e10e8634982b4ecc27f4c1388ea16b2608c47725ca298a5d0c49322652e0625890ff106e214434083f30a3e12c487f88331082130c2c78b810b860d6c240844b011608548a1802f09812e06a189416884f0fe42134b2982c650121ccc3f906ca0e64608882102922144609831493e327c45944b79944e2a4c25a8b7896971cf49cf831500562d2a5bcc593276e4ae25a8c353076d2d2e01784c124252d0688f861495b30d949bf47c78e7a1f1a508c5270a262b62011c023141f058c43249fd8a46143457149f9a83a07aa49fc48b151d1ace37e8c16899f03f409342cda606170a043c0bd094d008e166869f004643441be86b3099e021c5088b7f10e31a5c4fe4087810e1aac345887127fe27e2438c69f0b1e4ffc5078525174245741f991aa859b1acca0484cf059a2dcc7728a06859b1acca048087099e1be41668b4914222c9415885250e362d2c60a8881106a20741cc8865083605249d642cd859a1ace359869f00464344267808710e224fc5058b7727c227f635693fe927f165462a8b510d5a14a431548718d3e434443893e1127e3b944fb493fa7c2147438d86ab1102221c43f91cf0ef643d49f1932b141121c634f837d0b1e165462a893f0d5635d46d583f30892120436546b3899e021c35989f313fa282c4388b1c93fb27cc62a89fd10e22c2a359c087099e27cc35986ab168227dc4388b02968314749ff89ed0916358a582c12d0b891ace35984ce90e314a48c646b38b2a14a47f144cf899e2aec26780230d660df4a03869f21a2474c5c38a1916f616549de82b10d5a21c483746b3899e1acc5bd8595010e2d4c5978b410916147c81d8c508d672acc0118087277e2a72267c4cf155a133c0118b0506fa501c34f90d123a628343598b78960b133c582848b150d2c164ed86ab27ba0ac436793db1ae9133e01184cf160a501c34f90d126da284c5c086b38d221acc1588fe98d9a21b47f4886aa6db1a7c1be91d2960b133c166d409010e4db44fc8b0507f20b329b6ca890962021c9b683f9278a167c55144cf8046133c1be93c9280e1a7c3b391d38cd22194313807302be056c30191d2899f133c6d583f91521133e0118087277e133aa00c47504d94efe28f85950ad240ec42085c3090221940a49223106a207c2588213262a19a439e839909960d6c0818865058a057c0ad91d307e20fac3938352a6570ac43664b5d8b2e2d72915c46b04d94636245918185622d2a8adc6ab27a93b9635593fe859b1aac15893bf0d99008e01182cd0ece4f2262ac5950ae21be428e8c15106a229462d922287a70fcc1ad8448859b021c1e98a9707a62ab41e9802314f22a241af8abd0a420b321e9c08707a62a5454e84cf9b560fe454143d3810e4db401183d315663b942ca903b11021c6c57f9181165d0f4e043936d0046456c53b8a870a360d7c2438c5516ba1c6c4408887111220744008847099e0f4c09c85c8a2b7021c9b680230b2a40e428d91812076220438d8a90a07720cc911814910c940e69f28a709fd3473c87a93e28047008c39e82131fd2163c9e4869f0e561c7416286190416188c43281910dde4b0c2284fe98046198c2f780871fd240e45a486ab207540e67f48aad1fd22a247f48865029240e27f4c0871fd22a544f98a9d0b2a1aac6ba93e5285d3fa604380230cc64db443281491fd22a1c04380230cc64db443281491fd229dc1af848718aa2a827f4c9f309623fa428d915b244620d441b8839103e1dec45484cb231a50027f4d22313e620dc41c8851115229fc9f193e515a5008e7f4858f280e1a7c915802306ee4cac1878315038e057c8e9c20b286e44527f4cfe923a62a22a1ac59f286720c42a751d3810e3fa45418fe9150e3fa40438a710b5614dc28d859521c93fa6043886502923fa454b8aad207329e41af85231822)))) (q (q (ReplayFast.packedGroup 6 0x44c4328fe322ba058c0a485891592102424a893b09d612b41ad8cc3109620c455a910115211256089886502c63f8c8ae8023058a056c0a48d750b1217940d28043042a07f418782d7156a4efc2b68a9088130e64011825b1fc6457408982c510ca056c98a8589081224ec27586e70dda12e4025837b25964e9410a914f064e4f440108ee5076603bc54044098046096c7f1915d022621940b18ab507321d341628a150b121cf42f0852d2746453c2098215005e07f40ff830f063e0b5c37793d109a6102422483f30b3e4e0c5b5439984b6044c7f1802322ba2854432816302b6162439e87530d4a0e642c885b5092a11e43b1893b09d61b9c1bd92cb0cea03bc18f840915fd1d8e1cc825b0226008c7f185910e7a16243a986a522ba28542e981a5011608540fe830f063e2b24204c6ab243a490c3b143998e7a008c2c4825b0ea61a940898d7108120e640d2440984b6044c16280230a5a29947f1915d10ca058c2048b7b16da2bfc2cf80651b99102612d8fe3022621940ad9259031a0b14011852d14ca058c8ae8a150b122ad48208c3b07121b9c376844b25960fcc8a9831f05a6197420450418046096c7f1915d022621940b18ab502b649640c682c50a5a299450a85890e7a104c10a802f03fa07fc187831f05ae1bbc9e884d308960fcc204d38308122daa7f1c0231fc61d9481dc11323553f8e089886502c6056c6ba80230b121cf43a986a51fc624ec2758d7109720e242da9329017e07f48dc4fe382260b14011852f05e135c6275843f0bd12d2e08e8f12941f1c4432c425b942a096c5078b4b1ae215ac55986ab21ee1c6c18f888127b60c3a6b8d21315661c6c2588c5b0b3e2aa2633c4b1095e2a825a5d3ad15392cde35591670e352b5e37991a0948b0d9456b43998b121d4c22292ae8577213485a425b84b60aec54f8a0f156a2a441cc8ac88577008c2c4873d0d4a31fa12dc2bb04b528160ad93cc93eb50cc3fa49e78e0649e43ae425b95924c0c54f8a0f156a15ac355825b0e064daa12dc25b14091326381870514890aee26482bb0ad62a742b58a9308131aac381859f16f21d7215dc0230b121cf463f8409142a2acc01185890e7a31fc2048a9500460aec3558a7706c635c4475884b047643d4187831f0ebe1c0c55042bb8d561d942c48fb122da070c2da847908fa11d422a84990a660ee420c85b70576436486f90d301ae0cf424883ff106b2f7c40a42bb8eca16242998fb122da070c0f085b5017e11f415d90408b531c3459b440982c63f8c188832706521022264c5a913ce008c54e89f50dee1c343878835096229fc633836302921324188881b063e40a493849f5953a15045a5814913ea319e2588a7f06c6132440d9435155127d601187650a66463c41a49e7942a279c2d44835896215043b2858909323ec48b68591038632742da8149031a11d42a7844b18ce20d24f3c9e70dee1c34355936b13b240ec55349e793ea12c4939854100462d2c0a4815b23a61aac8a5825b13cd474e3b2858909323ec48b685b5031a11d48e9937ea4e70d8c9bf4b378eca14cc3be49f5a4e61bdc38686ab26d627d481d8b36a6d7167c8a5875d0292228c9ed8314a4e715045a581490d56452c12d89f4a2971c0c2cf84b522961d728b6c7650a6649ca2d4d16d27820c9c19484090b5145b601185890e7a31fc7f185a995664dac4ed4409a62a008c0b1939f22da008406084090b5234c256bc36315ad4b4e25884b5167540ee354825a9dcb127424a80c0970716342724b5f8a322d7a405d2d32201008e5c18023101507563488ee48047502481d81d51706008c4328149280d505e2b88a98a813008c5c181d5141e2a6462a8aae984f1bc46135407955e1acc55241d5970607540118ac2a80b1bb425c93d08f2b181c3ca4b798d1a2de29dbd3a900612e0e9db8abb17064ffe37c93c4a7eb167c50053ed8b3e316a9f5c37509d14f760178214970721940b181d5276e2dd45c1930316ca1c0c9d38ca8a4f349e427f4c5b910221fc41990f518b6153a66cccd925714f6e11d91cf21a14f162fc868d221544268848610a48f499492388a4a07712dc81d53b7a76e21940a493c50df21acc9ed8a030a524e6a9edc6b315521a6c8e153c5a76e21940b185290df24f149cd8a0aa78b2acc34d92138df2484a359c5110d654ede9db81d5159207549818865029217e4308884b10624ae455553bf824a2aac799831f27d54ede432816303aa2ad29d9c04b14b54eb637c939b8d1a484a9c7c5911b754db619982a70546196a9b5c6ab04b54c7e41d921ca6071a6c3468a18a5d74a9424851d386b6112a12dc69b0de64bac12d91d310d923ae47590d092870a044a152138e2a22048e9c84d243946ae17882c4982b12d460a518d86ca463260acc150a9d46361b18ad09017008c55b41d583aa008c4058ab6a2e749c4435515d85de20fa899c0650471358e18f8f32901707546b18aba8b4f090c40585a6a1ff0bbc33391349e671c0c25a859f22961d826bac02b27e9358e50781d51ac6044c16282ef0d1a2ab45518a2d0e0a167c6544d6383aa283c6b18d749b57167c5884d759aea2a5a6b1c1d51e6636ac089815f02b60b1409282ef1ac53cce2c78a0f03aa2ab45518a970ad612c4381859f0d561d74451881d106648e42a78103029250126bacaa30a1a) (q (ReplayFast.packedGroup 6 0x31f263cc6ed0abe158c1ab9418985f044c63d4c2b8d560aec9b3494389120d84365929103e922362c5845290f343bc2714547863e085c173441da8d23bda17dc3190ff107de35586f90de217fc942814f18be4f54a338881110e06ec15682b3239e20f43bd8c2f18561a0c319863527a6118402a833d043a1e644a181f701d20bd443c8c790a8e10741ff41f785f607dc4468c22a2f31cec8bc50b9a1721a02a45c04b1cf1324e2198c92a9131d942998730a90f1a6459754858496008a905c1bd00e603849055483837a05a2a40c6a3056d51fe1db8b51005e0b6c115547d88be0cf41d04bbd81f62ef2510c1b9144151ee09c81331cd51f162bf87c4a8f30e0435092868ef31c0c3bc9264a8ef1dd410f54759e1613e482554738ae61fe2992cf15264a363aa38d0570c5e412a594c58316513fd602c80571fea0b2c7a1494d8ae6253295cc14d257151be1df90bea28b45140fa4c4d8ae21474626546d825e04b46ab546b9aba18bc6c34f378d5a3cda988c711262151a645191c5909a47124a1c6ad0df61a2c61585ff0d064f4c9ea84610c6a07c44a1546785621a5c9ea494381ae250aa32c381192d518e1c092869f63161c7d845d58e021752a1ac583286944de047913687331a341cc50d18d1a43426b6c3dd1ad930662b98c18a1bf160c86f4c978afe325a681c0f51a05507639e941ca6a7454c02f51c7805e471a602c6f326a511360d68c04889711343a8844aa8c315b43b751978aee465aa2fc29b23b151767568d8d025e3c4a9f8c07300e24fc2a2dc07100ee1142a2cc33f1b9143de0398071014a02bc87b54578dce0402000c0c900014dc62b593709a4704e40968d2292571464295892a8ca3194437754558e221972a29c4b70976469aa28c0f903454e9e0558fe496eb06f48d34b5da74e2d745ba544f84da017aa26c03102be0c42a25c59518b522462cb8890a8930c440e08c9ca88706940d0810928854fee16e86ee84c708fc1314a13a7f6284a99fce891a924cfc685403f865e00fc35a5447870e114aa22c379097213a2a21c07300615106039807506294fc605280af27e139e603b8e78a87f057c08481a2a87b275c2b889dca87715c42e454398ae215cc54142b5814a02c415a543781be07aaa1ac10902c2068a958c6e727a1437e0b090dea3ab1d4c95881a0977f46b45df403fa3aa00fc12e808294db00f4536543383fa0952a18c0651b513a4e0e391a69cf30d24018453f8a7e3a4c68b81331cf114fea17853f1a5d50be096812f1aa50a7e14f8256848b19f4122541d805e00ac39d91a7118602f4a0dca6f00bd50261aa840ea80f0bac5f382e6a7b71a9c0a753c1854608a29d0d3a10ac505660ac819f037e04029dfc40b089143ee2c184bf02c243ec9d1d4190ac543ee2c190fb0abe10440b09146a427484c75a538fa22a042416252178a52485a9bfc2eb26d703f43775343a1aa4d0c8705329821200c244dc04511354c563788878a04343a4854875b21c93f7e8108d9f04623f7a7fdcdcd1ff6410a981c2a5045145b68b693eea5973f5c6c78231202d4a9e52c83211469400682785c11f212cf68008b3c9e533f8c79452739b224064938c2311fb1490e2c690ef0062042c272521d811e49aa909d2131e392cf6599859f1679484e0978d9a9423147c50851d383321d4a8dcca4b0642289a8d2c58918fd468607c86ee89931be4264518f838616ca8b6c1c3033d44de2c78bf8a1f7160c2ae50f783d60672641cc83190d021604281a0a1bf12fc2af4ff78d2a493262fcc5f1dd53f8e2928ff69e4b14947f14d31989e34c425e841095fb1aac8b04a059e4a281401086f9142a14140118589022613ac1ad91ba940b00842828a0515fa3c94011849f22ba4a9c5b64afd9e4a2bf401180210a0a162408984eb21b30d6c85ac6f9236d2bf601180210a0a3c9424f8a15140a4c542c4811322ba0b1449d84eb123e219437386ed09720d6c33a815b25964e94661832727a2212c77283b321ea206407793e315f93c9601090b516723c9285aca151dc63c965028f250041410623c83ee9673149459c4ff78a322a4a7f1c5191661101e20391369e4b14140118f251e532a7c2868aaa9e4b1d948c844079816101c3df4d758a5614945394b398a322ce2290cd750a42142c5744d7595ba145459c4d7188621d4a24fcc9f093d28160108fe3140a34a261dcd71187534a66948d718a46143453a4d2994e6145c5494c3b9676145c56f4a05804214140118499004634a42f58a05193a058c2da80bf187534a6011858903be32740b1818d187602fc2da85e90e9a302c2274c3b866630941874c1b9e5234a41e18f2496f729d408e8a228ec728cc08e8aa8893f16241bd8499233a13ac25c849f0e9a114c22481950f7e17aa24fc5890be617a40ca87bf0895125605580a9066510261a383b2873317e4340425b88ee306a010c25b022621940b1815b262a008c2c4873d142a0e6420482b7092a24ec27586e706b6012c965804d0826085418f8763064e00849098b7b093e2b1461d91a5075a30b42f54c3b8dda1b9c87d4b7ba29e2dae7fb903f046237223b1c7530d4a4e3c6b8449584b6044c16284090732285401185890a5a299438d9109110217d42fc85f7109a18541ad84e90dce12e496582d327a22b12204cfe304b50e661cc802304b6) (ReplayFast.packedGroup 6 0x15428292a11bba033c8aa920505b2378410095252a76376a950c13f2566375a721c0e312c3069c5e582b704f22582146c28d037606bc6f08b9f1bad0a36233828d00da4a8472192ef8c5e48646ec4e4380da0a3423392a100aa299c93f87750f324b241e181a72abe374c90c8dd91c864982950c05514ce49fc3ba879925920f0c0d3862910be557c0078dd324c20b1c10f9538848b0a341224cd199a235be9508dd899a318a43178cd11be1223e3ba8a5c834f338c6f781a71bca55846f8863f1bbe55941ef888e94cf034467143f787be37ba0d3d5751bd24bbc6ec8053034e02f405d845907ee374c0e581c5039a06fc6f08dd51bda375c147806b01aa48a49128ce3078635bc53384ed1bd654dc6f8930107460ce46f783e51bc554deab08ce294cf4bbc6ec83f71ba6072c6f0828f034e07146ea806b2aea37a40df8dd701aa014c67183c308b248a4912956714ce18bca9b8df094cf0e8c19c8ddf1bde299c6f15537817a02ec9804d6fa5de37641fb8dd30396378414781a7038a375403595751bd206fc6eb80d500a6338c1e184592452489405e80bb1add2e461dd8b909adf0e946b786292a6d0fdeaa295751bd211649778dd9037a070c0e08ce31baa37b46f080d109f20fdaabacce3017655d45d68ddcaaeb4bbc8a055738266374aab8c0cf19c555bea968de0aadb191c11452ef99c655849778df0aad7119c6f85569857a3772977d2ef1bdd559e67195659bd6455409f81bf1bad5586ab081331ba6072c6f081cd2a45558e2c284e8aac3375c0e08de10386548aaafc4f907494cde1f39336aabb2eb46f4555b858e089aaacc47b076d555e1e180d108b2015414b8c331baa01ac90c86290c820e8c6f892252aaa0b7c6f08293036648a2aaac2270056049aaa9c45706761002aa8c75b1be1553e0058de9054a37c499cc0bf01761d6c6f685b30bae173c6eb81351bd5002e14b8ddd054a54ca004c1b700a20b2c0039229240e47dc005821e800f001c0049338aa9b09fc14b82991bb237840f882cb2a97087c3ce92e8aa9319046f7554781be55166eb813319c5550e6f394911bc955066f483dd1bdd54fe1e183c51bd2173c6f5553d835a0a14402553b80da0a2c91455399bbe0b646ec4f3b869a3ceaa9bc6c11be154d66198dd4825704ac6e955338d8e37c2a98c6c71bd154be16c8dde8aaf11d42ab552d85a6377aa95c23119c55276216949caa5315648a955278c62377aa92c1a724c1548e3ad8deca42b18f490a50bbaa4636a41e190baaa470eec1df8dbeaa430b14a8fc047022d5476517832114a5546e4e58321139954667cc8d49026e3b7aa8bca2d06422942733c137027a04fc73355158b1e1122786cf0d1b093b068b58ec09d9b545476684231bd15456212841b1bcd544e20d92f4aa23012c1cb550f902a2f7c2004e43858e21ca714c315038e0c3a67fce431c5233fa7c3cf871aad3a767528d1b04623a72573c70315cd54361e183bb1b5923ce2bc857b161122fe47988beaa17122c2e45509895e142c26555058d3e5412a83c4b1020a132a479c8b1123a241c47988dd047e239e03b807100ea01cc03d8e331c020fe40a688e6aa0b162c1c3945aaa0714b449d55018e9e4fc2466c8d3119953fe39d857d0ea553f63519112a9f73e440998f0aa9f304bc75354f780e201cc0ce80af014a07ac2c48bc6a9eb02c405794f49d0712d42a74e0b9c163a0aa7ad441066153ce26f8394803b21a400e8d78994f14c46534485895a1b6c24294c2a9e31a7c313517b8ece16cc387917aa9df2a5c2ba897c991f114c227835b07e6323a9cbd3970aea15bc55654eba9d653b6126830ea9d700c40b38310a75f0dd42058bf896e74ebc4e3856f16e553a6345921ea9cf0c6c2ba87f8a9cb0d9466151bb8d2646eaa71c43301ba11ac25251e1a3c21fbaa70c71105d92de65bc8cac982f1c2460b50f3a1e61042a6fcfd91e2e0b2c82a54dd8912321a2abc3550aae298aa6dc2e705d6072c9bf812484c70c5c1314c3f98e630faa6cc24d0629297e00c8a5ea9af00bc11354d58b160e1c271545f88fa517a9e6c1c92799534e027805100aa34aa93cc70324f21d82a68c4af0e0649942cb850724f121e62c68878a5eb0cec20092f506d5533e0218c84a99b506c1a4805ea99701242715241896a4902a64c6ab0d05531e23e913ea98b03dc07c855ea987163427454c18d5a1c048b054bf8dce0b9a7b3c06d00d63d9aa5eca55064228c2a5dc1ad01aa1e62a5cc2a104ad52de23683b483b7165487a883103b61d72a5ac58b09d53d4e2f480e10bd9386e37a85790ff105d67a9817b02ea386a7a9ce0902fe3d4a741cde51d1e05dc741527ba4f60302714c2311c514d069a0813f02663c4aa59c22d04520b6c10154b180520e4aa57c4750ab21e2aa56c54102d552ae1a383aea95318ec37754a781c61292a52c3d50d91528e19e845f0745528605480bd0949527e07e812aa93b11ac9f45499802e5262182c2c1060951ee0e481689a4707349304d09a8f6348c684549b80da01ac7005499805a0e4a3f9c7f30f19525e3508626a7e71d942f94fa39f464fca100c201053a089aa4ad3ef292706fc0cf549188e60d3c1db548f83ae25fa62bc29b18ae44922cdc6af0b361d72a46c2a5045950662928579243d4f4e2ba9274a48f14449234c7d8af2))) (q (q (ReplayFast.packedGroup 6 0x47a46f48d4d02ad00761fb8de50016376431780611ba6039400f8025034e03b41d880c314ce05440608de9059611bc2358de11bda379c195801c876301846e9800b1bb20a0c1658de101da54da141c3f71bca119c0308dd303620a4c03580510f324b2493f877500163764317817d843e003c1d1806519c503b61fb8de508ce002c6ec862f00c205246e981b100d6014414980e517920b1c08084ad02a249fc3cc92070eea4b2427d952b043e003c07683a30f8244ca0a8c3f71bca01846e980e5003e00940d380c314ce03046f4846f08d637b43fd8de6801700ac00581512ae217346ee41518292002c0a8802b02fa0a7415182971bb637846ee83b1172d05f6005953482a30fdc6f28061003e00940d3845508ce11946f88ded054a030408084bf07f9002e015800b054654b4113400b8016299cab88de91bba0a5c5d6400b8c5237846f7863b0c820a0c1fb8de51be2119c030814928ae374c0d8806b00a20a4c0728017003e009401581a717961e6490392c909f213c46f68deb001605446ee817d0fd237a473a82e919c643bc39793350a76379c1f284f482a337846f786411be20a0c1fb8de508ce2e5c6ed815105e6394a0a8c3f71bca01846e9806b03620394149920709e237ac27c8ded00a24b148f4844d02a2375c0b98402972f0fdc6f280611ba601ac0d880e50526481c2788deb09f237b402892c523d22e5c17f8173089a100c6eb400b80164ce46f4428387ee37946f8846700c2374c0d8806b00a20a4c072802d0056069c1638ef11bba55c41138201258a02fc6ed91e905fe055c2a08a631bce35e414148a188da37a21fbc0611ba60fdc4508dd90596378467182c7034e0ccc14c8eca914322843238dee972701846e9801f004a069c5c980e31bc24d8c1658dd891430184016952507650fde0308dd305260394016954108aa11e4239846d1bda379c6f481b900de299c90384ef1bd622841fb83b29143550423c8ded00c2374c22a81b908da37a453380e5052611cc6f3806f240e13bc6f5805124fe1dd431483ad19c604cc6ef8dd71bde191c3978dd90a7a14ec52e85dd0976376c11884e911423772aa0c02d075e0184a92cce307ee45523cec79d14b952a6aa380c0a42b04cc6eb4ef1852e00acaad43b1858e08aa030c3b100c237c4721c2a51bb20a6c9594d6183d6375a030cd61076203ec6ea806b01fa0a4c5e58ef11bba0a5c90a806119c637bc72191491bc9390e6ec805308ce4b1453380cd1bd2390c6eb4061a42a0ec47788ddd052e376402980fb1baa358403582932a864b140308ce2a42b03ec6ea83b11de2377414c8de1052a376c17f82971bb207c46b080bf05260394016923b23d209240ab867d0a82298c6f34ef1aa56376401580fd179637bc6ef82d904561914a544d61876202fc07d8dd5003e00940d481b31bae37846b082a30f973bc467143b1804a007c0d387cb01820ec46f08ddf05aa12523e5c0ad2a4a3764a959568876303ec6ea80e500560c7c3e583b10f5e485423e84771bda379c6bc82ff2a9148563e580fd1796550490a8deeaa831b043e5464994c610442c0855e87631f2ca9180fb1baa06cca928dd900a601ac07e82931796090c1d8845908ae37946f3864929210ec601680fd0f9603ec6ea81b300d60a4ca928dd900a6548c1218025003e069c1d88ded1bd205f495943b19796116c2328de50c9255041d85523803e00940d380c314ce03042388de88f97007c01281a71be21f2c0618a67018237a42379522aa9354bc6ed554388ce118caa147cb9be203ec6ea81b3063e54946ec805300d60a4c072802d005654bc6ed81f105fe1f2c124867d1bce552412187af02ae15043df9522aa9300b400f8025034e115422e8467082237a46f28ba114d11f2e035829301ca1f2c91d87af258a055c23384630a8237948a98de6aa5f0c4412b5525aa5e549232ac64d0caa1bbaa9ac02b045154960158226852707cc13f802b044e07cca928df1052655baa93c3c319c554960f9827f0056552411446518c961942141c5b51bd907ce6ec828f1bc209fc0d383310512376c1418ddd051e378418681f2aa1f06eca9282d51bc106d60dc81b50376374c6ea95271bc152ee02785bb0a0a116c53381a717962014409887d2abe455420c834f08e6448c2a083b72976498431c84bf1ce952ee02785bb14ce069c2d384ef024a374a8b5c45d0902379c766955f0cfa0ceca874401805e0edca4895590766379c6f884791bda11546f783df07b237ac6718de322d616ec19d887d102a2f7c20081fd0cfa376a9cac3dd14d14bbe9ca93a8a59b0a4427c862f2a9507e622e846708c637a46f28de700ee07e290ccde1036e374c0d9953499fb069c0924b8b88ce18bc1d144f589ea37c45c58dd71bca378c1dc848119c60fac67e862925dd33f619c845900aa0e8c09992c91bbe374caab8d231866376416a8dd50522378403594ba971712040d380df19fa0fa227acde51bc6120414d83eb09ea449c6eb44f599c62f2c27a81331ba64b3469180fd0c6e39d227ac0390672116402a8a6715f62e2c6ed8de100da06b414592c50266374c90c92cd1bb2039427a53fb81fa4feaaafca670902379c7668457092154e61539537834e0cca4e8c29b13a14a8609f8dd72542376472192b3aa563772950c33908ce0ef431483a3244a) (ReplayFast.packedGroup 6 0x191c0944037850637a46ee806100b6069c146803708ba115c6f88de7053601dc06040379bba04ac01b8df0825737740da81ad1bb60a241418de914ce338c02782cb00da48a48fb8a5d058e0a34030805b000e069c0be8de700ee030414c812b1bc105f66ee81b5035a376c14482831bd2299c671804f059601b491491f714ba49fc3e681f102fa19f414c824906423782165cddd172a4862146c1ad1bb607c41448ce31bbe0a0c6f48a671bba018402780bf08aa11e4239847b1bda379c6f8817d2a1e06e46e9417d80da49fc3e6817c850737746f7806108da0f74254800f1ada520415b8bcb18fe0916107867480c335bc6f782830f2e379467182451bce0a4c6f183bf1bca37bc3cb8283048a379c1498de30672007c6f88467036a338c02783a3244a2edc14682bd1bc2375c14a80cd00c10a4e1f188c0851b258414142459bca0a0c00f8df108ce1e5c0da8ce3067a0a340668dd705260e8c3fb923b057a0adc14a82591bb607c4122429399c60ee41e284a90bc637aa146c06f0506007c6f882911bca119c671804f176e0af415b829504b248646ed927f0cfa07c444c42838f2e0a341418dda851b0a346f38de51bd235bc0da8ce3266a1fdc91d81f10512018c01b8df12432091414c92da851b37946f4845919c6299c3cb804f000e069c03b93631bb20a0c6ed82bd006e0a646f88de1243254ec8fb8873058e04ae165812a8507069c10dd3190fc906d610d8dd90c5237bc01b8df10c5e37940da8c91050637a46b685af08da0adc0078bf885073af46f780371be2086c6ec862f1bca18a40da8c911bce338c6ed82831bc61e5c5d442838cfa1204231803907923b3497a860d0cdd06d61dc821b1bb237bc01b8df105220f741ef83d91bd2378c0da81a700b61f946ed8deb0c5252446f481a722d616dc2e08d60836b11e42398ded1bce01bc1ec8de307be37ac1dc8ce3036a52ea10dc2972aba18a490d8ddb034e17bc6f88297258e086c6f28ce3051a33446f6421b852e04a44504203840608a20d6cebd1bb905f615c8259048905b60038cfc82a311641dd8a1c825337bc200956c8243377c16c9572813703b45e182d922a901866ed81ad2a75007e00f8ce3025237746f78471228202ac976401f825237746f78471034e03b41528641258d00760708471266d003e25285870951002e0d791f88013038c4e84007834e009400f802d07ee37940058dd5000e1154233846508be11646f88ded1bce37a42ac840f0cbe390c772400780c2374caa280070806449c6ee4007801e0a0c6ec83f71bca01846e98293000e05446f8862f001200746f04007817e003c1418dd9000e37b41fb8de500c2374c072809b14ce55c46f48ddd17260a6c14a81211be2376c3cf862f111d054600782831bb201846e9829301ca0a9c1508de11bb606dc16588c4801f0a0c6ec80071bda0fdc6f280611ba6069c2788deb001e299cab881511bd2377405f85cf17260a6c14a85ad1be2376c3178a5d20b60caa007c3f71bca01846e984f11bd60a0c6ec80071bda007c012800f0356375c2e98ce302da08c46ee87ff23b105b605f8d54801f0a0c6ec817d1bc2003c00ec2992565003e00782c702fa54dc6f0400f800e37b41d8800f1be2007423e930102d905f61fb8de500c2374c1418dd900a20a4c16583b1001e37c400e92c502da0e7c1418dd900c2374c02880e504361dac02e8ce282db01846e9829300a248a48fb9225050637641fb817d1bc9003e1d882831bb2001c6f6800b1baa0fdc6f280611ba60144149801f0c5e13d4914922523ee54ac10f8ddd001e05b41d195271bd113d60038ded0016375400f8025034e01bc6f384750ab20ff406043b187623774201c28301d90ec61418dd907ee37940308dd300a20a4c14d82951be2376c317806d23962972141c0071bda0a0c14e8ddb054a37c40368293052e3774ab880611ba601441518de1036e1e64074832b017e069c2da432b801637541fb8de50a8215643aa8de68507002c6ea80ff00562f2c11382291cea18ec6f74151803e00940d380c314ce03042378de8800f00ac0038dd905060a8caad80071bb20a0c15180611ba606e41fb8de509f2002c6ea829301ca0544903806d1bb60c34729415180560542141c0071bb200ac6f08283065655c46ee829702a305443148228865737841fb8de501ca01846e98283144248240038dd9037213e40288293240e54ec6ed829d003a5542141c0071bb20b1c0308dd30056553c113400780c2374c00382cb07623782003d52b1bba0fdc6f282831be218bc19580611ba606e427c829301ca05440039206876354ac6ee83f71bca0a0c6f8862f0656069c464432b87ee37940308dd301ca0a5414c8ddb1bc20b2c3ce8a20850754ac6ee829b050600760058dd5005a00ac036806f1bb600746f34283aa56377414d952300c2374c0dc83f71bca13e414980e5240e0b1c16595391bc1007623b825702ce298a005c01d0016377200ec01d1be201846e9801f004a069c14d9523295200746f880611ba606c403583f71bca0144149845508ee11f423887991bce37b46f492c9067a13e4a9383a08017002c076d52b1bb100760058dd92566007405f83f71bca002c6ec862f00c2374c0d880e5034e0a5414c8ddb1bc207c4aa682ff05964b342788873050637b46f587b914ce)) (q (ReplayFast.packedGroup 6 0x1b8c37485ef0cba11ec39d9153227e017a8e3c029238d47a637a92529e231a347884ad98d1a2b62654c68d19513ede3868fb6889b034c22650fb802e43ea8eec4bd2561460634b9180a31704c4a1750bb8b024efa61dcd75187530f62b98c3c91d71a3447550b38ad6488a576c55b25852b86570859715d91b263d486c9089d42c62dd904e8eef03643bb4daf808e462a230c461083616fc35e883510f910e6022834908720e4a6d3c1c721d91efe2ac87be9b470a8461245af8b5e42ec1e283c1077a369a2d7c5af1b460f2c1e38dae9b4742c41e68da28b5f16bc85948d791ae41928ecc5850a5e1d942f451cb8b0e1a7c24c917386fa11228b5c2a3045945a60eb8988987f15cc1b2851d187d12ae29484ab2331459e2b9950aa2ab008c8a8c6a326e91de608e8778989b1c3485e930d054a24ba27fc4af0dfa14742b88715189a220443f881d104e542409684fea2830fc450f83eea26714c464f477583861dd23bcc32105821de22d8c5810b61230634a88c0a24b51a48374c438dea310a88dc52f09c94326297812501ea03f449d505ba93e048c27249f58ade05344fa5001a2ce1c5a7a5c52d28c93c9e2bb936e8f971bd43e54ef186c650c2765c35b250d3a2e35192be982f17dc60b4185829201e40c24e6d86361a5c3b74b4b8a322d2a2d7c5af2191390e39d84b7270e296a6f8cf53094a17a259bc68b166d37be426881d0c221cfc91c4b878d561ab45c34deda9f6360a6f5cf9f1e3204cc6c94de98bfe4a4a3e9c31b00f615ec3e9826891670ac44594de78b06058ca0a4de58c12095a15dc6930d560aec6614b33a2e61b2a27dc6ad09f527f650889fd15b6145c5994de3809253ca29ac56d0a69378680090509bbf165c8b4420385d20bac15182029bbb3dfc77781331ab9376e100830f062a0a8c0e383329bb30cb4806480b8a5e4542340c3f910161a026ebc7290ea537564278c168fe700f41b487f300fd374e09486589b4b16340d24d7987ce12826b7c963062e25da6b6c31b13b935860b4816f039215726a6cda708423692685cdfb1e4d33f6065803526aa4cd2671c353075d2e8e0558ba299a3043c0848794979701245c74bc98d5643425e2c1a10082067a5dbc0471767010c0d141e9814a02bc0f44ba9847e118a5cbc6831d160c0a3dbc09f0f6e0c3a5c9cecf276d2d6607b816a94cf03dc0de816a944303640208092943b0d4c1d949d1897e12f488a4961a8361bba464c5690b2a48442a748c5805e0952459c6970d5a22cc5f648c189161b2a450c36503e922661c48340911f1d3c22948738db215e462148538e3605043d288889007214c40183ce90d315ec34a876e8ff7415480182ff1ee51f960328d908f9715e40828c42874f0e9c3e585250a522cca3e5c3a70f962d923e6c49903d91f2e1d3851f16751f065ac859716e11e7e356914a8f3b07248d34797a8ba1e5c736813d1a491e5e09b81311a151dd68a685b28ee31b9c17447559e96373c0978ed88c8b02ec11445cd9b8e372c3ad8d9a8b5f42ec1e48db08b5b30cc17445518d46129229ac3f919be154227dc6930bee1b2c948860e8243016409044f588f22f8a239d3412a31118e345925e88070deca5a440184b2008a1fbc4b527d90ec618a830f0292358a195c505185d0b461ad83f3226d0b2e19082c1023a1464168429d847e0b04190831706050a4e373828d8226530c141c35b0c2908863b3911283f30dec29e41f3802e0424a0a41b5a8824ebc1068207006106b63518022834f1d3c3a6844908a205f606e809082db1cf45e2412b8d464872094c6e505cd03b622d81bb1009018615391dc803f10cc642801b2625001e00381f3000e04a46f0828500c23772003c0ed000e04ac6f2801f015a02ac0d381f91be237bc31f912481db001c07687ca825705b46e9801f08b204aa076c1fb003e02ac1148def25e21904ab58de4800f001c0768dd9025354b48d9400782da374c00f8ce3000e04a2030cce3003e05b40308dd2800f001c671823102fa07ec6ec417d803e02ac6718231044e3762003cde101da37640b68dd3003e338c00381299bba018606f9214800f001c0368ddb02da374c00f8ce3025237bc030921a800f05b46e981b7003e030c0558ce3009e48a4912817d000e378c6f792f124023794314815082fb05b46e9801f0257338c094d11b2429001e00f80a7014a001c5e58ddf05b604860fd8f3a81db05b46e9801f19c604cc6eb80df1d95026e13582b6806f144428e8a92803f00dc0768037003e0a946f89531003e0a946f8803719c604846f78ddf07ba0f9c1f18de51bd6378c950809a824337bc09087711bc904860948bc319c604a401b81211bae377c04d872f0bc614f2094c01f054a37c414e8ddb00da0a8c6f0827f017e02c402c80370c8a08840958de70526378c19c8128825737c46ed806d067a04a631484672ae2338c0278007034e2f2c79d8de3077e0e8c9128125245206dc6e9401f80b200dcab88ce3009e069c5e581291bd248346f3806f0256379422f833d1bde007c6ef8df12402481449782d905b60a1c314863b1bc2374c37781b7245248941d1886907720f141df8ded1bd6378ca9f872f0a6904ae0948de900b2069c23680c1005237bc32383dd176504a66f78037240201863209532806f37746f78061050637a401b8dd9052e) (ReplayFast.packedGroup 6 0x36be0068daea54300349504da7801a369a4e8c00d13a11e56006879499a300346684b93801a2e4a0dac00d03694836006920c9e77003479d52d7801a522a004c00d001101860068060a55b0034a754c39801a30e243cc00d10f149ee006927aa4db0034a2f5243801a513273cc00d1cf1482e0069442a38f00349c751bf801a490a772c00d1dc92e860068ba08f6300343d84385801a0e128cdc00d2559464e00691c6a1db00348765173801a466a607c00d181d30b60068c2ca22b003488a40c1801a0302018c00d006143be00690eea1e30034878514592f20c6c4e950d39d16281284cc31912f11b6600680bd29424b5a0fac00d011e33544a991372416068a053c57706ca029c36b86d924da07d2631c52518c5154e047913703460fcc2a9426384c64d9a42ac693263d098e1318854a10b4b4413e4c8987f23222631cf2718c52b7e23e85b2948b2b7c5228af8989f08346274af586ca29ca575caf515d52fe6126858f011e42141a5835517f14216006944d00620c34a284c4f801a31dc627824d097d2dd65ba81a48fb306f40c581e286eb0dd43ec5031861a46fa449c4f911253fd6006810f26513fb606f8ebc941f088c5074f47a6d604926a6cd4d19e53cde19c83689e1312bc6214f03a0ce3f5431790849df31a64a30454d88361532751c84d0c2939ae1188ef89cd335246c785bf1b1536de1ad8b8099d31a7c8b94c6f858614fa61fc1051cd12e062868d20923f15fc637491397023a8a487c13d026e39aa484d1630a5e1b9c49d417f9f0e05fc67f48ff8a82103a0cec0950339233e08994309177426478f46fb8d42469205bc4f91e05029e34c8c3e80b71a642fb914480b314ec239405789be14ea006c00d11fe244c467891f0df6242433680b7014e0af402b805b00b2083c45d8697056240447e4862f2001233e48488ff12264d1433488cf121e246610e85d491ff23fc484c057016e029c02c82bd24e523fe02b86670cca247c48786932622233c37f910b0bf22462315c58519d113362c285e881731a2c35486ca816b15bc17d40579b6e23fc02b85051212165c266891f0c561aac48c4057921202e405a805900ae23fc2d98597099a247c92385110c560c7c7fa86ad119e53844894db791fe3cdc7a3891f0df21c5443f90f51b6e41bc8c98f09122536de79b8f47123e1be438a887f21ea36dc4898f09195a2462784c31f00b2015ca7082f09b6f02e405b805900ae18a435686c11b6e13e477d8d35263208c47844db780b601647f68db7263208c48184f4da1323c727a3c00d017202dc02d80570b5214cc48986c10d5a23fc8698f4709f251a48744f37801a02e405b805b00ae23fca37891f0b523d3448986c109da13bc79b546f8a3223fa7a6c8ff001a02e405b85a912261b04356805b00ae51a486b84f11e9951a63349125121d50ae024942aa8cb12dc3de48f791ee370ca3790cc91ef23dca868db4925b1a7c1c3858b125951761be94f0a8af03fca0a4ca38cd20e0429887310e9a1d3c65154318b1a13aa625c6e50dce14c4625542fa34213646d753f788422172644ccc319120e629f6cf9d27d73c5c0998d90a3c326f42cf89b69de701cc77947d582ee0002131c7d504c5054619c815123c20daa9dfc559277d3836034806f1c194efe18791a6801716fc00553b787fa17aa601c1ab18054ebe33e9204a54b2aac2cf8ab48103115c2108491254a02029bac06d00d201bc719536f8a5a4d962c284eaa44f43bc274502d89e213bc8165099a13213e42779096a133426427890a69ae301542339226885f10bc6b85363896a2a529aac4ed1e1d497e729827ca3d31cec37784bf897e12f40184f3986aa3b3a6fdc6ed24bd342e6fd8d0b1bf2109479c49a78d461f324ccc999134e266c49e91e897cb2eb405f8be4a68317cc0e185e8a67335fc3638dc29f0704dc7c15337a9f2360a8e4c24f23920b9a99ac4770821302625f810091272e446048bf481ab01ac449400b88ae035400588e0a60302a405e84a88cd719ac84152fb896e12fc08b52f5993a0cb2976d2ed03394bc61b790baa5db4bec0e24e3180da0a049144be581c612a257ad2170a262bd2494c06d00d238c2450c92917ca51f2411c57706ca208c4504aeba42e2bac2938b649e3713b42778f1aa5b7072423a91a9005a29ba21ac44f086a1122966c08f0d4648ca964c4770f154b1e6718660a5871bcc34982fa9a0f341c4404e6f802a52c2686cd0d026e39ba680c1351a014ace355868b1ea125de4bb856f149d4ac62f681bf1ea54a8610493f691c7012c31188e2a5274a4c4bb417b82f60002949c32112e93d4e7a981e30bd9341e40e8d06a4bf04043ca4e959d2a51b47765253a9de15e42b88982851f0a3c1458fc6a2d345a455d4d619ac2158a27ec4b50b3e13f2920c32124c9488e19091869e4f1a64793521d8ad6541a6f4c7011bd148663819364a42b1a2ca6442638d22098a908c56d2481481e34994c0974b070c5d250fb805643ea8eec6ed23b928163068a0480431834010449f8a5a127a000c1b3000124a622f8928a40b106caa9511b8b0a446a5c8c459172145e63519178a31309c48c451e78b164faa01fd1e7007d329e2c58ca6992711ac64951df88ee477a7d8c7651f6130c62bf8c30944306545104a678316299a8e0c069293507160e291c0a3f3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x283e3048a0ea063071c81854f18d263b1a636c58318d9312e3348c4a974b03845d250fb805a43ea8f3c60329e138360358e0ca32b12e48f34c358ae24652439c57118691b4e3698872836b16040da50b98d1642e2626c66318991a06347868099fb108467e553d81a654f28bdc1cf22f5250e34c894298571a4c6154ad98aee2b62956d3f9255956de33c9344ab6b275c18b8a4aab67276418d897e92b7256c52644ab957626245548597095556c64f1831714ad56be4eb831b12f956b64bd831b13a956ae4f1831b1311555e52b831913114b1e37392c6a9f30dbc3e654c5803602340249232a757045c01680f7298a53e495650c5a18a43541df8dcca733426c6cf83bf212135869d59398995f358420880bd195e555aad4c3a72105569ea5c865a872f0d340248396ab4b30b40cf55a3aa063502a95c2c3244d54960978f44a7230b0c9c8861496631ef464e49a9935215bc59854198952112a4dfc5690aea26fa9dcd52b16f93eb67d6831f28322a629b1c57912fd2c769b18a9293835474a9249a5963a27042b689a4963b15bc2bd8b1c938f4ee44e3857b1649540e1c183712a7643bca8155a189c613ac25c953aab3f55ac8f954578ea21d2437791a128ad567610d830eab3714b44d58b4a8aa70d6c2a9558bab16294aacccaa52a122a62aaec0232ab9562e18c898496bf14a45af557b8d564862a95c575139152164dc857b16252c0628c8b00a82f0434878c4b922293e5e1bd948a9dbf044ca6182132b152c0e0b18c9c93eb00b409342bf84ee0afa4d7c02f06a243c24d5c1270cf212ec49d49a1896a167c4fa4999934215ecabd493d927a26642bd856f1605268e2b4899e91e726bc47989a293331d0c49e89ab1331385e78581371b05224e7cd8f971c2e3e4c7ca88931dbd4e4e1c1804709d54df61878e29066547c68f8939296c30c44187815b290a0302583d37d160e15b459f4b45a82e2ada3e0c7c10b2a2d82590d52b168a2c824d7c8f3135d55f6abe8984ab2f52441f55595930e0c6c4f0559382ce4e7a51fc31714a128f6089891e947728ec51e8577147d28ee2b98571147556467fa82c489ff13fc5265347a68e15e42bb897aab1f13fc4bf429d93ae292c14e8a9cab1b0b14907951ea843508487849c7a772271aac5c20b21dd56262c68113288a139425d911495ab15ec56a55879ac231eaac2c6a31731560e3008b46ab0303dc64e557f81ba4d224d0c9bf0ada2682abec31b13bd55ee2b78b1a93d31a2c34b89e8aaf310fc1c754198df2506492589850ad6346455755778f2a1962abac61d2ac953c61bb94f0aae7468408b55718086011c0d252a18c024c341a393d0968f0e1ca784b23a1de138a584c4bf0ab924b65848b230aee2d1a101c6a1254104a6a78892d0dca1ba4376820301ea049405d81cb025155be14b8bdaaad702ac05f84a6871b18041c6954aaad3089435f51fd88da11c442b4605a3fa017a285c9db06362602094c605045204a201bc0371546142c54b5567a922112aab2c4d30ddd2f3e0e38bceaac34d2413e4ead9b1a3ab409c8f98aabf04941744b358a32149459a49a38aee268a9a5c68f07f24d2aaaec9df062e294a584c5710ae62c2252ac9e1062e2952aadc371237d318618f8c60a8e71a64a394d6f9ade0c6418d89ccaab300bc00d8214a7274e4c5b755578f8a11d46b04b458aee2d126b0c4b70afe358407b8562935715b44d5555380462dd2aa8d50309d215fc2d5546590ca008ca32554f8dde1d2c272554d8e7612dc37751fd814600fa1a2d1fd0689552e8778e74aa930c9c19480c0a327006c8c9554798660c4211ec23d0589551616a92d5a5aa0492aa1c6ed0c0e1394a9dc1152a7516b62d68310aa831ffc20854cba9961392a9fc46d19c513fe2cb84fe8fa71a743e9553b821a00c2a9cc4af0f9554de2bc856b137d374e38882990536374aa9ac3112a6730cc176553184465152604c161181154b639d84b72752530c1c1837b06e243ec018552b8ae615c45835527897e2e4aa92ccad1581548e07a82eaaa3321fc87a8881239e2f24670cce11959543e07b8116aa1b43bc1ba550b8d5623020fac58f03e9530651186ff298229ec9428881239e542c18f830f04762f2453f550ba50a21fc87a8cad14fd541e3b39154a9f7058c68c8c4f29f3073c64e54f3841a00c2571c5870be52b8657085950b3e2b8a8c3c08f0b1e0682182c32121ea1f6c8c38591060a05243e254ef8b2a2532007c0bd001d53ae34992688aa7163c2a954c1a9760cb433a82f120a952ee5118321148d3c7678e8d9b02663e9273fc6f31cfd52c6a4c9226a95311e4671549f8aea4932a4dc04b21dd4346425881921a1525687784e495a30adc7c44899820222640184993932615ec2ba8ad09327264c2b9898ca91713a4a37c4bb09720834a34c20700612fc60558bf0a1334264523545fa9323cea31bc6410c6e536aa28c1bf24c1513605680bd03c53cd62c68c7b09ca12ec5ba48a18a9222826a6cd4d1e6a106c2128cf696eb2dd40d154438a7a50c2a17cc850be545f62c9917c95f32be428c8ae4a8071464566538fa6324fba9b5cc3329294d166c09494a6530adc80c531f9e8e0bb2963c6ed258d4c660e39402a623483c0b5400d801a50ba913c00d244d3bce0068ef2a3d300348f444bf801a12fa6fdc00d1bf5) (q (ReplayFast.packedGroup 6 0x9c418a4b6da96e33d49ca4b538c46470a57fd011201e0efc6b945218a422db45a9850915fd470e9ee839493430c644d0445388a609b28b3c02d0036045a8b2c53b1876344a798c4a124fa1bfa0f2d30b03c933e61a9914719c533d632183528ed30a9c3b44cf399e633e41dd8cf49acf0f241df8f30867f0cfc6b3512f8dda1b9ca1050e38416084ca9550c7a6723742804c3c321c519f686b90c70cfa4022755c7910f0a0eec3c74e1da0fa36441e4905e96671aac59948d791ae3aac70e8d8aa1d3149c28b8b64a17743a481f86c721b9417627c906c9f77364483e83c320d53eb630386091eeb54ec1624e199c3241727b7d4c723e617aa793c5790ad6270a56fd30515bd3aae9ab83bb1b093a7e07084a69cdb0b14023912e969319341754af58702084ca31875105862bd2579c6ad21152ba65a48ae915ba141c5794b4996923dbc2848b6296933aac5a44e199b1a0efc8334b4186c62d047dd4c89877e3dd2639c7530c4219ba41dc6f50fc620ec1b1860f0db632024cdcb0f0ade266a4dec5730ada15ec4de40ddaa0a0e1c2c5869f288a48cc02192270412024405680dd14c645924f5c9670af627aa633c519162530d661a857b0ada25aa61ac9650ade27b24e0c9c1150e15bc4bd4b6f92fa15bc54a4b3fa6c62a4a1e9c84d239e330c1e98398935b54dc59f856f13592d2e25b80b50692158a4cfc56f0ada267a0fccc7b03f2247a592d29d12a604ac0fe807500960d2496b924321be479258eca8906ca2a5a585d49108912bd6105922695af2c2c2bb85711649295e1908ef6947f01d44e5c0711c31154e081855290e715e443949c586c22bd24e0c57b0ada260228ed5b50a3a0c1249ec73f127926ae92192f50061245e5b7856f138921ce2b5898090a752441f447dd98ce2c723d2c387123d1d8e1268719862a38a45ac46ffa3ce4452346c5590392478a263d36f0957081ca814305947e277205ac4b727461f1202ec05d0a3202d455441838d1649a205ac05d0a3228a40c180b485975414a6a8387282e52d214ec5052b11060e0c1805d0a56146414e85050dfe1c4c37889d914ea0e0464b8aa10e2e220c81d897f0ade39b2164c36519110a76107818380ba146437f8aa50d1a470c55241818a322a8a05acfe300bb0174519805d0592017405a89e30e260bc44328d81056e1d8c1588efc816b060402e89890306555c52b80b5153a15e41078ad7158102d614e86ff0e2a21fc44089890de21a4c05a83051565060e02e86ff0e2a22040c08989123a207438982f1058a083c1068ac103062a7490e8f2715662a3c2c093aa830701740c0871305e2083c1628763155219e42558f172b3619d20c0c6ff00ba1c4c178891d0306278c165883f153a0adc8c086970902492c2b5857715662a3c0c091c706ef1a7c1bb90ba83031c4c178805d05621bfc38a8881109a2b049ae8181098e1d8c42942cbab620b1443281030226058c54e87191565060e02e871305e2060c107891d15821a4c41f8a9d24d215ac55994fb0593295c1658aa8830701740c1829d841e2b020c1c7430e82017437f87151102213438982f1107e2a747938c7325522a3c1ad8a7f0d46023c3e68abb0c221b6c61a41819ae604cc09c89c11df905160328d7280bb051402e81d51395051602e871b110221341079367145d0176345891700ba1bfc38a88810fba1c4c1788873028a572cae389ab1c360a720a2c6ff0e2a22243d2871305e22d2c16489ab03aa1bfc4e9806513b204740a181450302060ca7449ab83aa258a164c6ff0e2a221c41e852d0702420c4d58cb32b36199478984ad05922a9a5a5c2b70d161bfc38a8887107a220437881e718a22d2c74f81d52b913a7e4bc89631306123c8c04b4b96963a7c33290191f3a0ac47ccc1d713b93a7e55c94e713c12d2e4b189870562199480c49c18cf23a7a48bc1dd00ba1bfc38a8887107a1c4c1788873056e31443898917138214ec80a8b4b0fc9270610986652796067480c8f17056204744ec4917954e245c4f0811d238e0ac44fa8efc90e7083c02e47e5856227620eec71320750546a9e81dc80bb017437f871510fe43d49cd868b02a21f947d689c08fcb1bfc38a8881103a1d0c38982f1058a040cacc41518e260bc4552959b0fc9017638982f110e6079c37f87151112211c443883d27362adc901898518a23e747cc91670aea19d41ef83e50b920ee46a48f951f2601740a847e5a98219d43f248738e260bc437f883f10e628549cd8b452ab921ce38982f1107e1bfc38a939b156e2a6443995cf151521ce55b8713011e1a8c43984b12b7e2abaae7c6ff0e2a221c3bd950aa7371bfc9cd55cd909a4d9aae5cd6f2b8f082c16295c7273d57264ee89d303ae01946a455c78426543aae2c111021630e297ac15f26324bd2ae1c231201957064a98e7902552c2e5858573169156fe3b39178ab7b275c54d8ba914955576aae924cab77275418b8a48a62b0efc6c846a99746303a164c6ff0bfe1aa498a82c90c69524e9308d810cf2524a0ced2611b0219e405481bf03392d2e5a592610cf206fc75649a38d22539a36cc0bb0db126764d1899cab730cb41235203a4062ada6e9c3b306a2138a14bc2971ba5530638994c0989f4a0462740a78a3a029a869c58f21a513f638184fc83ef1a2c0fb4edfa4b63b7aac4d25b2b11) (ReplayFast.packedGroup 6 0x112aaf2d5e50ad215bc4b655e5940e15d44b555e386b653c2af0c5971369341e683871aaa8b15eca6a49eb85621f4a4b2c9eb0aee15e44b2533b8c1a4cea940c583250126764de899c969715fc5a540b58afe02d2651c1cb2a89267e2b4899e86eb12e41ba4c4b9896328a094c387025149de34a92769133465444c46378e2218daad2c5892b4953eea2094faaa731434a9c552da45e54b2aa2d5451139550e304954297f301d45fc55df837a1f12aeed3cd0b655356a6a924cabb70d9430a4935857a0ff449a55d98e7612dc73a4b2d8d562cb2584ce79161102060658080abaf15fc0b38b4aab8b088c1764bf7896e247c5fb8eccab0f1bb4ae294c2a2b71a2c8ad4cafab0e31ec64b8349195d57562d5908120ce41e46c683c315c107360e687c4aba714ac28c898ea80714aca0155d187c60f942f455cf96de52ec1ce94bc987f1be461f81d52051509e90d9426ab9756540fb95aaab9315f42af53bb8a264eeaae3c109040e3fd479d8f39226d272e03a93f10ea2272a043c0a9010d56fea738e42ab53483cad3d54716ea010c80455a3869a182a509cc3923d128065008a12aa230d34a88559b8ca24c0a61fc697187d43468689366ab334e7c12887bcaaff55fc47b555d862a38a4988460ba286182aaa3cbb7282954de103820d23d1504e92d811329160e0c1b8946885f320cc8e787f905f2504a15fc043057d0be617c910ca9cf5624aba8edea98f0ac44f25091a45e325c8488c7aa6674a245b347a58a521e9202dc36500b526de1038f748f4b14644db40dd8f4a0372500c5290a32280261fc2b1200126fe10e811d187d245e4df8916a59b163c966531b96ea531ca16531593160c6452c4db98d1636e2797d2e508a1069e3a681a728b63cba219c43307d149f6835931520bd4106820914096571bd454c4ae799ba2b9c8da44cd8b0a539c2664a459656291233ec39d0cf93caea5b833e9dbb4c6c9994e878b0a49f42754d47827204bc7d794511e5534266848e871a8e04bc76e45e7869a179a7a9cdf1017a3d4aa86c1152a1a54ea6b3cd670621549629c95a895f31c4c2958af89647043408a8031069a2c8a2a3c41d0a8e1752a73c3fd2841535636b8f7a8c6b17dc31a49f782fa11221e9c48107a5259e4b385790ade27da429c8530891531e022900892cf259c2b5896aa90f29442b88a4aa6774ceca434c918d321a6c4ea4b8999222e2461854c1a73e09445ac52e1a5c2262a446c37b1119094605d82511c5123ce35688f2a80b360464e81cb06214dde2bb93769dc3394cad34e8d811e0dbc4d34d4d83c617aa612cc2526f9352e6a5813f026a349a6a5cd4b026e3b82685ce8d1a9a04bc685509186e254ea7d0c4df28b1367e6cf90910792428a759c89b22422ffa4bbd2930ade28ac19089769b2b3acc6ca81391f414e6e2e585cf0862157268dc4e50dce5012687cd0f2736346aa5acd9f1f5204e475c4eb582723ad2a4dd41913c951b65708eb6a8b3459c74d5445837e416aa10d34103c617ca846c11520153ade75b8fa702723672591c11516453cbe9728030949342345248f2ea11f15ac2bc89b4a11b42346ca83c5211d29261e583bd1b2d2896512832114914a2e9458450a5034a0425f855ea01350845ba4f939a9240247c95421812a02a48d35419862e29628ffc0bf23fd32fe2fb8633197e1842809c6ab20250d6630383590cad505ea5d88c721554c5e39d9316a7bb47cc1f54f27803600bc03b91e904d92dbe51483211499142635590130a121ab45b44b4f9b3e428c1e1909a96574f745958b4e93673c9c5a1856f136521ce4398b6e96570d7c1b18b2aa7bb0d841b18b0c91d3232c11f88e8a7431d3c39a53378afa4cba70bce1720a14b860eb8abca31b1a543498b2aa01743bcad15009877e3e5258cc5751631382e7058d9a9ef71bcc970494f9b02253c1884f2f9b360efc84b4b018a4a2c02766d3a10abd3b061d5834d07d92c4628c852916213afe10395909d2b1c145bc4e8fa66e3c2a56dd18d15b5114e3a5873b0e92017ca6684529d0319d41fd4e7b80e201dc05280b3283139ce31186709ce3435c8048dd0969355cc7368b48835719cc93941a9835206ac18089cf0d71398e76b95251b91382e84f83c9211d36f62a48dbc9a1f3a5409c81331cf50cfe19f945882f740fc7bd900b21523b5c0bd8e6298373cbc699485b90b6306a0bfc17f1d39216e738885b025a343a0bace0b11aa0efc0ba80071ce605dc7404e71825e39c47394d0f9a1e3452746cecd1d823afa739ce8d077e3a3a738c139026639c41df8e72a187430c9ee83cb078e370a9eecdad079a42fa644c3c919114eae0168394a1bb4e8c1c78e6f14be044ca4d84e49dab371c7a1812f1da9430e86190dd079237229d1c58d0b1e0e3a9cdd46d1a6510d60568434a72b0c6c934527d8bc623da797cf4107923cba754c4a511ed359e61982e49a5749f46ae4c1b9836359c7548d2aa1d3012c1c94aeba1d22baa9b1c675082649ca9abc67524e543a690b90e8a673162c228530baa1e0c521acc6e706b148762d5921c9c333f5409b8eee9afb35f470c52f5a0fa417c2128e4ca5532b3c2cf8acca4fb3f3c1e18fd2a44f499caa3521d95c242028f1cfc11b9204cc7a24ef5809255ca74dc0490729244e74d823112253a6e74d812f1de9225e890889699eb))) (q (ReplayFast.packedGroup 6 0xa649be461b978619bc15b86d90c362b36a5d832d1fbd264e47b85e31a1d17ae178816b0e4e003c337852f058628742f588f726021dde93080988bd7247c2d5866f15c21ddc19685ea8eef50140f386d98cde343a2f5d4bb215905ae007866f05e20b0c284819d0bd61d940f389fd146e489c0b545eb85e219bc0ce85090db217ac4fe877722f216ac57090e48eef0bc4337850903ce128451b92271a46499ca5d8fa31b2a2b6c57845eba20e1ddc4c98a371a464984a5085ea932752ec196866f2152514468687bd826204f46994777a80a28dca028bc3289a2e8c0b8937d231209cca7f826d13191b66337920f2ab2049c1d9833f146e51345d1861b0d820cb4a5d88c71d763c8c0978da08c372e8c612450989ce13ac373874f0e610676795902282ff2fcc080417d98de399c996409983ce343a007c00f05e202640be872d0e4e22b4a73940f22b23cea0bec20f05860264ac4800f08120bc43118625234a008c4fe816b01de226c250854501bb1ffc8604099801e0264178872d0e4e55d429b821315962ed204cc20f0586003c17882b701322f0c10586230c4a03745b5416b865a17bca0b40dd856e17bc20489fd0eca2b2ca7f8c7f0e62456494c89f30ace1bdc06e8d6f065a05ac0778509224242bc0bf929282d70cb42f788c7297632ac44f40dd84a205ac9cf40998bde10241c38c7b0c46242425085ab01de231c5708dcf1db204f4873400f85e20b0c107800f1dbe0264397872d0e4e14dc45691a50b12084c105819d2a8e186ca2b8a1d0db217bc8f486ef2b4e2bb461280ab017e12942da88f7118e1ddc95487548133003c76f82c3041e0bc42f78099296e03743b2872b004627f419f832d282d03762f7820f115a1284a6791a50b1206943108171067e02fc8ff846b118e3094a5d8a7121263944211909c813317bc1078edf05e2408c46380990eca2b3204cc213041e22b404c832d297642ac75d813d1b4102660118de7184a16242f985e9017e0902007c2c305e2003c397872d0e4e28741058213041e026447b817d01ba14dc2e58acb0bc6186ca5086ef23d22b4c3de832d02ea180e949939881bb14bc06e84a0813317bc107820b0426451446389e9132614dc04c85cb0c362b4c8344099918e17bc834820f1596026410582131786501461280bf15a6180c208898c95a71bbc8f495989327231c2f7852f123e03744c985ab15c22b9a007c2c30426082c72382f11dce408ca5b833f0e4a1cac30c86210dde47a43a98ad3166202a40074ad3865a2b4a811d0c30b5e1c9450e4ee78bde0b0c10782b70426082c72388c71dce408c834c32d297642ba811d4051fc330945d18a369dcf082c1098bc305e21c9430c86ef23d2566419694bb204636841188fe09c8f43bc2734ad394924a4ca5e91b916de0e7408285231d9126fe4fe89be959b008c4fe832d297642aa565c69f220928de694853e937f079c29f47779a161ddc687498d9a1628dc4c68acb15a626fc5664e459d2235440978ee699e325e40eb8a7892bf030420b81c10ee125767238cf1077e39124a4c04f00aa361a234c46908ce41a2498c4710d810cd623e833488cb3f3c2328fd68cfb02cc01483b700ee01d44af895d129219f449848e991d2257aa6ec07512ae257a9e0c6630e65191638782c5041619128afc70f2171309e90d93c1061d1b162ca95e08a23309c9e385110d8a457a641c1bd286d2f5e2448c83012e2f5ca6e496b92d6167c4b456098e1e1d943994cc98e1e3322acbd3cb0932472c1be9596a6d3010c9b448618b222182910c6970d5a4882b03c697244348849954cb78b2e170c65b906eac0b1ab48b056038d161a5c4f150478cda531c15b85ef208d57b638895eca08f2e1c82354dd8af65372a39c6f328e533263b28cc8a3db1c3c8f6560199a2081c8f449f7844627da85cd601058a081c32242d185760b4485c54db8d5643428bfc8c115050d5638787330e8e0b146688ebf0dde536c1aa834b075608941acd3dd06b139fe614917f2775320664086db1cfd580690795ffa80e46bc90082e901760492afec2c5021e042420994068c8b19149e09523aa46501a322c2e905ce19145e9528ba5161282afdc02b002e552c29b4415a5ca1052aefc7752bbd04462c681112856530aafcc1110706530a4fbc70f0dda536a0e6cc33039a27da02dc6f30aee016aafbc375237e0e2408884eaabeb29ac1c984e6a6732a7c2b88abc90771a4c41d4ecd8d5a3d4258cc7070d5a2c6265dc04302f91b263d486c908a12c662cb91b493ef15fc58c48c9896a23224dec58b13ee4ce24cec9bd13392c6625b8ecc933f1bcc65d499d933a267c58c55eda6b603d4a0353fda7fa57b2aafca9d0ae22aeaa93c73b2a4d54862f89576a3db009405794f52abd269e38895211cda03e49ad82e90c7647b4377437f811a0dfc4d355f3a35e0baa729c29f1ca60b9aaf8c0bf054e0ebc33055ef8aee2a5aaadc547125921e6aad88789f57163c0458faa9e7b163c0458f3cabdb2a542b48a9698df31bc2394f978b1e496c0898f96abd70dec46754538cc20f7c32c43d38d5632b459983d3114547ee8fd91a6a5e7163c0cf945306810026982800925e604aaaf4c6ed2ac51b660e486d8abcf0f8c1f384e29ef71a6c7bd462b85e226da2abc4990b0e0dec315852d1a824dbc2f9855723ea) (q (ReplayFast.packedGroup 6 0x6940d18b7522aa0c3c8ec81e12be20cd4779416b85860bc404994f7001e1c348d1816b0c161f1c29b87310e9e181a3e3c70d0b12181e6ed89af0c12181c37689ab041a094461280bf19c64db43e3865a8c170bc4007870d234605ac04982c30c1614dc39884350e9e56dc598460b865a0bc4007870d234605ac16180930eca162439886030dda182c49a88d51162367a49ac12702b2498246ad4bb065a2dec790416b85e21cbc395800f0586024c0b592270e1a235459489fd22aa128449a85af19c61ffc29f49358b5627f45708ed491ab1c348d2858904f224d446a953f132647fc24a93190aa22c0c4bb4993aa7e09e468c830f062209cc0ad8977a3d601946948d7b1a5e371c6d884f90fc924d68d286890b1224d418f91ff092a4c6458185b50bd237c42408551140a28e45728af70e162cca49ac30f04e61a945028a7a82d71c34196816b13fa24d4a5d8b311a46049c85390df15c124d619689352a3a3bc48dc49359c1654fc524416b8b1205ac0939261099e05620b5c589065a2cc446a953f02d509e613c82b6916354748dc806506c636b23bbc4450be505f66858a2482d72924a8e91b902d60d8c6d48d471d85024e178800f0e1a0594397872d0c061bb4300860702fa024c02583932b0a296a049c2f102ca1cbc161800f0c0618040be89090e1a024c67180bd0eed024e16182f1001e059439786030dda18040be83411212247c0f384a111ee024c9138d0e8c071c3437789af225e24bc05f8ce282fb0bc4007870d23460594178872f0586003c386817d19c602f4a2692611a1d05f600782f10e1a0b0c0b2872f02fa489c6ed865b0be24c142efc1e31a1d05f6458853711ee177c0be89350b96111430149358a6e177c0be957f0c0705d46c089928bbf0cb4301417da89a178c67188f682cb0b0c178800f0e1a0594398874f02fa346c28484e503f6012c89784bb19f105f6178800f0e1a059439887650e9e1d34161817d0bbe468c21ad0c32a7e0cfa0bec70d041e23646268213176a1ea4671953f08690596178800f0586198c0b281e7126a31ec0be8977024e133c00b802d2be925de29f85170a4e2a8a0bec093244e05f249ac16503ce0bc400786630586177c51b812724c2133c36c9301229216ba2efc9fd03ce27d49138a3682cb0bc4395800f0cc60b0c0b28c7b22364d9425c858500961d4c1c9843f09990596178872b001e0b0c49a92271fc2376ca2086630e1a08343bf85df23fe125489f8ce3094a1984a1087951bf615f40b285b51a99177e56d820d171e0c3c139875329fe10544bb85df146d25de51b9121132124d6178872b001e198c161870d065a24d49079559024e4dcc57885870ea628545988a3711aa520ca9f8ba5086229242b08b6f2a3a46e44bb8b40926b0bc4395800f0cc60b0c386820d0efe2e3c5788d811a46498457384cf2b9202ec05487510dde24d46f2956095e30cb45788a37289a177c0b888d48bbf51342ef8ce30b5d2cc61968af1a9762632573cd23256126be37789af27a123562d794a90bd117ae15b8bad01c617aa458d09914f629cc4bc8a750d2654e2007c00f0e7a0cb402f83f3048e573c3d5400f801e22c416194f69163003c0578025024e0294038807305e2078c1618d0f0e5e14fc73388d511612b6e8c4934901564df20bec1e702f92b367d78fb5077e354a049d4bb065a024a4fac1e729760cb47d28eb51b3505ae196816b0a2e2dba4c6d21302d7343409e81311a4d024e0f385ab28d9003e00782f1012605ac4c689bf8096081c4df872d0e4e53f4a2f49bfa7464374afb94fd0e422e3a4c6c2c300962f0c33782f1056e483c8e18215024e1ef40ff898c833b069464181a282d7024c007866f05e20b0c0b5819d0e5a1c9c50e88f7137e182e8d285e30c1609ec5ff49bf8a6e1284980915524b24bca305d1a50bc62ffc22294ce82d7024c161816b040e083430592271b02348c930926729764a0405d80bd037e5694a36460b8126003c161816b13ea2f0c178860b0e5a1c9c29b94fd137d27d62c6948a937f2f0c305820d040e19bc8d2858904f609e446385ef034a33fc2f189bf29760cb45389093084a42924dfc9ab25ca26466858a708c1719bc284860b13fa1ef4637898f973650da305c66f234a09e43de416b801e024c1618bc30cde0bc415b920f02d6049c3de87270c1614dc3ff95bf04822b847fd460b8cde2f0c15b890903be2b34aac920f1606130430547bd9d3a186e3de8e628bd702fc2a84093801e19bc1788093081217ac025861b071e470c5c786a30e421c9c652843d01dd186e049804b001e0b0c2f584090cde0bc4484898f040e43bc30d80ef14d612824c7c2f10586242490781270131263639395648eff1d9488346d9802e4eaa2f5c093001e0bc42f5838f28b2012c9b991c3005a0d3409387210e4e441c4df45eb8126003c33782f10586012c48481e702d6081c877861b2bea27d42f5461b8e4e568a2f5c1e718f605f62d58ae102f905ae90781270db1024e007866f05e205ac39687270bd614dc1618a1d012623dc30d812724c2483c88394a08c3714dc337899281270b0c29b82f10e4e1cb430d92271b02348c093926124ce03f4a5d8017241e02a40df95c9220e024c3bf8eb71322167c4c7461b8c361b6429b91071786178c2ee944d14c24d344c64ad3861e) (ReplayFast.packedGroup 6 0x9744098fc701aa03b41298f57061a3f2a584c0e11fa602b41dc8b091faa0f1c1e08fcd29563f3a584cb09015a2c846068fcc964303847e98b1d87923572584c0e11a552b5e6d18fc6947702a436b4a139bba04e45e08e9681c303844fbc0a91aba3dfc36bcddd027215c65e98e9685a31bcc34987f4845f46cc76791ae845717e40478c8f09020b420b0d25302c20964011948704560b04929816104b2008caaf822f0ae108ae115925302c20964011948724a6058412c8023056e0ac4aaf823f22b61b5c99c492d85de406236bc70f05de47247fe438b8cc60e2a2edd16f1751084638782ef058a011c1084571847e0c0e355873f0e860c0c5cb87e10dae15c2131c2b104c515c64558cac8723102c7fa42099a320c7c6dd8591189d05861048161287a4ff439d86a30442494a0b0c16128790846aff82ef0e762e4c4fb952682c34ff41078b450722494c0b08567249e0844a7d86a30ace1cfc117870507a6557a1c8d25302c2159c92782110457289c2b88a2c8423023ca1a873b0e1e0bbc1038f3b1d7e102c89b4209a87257bc5444161a4a62b5c59086a102c228ec10488d9125a08742ed831f1a3208ba104c16114762b5c59082090e76159c998924f07220e14108801b06960d341a48b090e3a1c34390917b0ac6360411594de872343ec929421184220e420b0cad71642159c929924f0e1e2c740b0820914252c763878209176e31e48f44a138422284a56bcad70e1e159c927925305de556c3879177008e580256bca3b24a653ec11787051aa6228c426943915ae2c746614d53995a2b5a117c321290d0026117829b001108be117929c9a9b0bbc23f4d4b94be0cd21c5c69f0e1e1cec46c93cb0c020e2c37791e903f647726a3c70f05de42e269dc70d0e61105ea268ba31de6105c0804d2f81fa17620d4c1a90eb1238607688e09a4f1cf487591a89a3f1634089948a9a371cf41104cf582be33d4a1f4d0da89e1d4a5d0c6a317423cf4ae04cd9974204aa4f5c6f313d5201e2c98569100e49d441c81d119b1232628988c89a0b1c0c35593c295fb1a2c57e4d01a112417478c4caba79643ca276d053209613b48284b9d8c460e3a320cfef206a08c46df42a58c820a9490046038c063d322a9c4b10ad62e74440881d106654242a98d2099071cfc3a085118b2e1442626c597246a48625eec6ed02011fa66d88fb502723b223eac5331f621264820416fa01205ba3b4c4d3072917260eb85750b910d0e83f8d93078641b2157c5410b55096e0bb8e4c834f00c41a681a6803b11fc626801b0e761cf4016802f055e0d0c2f791f90ed252e498285f10c7e091c02f80832352096c3c78e7906020a6c3c28eab065e0ef4a7187930d6a00743ea875886870abc626873d135e1cec37486e3003600b401783f322a639e43d586611d561e141de83fb17ba1e4a157cc4d00361cec016802f25821fa4813822701060cbc157824700be02ec05f82a524ae0fcc8a98e79235209b41a187ab1d561e14180841900aa119ca7181b31e7e1ad2626c73d005e31348138c82989b1cf46268769190752ec1234c4d8dd21b8c39e8343118e19841a789ae97e71c349ef4bb58d2e4caa5d2d15d001e20fa5cdc7350e1a19ba5cac2ef0e1e16b25a0c70d27812cce30086630e1a4f4449780bf054a0ebc85e4b3185de003a266d4272a690cd634d932a82e312545ca4165966212dc37586e71682199c19a81e7174651342c287650a5e1cd49b284cd02e2446477283892562070487781650dce5712266c52f0eca12dc266433596822ccc33386eb066a0b125bdc2b113bd2d0659884b909761bb437586e722c61ffc0f3858d1682142479a81a302b607ac05586bf02423eda5a0c6e722c61ffc25c86ed0dd614c49e88ce30cae0a9437391630ffe079c2c681a30be23bca599cb31097612dc373866322c62ccc26984d103ce23643509552966712e437386ed1896198c9e884bb0dd604842844b31816602c405780a50dd61b9c0f485a90eca14bc39a86bf258e0bbc93d41e9a4b607a2594c8232055194615286512965223e3a6888e9637261c0eb8ab8960b163463d8b83286212ec98d4b038046094a0aacc1102a92bde0388077089d2bc658d859f16252b9e6c785491a752b9609a81371aad2b6e011943294bf4a449b34a4986ca0aea51cc56d269528de18d960693fb141c2cb8571095e48644f388a3115220744238b05247127d637a9360937f0e0476f49af865a017a4c9c52d080520d622b88350d7925de737949914be3cea49ac04314c2085246ac63f23ad115e22b841b10f922ee5309546916340f4411d02d1e0a13b477f47c78ffe22147f286c08a7f14fc73387c7231604ec68f47c79cce3404682465d8562275a305c7d92891181e6a58f1c8c073c6c45d416ba97a54748dc85f702d510fe286816b90462892007c2f1001e1c340b5873d0dd20cb402f87a9087e1cbc817865d08ee0a94a6b8a6e887f05ac39e832d0dd21bac178800f0e1a180caa7843e8c071cf4196805f07e619e435c82470f561e4c2788b6e887f091c3c994bb0a4646e20b5c2f1001e05ac30086630c0505ae16182f10126003c0b5833529ee1c3421f804b137e085420981ff135d10fea6186ed0c050cd62c694f70e1a1cac39787531706550c4678c2f097212ec02589bf072604843e4843f088e)))) (q (q (ReplayFast.packedGroup 6 0x86a022c47d0181002e02a8f7f1aba054402a8f7f00163f4c2f180dd00163f4c1f380551efe178c6ae9271131e3f22005c00b01c201547bf814b03c601547bf81bf1dde01146298d5d1c3204bc2f28e971442441c8fa414b80aa3dfc0f380e1808a01547bf800b032a3a5c6ae812f1dde06fc0f5804500aa3dfc0ca8e971aba04f47ea81990016314c2f2875301c222547e640e1808a01547bf818d1eae065474b8d5d027a3f542e98fd70bca16dc0708fd10a9220d2070cc5300aa3dfc02281990ea606540c6843b117501462f281e6808b01147e68177032e02f46ae8e19181a388c02a8f7f032e06f47ab81c31fae3f3c2408d2b02ee3bbc27c81af1fa201147e68d5d1c3204bc74b84df009203ac0e08fcb029602bc07080bd00a2032c0d9817317763fb47e341b3822e459c07c8648835f1084450419782ee065c70c8d5c832f052c0bb8eef00a2388c06580551efe002c6298d5d025e3a5c5cf8fcb03c650dc3ec8173032e174c2f28f570ea63f5c075845b17763f1c14a826f0622094a0bbc14b008a3f3402a8f7f0016314c0df8d0318663a5c6ae813d02ee3f547ec81af0a7614f42c281a303c506be0df8125005a005c930872326fe1b8430b90c9072905de02a8f7f1a063a5c0228fcd027a3f541f28fd8829701547bf8d5d02a20b140a58eef00aa340c7bf414b829605cc0228fcd1aba04bc74b927309be238c1f28d5d1c463f3c3118de30cde0d243148cfd1fa1052e0228fcd1aba01547bf8fd902960f940a8cfd51c3204f46818e968297002c6ae80551efe052c89c8e1882973f6400580451f9a357402a8f7f0c463e8474b812f22723bba022cb1d1c4610941ad848100aa3dfc0228151173e052a0a8c0551efe03846ae842502a209645fa878d0fd621f42db898e82a301547bf8b9f1f9603846ae804f019601a4005815102e629b43c187ed05724c3c13f8295053620140768fc71fb606dc0d98fd7275e3bbc7ab8fd101f64efa0a8c0551efe2e7c7e580e11aba013c21280cb00d2002c0a8881510262f7c15c827f052a0a6c40280ed1f8e3f6c0db81b31fae4ebc7778f57177a3f420a8c87d0b6e07920a5cfcb00e601d403b93f91eae3f1c22582ff11bd01166ae8e231f9201143f88d5d1f92388c0a58045884a1e1c022885c82973f246ae8425007a01547bf922524e2052c74b81511f9e340c70c83df0d8e23547ed4151867211641d18f3717220dac38385f71bde216436386348297040c16240e188ba116c7ed926d1fad015602a8d5c81b710943f9405583a204e409f8ddd1d2e3f5407a80551fae036c0938125186657b405e8f57143e52441da8fcd1fa20f6c2a484611fa5036e0e8813f1faa01547eb81391d2e37747e7846501b603840a58e6d0986137c7e692950072072c7e58f5700d606bc07a80cd009e0c440a8923d261e47347118259051e05dc99e4151867200e403581af019a013c7e482852a7a48a43f792251e6e0db41d083a30d3213cc27b8127133e0b1c17e844c8297072c05d84651fae06bc07a80cd009e044c0a581270a721c3c173414b82e63f2c7ab806b03a216dc2c481a1253e05447e440e183a21b5a06dc1d11866377206ac035009e01a43d7878904860aac03e4089884a4bac5364081823a25d2005cd5d00163f540548e19027a15c2005c00b015a02046aa8f7e8103074402acf7f14263572005c0e11fa602b46298fd7001616fc2dd8f7f1faa037c6ae8fc900aa3f3c93883df11aa0ed4963914880ab02a405580ad01c23f4c7eb85bf1efe303c7118d5d01be3f242dd8fd500aa3f440408419084a3f341a492710c460f948744081815202ac05680e11fa616fc7bf8c0f1c46037c7e48081008b096412e8fc71b460112040c0a9015602b40708fd30b7e3dfc6078e231aba00d402780df1f9216ec7ea845b1612030c42e8787244a49c4156814b0b322e441d28fcd0c52188c1f2866e80ab03847e985bf1efe037c7e480a9015602b46078e231aba116c584833d08420ac49fb87870f0648943f6947d0b260ffa005c0e11fa63f5c584800b1c4602247bf80df1aba3f2401a80551fa22c84155808080ab357406f8fc900aa03847e9845b1612030c06a8491102a492442e825904ba2b5a06ac0e11fa602b420c842510bd02266ae81d1147501567ed805513ed018e2a0878a80ab03843638fd280172d147e78fd701c23f4c06d8fc90112002c022c6c71fb5002e7e8833d01b23dfc06d8fc91aba01540708fd31fae2c24353800b008a3f32005c03908ae106c40b881500161fc45ef828106d6434490240459fa203647bf81af01b63f246ae80e11fa601147e3828101aa018a022c04501b609c43e4862324e5022606c8f7f035e036c7e4805501c23f4c22d8b09018602b404484910d8e10647ec8fdb0c7a3f1c7188b97244a1eda31ed2d9266a2bec31e8f26972f02b419c885fa7d23f323dbc0e11fa6036c7e486c71fb6357442f80d58c522212044c0d900aa03847e9845b0186205c409922501aa036c7e48d5d01c23f4c056828705023f6c7e38089082200bc19b94b910be18a43db408981b63f241408fc7050e3f6c0448da2968b2e5c4fbcfc901be27da06ac0d5168a37725cbc0e11fa61b1c7ed8fd90c7e22125a2cc331ead2c866ae8035009e3f2403480e11fa6116c58480c301561084040849104b2) (q (ReplayFast.packedGroup 6 0x2b0455986f31341144618c8575137a0e2c18c8511158215d42cb87030d161aac59591b48a230e2c18c85110b862e14361c9912af5170e1c5899f0aea44cc53d848f0a1e1b0c560438b933e0e2c2e189912431170e9e584218d5640a21c5c99f14220c8418c85110aea165c210848f0a1e1b0c62685c3108220cc95c8ac9123a40a4559838b146510862ba81d7084229fa4cfc99f063215d454589bd918e272a448c50f1121267e2ba899f14e2123c28786c3151d267e4cf8a8d13a226f44fb4a11932249924fbcc4b1505274618c85110aea2cbc0eb8420937b0c642ba8507137a272e42093ba937b207470d8d210d123b2a288c5750a21267ea1289919152211c9dd45998a1e1662166c5130599239692d8d1e91c31aac5bf48df8c8e2f0a354c6a9031a513246ac07300ea01c4a7a82b502f51df6386877c918f1bcc47248bb8b0a540cad048a18d562ed244ac699109a576a447c4b7233a32ba445c32d10fb2cc480647738e761dcc9a943738d164a1437c86ab22b649a4443949f029e317c142857b0ef60dcc365429585de0a5242fc7650a5e217a437c6e710bf2cc439a482b989614bc3b2858524b6044c2638b050d4a4afa405c80b0a5e2e6a141c283119d205e8f38b328b33123c38185970b3120566258ba48a9b15b425a859f240e41bc451884d10661534a7846a9837a1aa2402c73b1a4d1f562d487d48ffb032c88b476986961da23f9c58d2825109e2b684268fdf15ac5d847ed8c1254c23ecc57f17ed1ede2c3939a8253560c09446878dd64b1a325c73b2b7d109e34784268b5b012c5a944bfa8822d8222fc73305de16a4007437381ae116c47043378e1e0bbcafe432785de3324b0482c50607269c6a342e399be4842170c12f1e81096e3478686845f0c84181421b86e64a1a0dac231001506ae1bd84991a8214b42ab888f096e4ec48fa93b681cb343c16a94b481bf178c06e40db983604bc76983c91d8903567838d7f025e3a92067c059058a0bc4a20873d0cea19cc107820b28162744acc80590cea082c1099441058a0bc439e8673281643bc30c853b0c4618844e8820f058a1cf49138711274a2194011953302aa03fc1938cf90cc247cc7b795150b5e4b9c4c8405980b2033c0b18d19021e044ca20873d0586219410394fb1d7e12fc10d822f05c5033e02380db019e0b0c06a9405184a01745d194c71f1235cc0998efc81ab016497d80cf089a0b0c06d94410e7a2e4c33980d5005e309c93940d580b2033c22694410586036c88a9362819f096402c92fb0a82036ca2082f30586083c10386751b22406406780d5231209cc1258e4d006a037ca9d80311d36543c73680e51ee63c5c0d881570f5e1e2442e807d25ea1edc12d40df8cea016406d9441005a06aca93822924e5035616194410e7a0c3c18a80f7006208bc93940598586035402c80df03fa06ac10794c08357376c06d935681ab086c06d80d526b606aa06ac05901be07f402380db28821cf461386290e22464c174953b2062269c5a495730c02192c8c48b8f211640646c88e4d1e2e417c835927d1ee60a1c0678069067206c46b8405981be07f406d94410e7a0bcc0b981132b2206d410d805914ce065418882e3184e0b8479c8353187614ec83890671ee2392c80a8d8d1e26117c0d89111018a0352171d35b0ce609ae61d853b2105086e10d8ca31acd086e16f82e30b5906d60898ddb01b6459206fce29062a1c6453381130a762f4c23940dba8820adc96f879b01be0b14081804704ee09ac1078207061e0c5456986752a9203dc10d8e4d018600c483e8337036a1f645ac8173107e0e3c82f92f51c3a291406d8cb1159d1f6616280472882081c07b81632a4e547c2f78b8921163eec46341b5858a0c5407b8207008e5704a8f81b50e31037e15b944125be1e6c17887d90136083c33a80df061e0b541618d0e8fd7510439e945e8fb35524ace421b8f364b7c0718bad04364e323e1c79b294d1ede39e91210ece4304250911322990db65e1836c846f21bc3e18065046d1e366b9872f1afd1e2e177870f08fe468a383c32d1b051b8696f92608daf1ab49ea408981960222354c18d0d511b567dc8fb3077e355a361c6ab189918f6298903a8c6b0dec2c5852d0a62044c209920f03f20d049b585d91d264e3a30bd3a92a75166665b873f2c0915c639e8c7f004513de3318d3a89e71b2c7a8886f0daa3752251c49910a5119637384bb2bfd096e7b9825b1f39118605880b30d85115eae18d82889b00acac9422b8d56163c351822a884b19e426783408843144c2cb882a874b2d1c1c395052b0d0e8e2478afc860708fc181888a8193131c103908c818f031c0648f8e874348cc048926313790db610e800a80ab1d5c02a43558b3e2aba17ec68b05731a4c56042ab971618bca3b87fc853f3af4569429b9b2608c480d42958e1e083c54b8d4d053642e429b82950e6d0a6e107915f058a0a6c33383551cda079c9f6429b939648c214ac20d040e0b144d381091396571ca938b932b2212841a88a110a6e5752147d46b1b250a065e1800a84ff3e0c6a2426f97a6049407e84e6800739d400141e5a35a0bb20f1c20f056d06de9538f90836728ac6288ab2835f147c8dc41998c5217ba0cbc30d053d05de8aa84a082a310f42518585071d052e00d841081c30b1c02e4055a61e) (ReplayFast.packedGroup 6 0x33cc67b8ced08d63444252479d80de01a403693091c6633dc35d82311c4919de03780691c7a390467783bf261238fa218c58900d601a403684310342380467381e10d7601546ff82311c0510c629491a5166201ac03684311a6e3d72218c06b00de3db2217c529021246943b2806b00de22b4a40891121a610c4598842f0cee10ec7b646778b1201ac03481a11c1a38246738e030bc61ea46448840885f062c0c88c330cee10bc95785590f3919de03780691c3e33dc0998df8886352042c487770cee062c2f9843110091dde2c481950eed19de03580691c1e38246738e0307962102294c5890eca16a4299896d0932272c3ea934107d219dc294496d8eca14cc8c88589021e25c44b6818b0be617b440281c90ab247aa4b8ca21285d25b603580690342383c673867b026e37ca402c06f00d2396c70f813f19ed1e968f288048c9734f460e463580de01a40368c3d18b2317227fcb930cd91006012802d136e483a0eec1dd041e10046a38ac6880307741078abf250a22044269367158907760ee8ac705de45dc5ca870f17d257ca0eec9e103aa2b12078c4ff0d360964389840101e207749428881109a1e942c6860d02260a4c325920f16ea1854045835b119e18d4a2147a5a50a220442684ff01e21634200869b04b2183408982930c9656a20eec0f103ba13fa31ec1130c7a2c12078c6f901e24f144c4440181e210043d293ad131113fe078825912da0c5c4b8840114a213fcada49719306563c4be496d82c2128e34d926881e30c6c34d94d50aea4a14440884d014f4d9c55d401389461a64078801306365512009c4a313061a649af805d0ae6029ca6a95af1ade565437c92850e22004c72186db28962602078c4a300ba1c4c34c935f13a225b44b886f9250a15cc0538711249a2224ad788471c8610140788a010b89274634c857b29aa35b49428889108e4eecad944a393be1a7420c93890945272e24c8ae2935f1cf44d749bd81c61284351928a93733b7472249b585e2079c7ce805d25c106de19681b69353083c3364691a9b200c2069d4410d2200c2066c0cd01a635fa4d1c67107f512ae8f18ae5095522de038807500e61fec94788b6934353b4011499b8bee3dea4cacdb9041e4ef2022c1c30089244e6e08ff1046240da348c1fd25fa455a28cc51915dd172611680bf28fd16e6a288d230bd914a61ee956688670dbc016858f081610cc5ba451988f22eac333913a8a2b02ac96744ab9a6604fc776432b8a4e123c2e4429d864237120c1c6232345060607784092185013653d869312f2291c4d08a768093013428287131fc60a740c0804916be562410787a514021a449ca4049830614147f1832b0b0a0124ac4820f0416084c25584e518d224ac87744aba98235ba0c1c181009a060a195c181009a060c14e852b0a423f8c2c28181009201342829285110220cc195849f022612ac9c984e5282a2c1455784ad0292316c8808af08957239492d84aa8657562cabe944111761d8c263429da7fe060628c8aa880933f8c294850518f6060464b8b4b01ee0124917804d06e20e04018829d0656081c50a84a3aafa49a214ec505192e0d6c85a81810a0a2ce42958c970a420e0414e851916cd0a769428881109a325c63d8049245e0dc45a580f700620e041ad8207142a18520c0cfe30a0a14ac64f8520809b3f8c0c08505185e01320c0c1810a2a0a742b684a30a0a013428c8b1521b2233a0c0c181009a128c24f85298a56148628c8a748a2b128c2828181009a145424f958915f114562518505009a562414e856d18cd0a7614e86f90e2e220442693670a322d6a14ec4a3009a0a7428c8b5689473c942b68b010a2a06042b385050e262cd461d869f06fa4f2c2514515a7fe2ce2026c519009a14549ff804d0a0a14642908529136a26e42b682cb133514a6290857b0ade2c3c1658b568a43423c4d44515937615bc5ad404d8a0a1c4c29485b90a42325c02689130a2a2d9c4dd83870af62c52489ca7b132a0e1c56a404d8a0a1c4c29485b90a42325c1ad873f0df24a14440884d0c1e17d428c804c8b7314a428285b90df246dc1ad8c971ae916e62948d750a0a325cae9857b28060e1c57c45298a32141459f873b245e31ec25b8c97193e223c024835b06e20e04aeb80311b5e07fc37b9485009b1cfc02e91b72bb201345b441818a52060429485050e262bac0b08c9706b612dc63d922f0e76327c1b88381111e271caeb93891b5e1bdc8db452982c21414617921702c214a4282851916aa15b4af58b108303060462f86ab16e506062dc8180868b0d14af281d516e50d16378871b1102244c8f089a30636492c348834493474fd450349138d8a165c2ca80f113462d6a487c90f264635ea487c90f1225267e1779489001d264615889e28103523c0eb808090830ac44e942ab85220aaa3bac0f70316547a361c2c5232626da2e3c5311661170e3228d468a230ac4202427f84fe3b6a202cf9912c50e2e3798b2a85730c642cb82b90716144c93b438b83ae16dc1c582b908322fbc24581730eea31121c5c3190572106434a848b0a221abc35685b70e06165c2ba838b199a12841dc81d71892171c74f884108da11ac4198cbd198a4ae419e8405294514462cb870322c10e2e35591b507162fbc56f8cd287173374acf8ccc85731b0c288838b0572))) (q (q (ReplayFast.packedGroup 6 0x254449c88e911cd0336087810d21e20332087c381041e26fc9b7891f01b32d742d592e103ce531c15b8f8c819b0e046a089bf041e0b0c97081e7298e2b42063c6f5171901be6288859107a473c45393e280db03340638e2080d715d40e9859d0b8901a61ad88e480cf1a2c3fc40558e22468479c8030800f01bc03680071102473c06c4007a50a01bc03680070f9e206406c4007800e015445e831b00d201b434b82b104cd0156035806f021e219c41c80550aaa240202ac0551209001e00388ae80ab015448d88f1000e22bc2bd868f1242192c037806900da3174355863510ce242c40887650afa10a4215933112021204244892712221c0c2f485f910c1015649080070c9601bc03685810d4631fc485891b18ba2144453957b1201007e2968878800f248400380550046019c1778067003e01ac03780691c9204d47b6406780aa01ac45e88db1216234418b92370fc222ac9208900803f0154035801f0b22019c45e88db11a20c5c91b92ab2445019e0a5801f0cbe1c3c60e806700d601a48bb810905de381497291152311052e00f865f00d601b40a582ef1eb9052e46d806b00da0cb446883211ebd007e02a88bd11b6007c035806d062e0c1c3ef8851021f01bc03680d998ba246a00fc0d9003e4b7408788d1026b06448bb410fa5ba2344034806d05de38aa06cc0552865007e02a801f02f2015400f824f00d62c0c12a80bf005e08147db8915292203644858597120103667be8f590c5e3dda00fc01f00da01ac7b491c100aa324c15b8f610d8e3d6a00fc06b00da3d948e0801f19263d84035806d121616ec7b187291ecd007e02a847723823074035806d003e3d8448585bf1e9e03648e9843b0296025202ac1f500aa043c706806900de01b47198135034a393c8d68da6834b01bc087806900aa06941088e60834b0154034806f021e04d470681f503c207146fc81a51cba240427c8e55061601a4037806d013e38ca185c06900de18fc72f4211834a08420fac1e1026a015408781a500d201bc05f8e0d038a37e472e91bd1c9e07d423d838f1ca907d603780690615043e09a81e103ea02fc05e84770662043c1c841f5834a04d40f0805503ea470420a842f253a4b7c207442f80da01a48e081c51bea38e4891838f1251103e8d3802d01ee449c66a840e882b02ec8fd439180aa4704034806d17aa04d40f08391256a0cb494e870f08290e4602a81a5072107d609a81e121f207d4620810f821e069402a806b00d238442188e1283eb04d40f090ea835b3fd40d141a583c216aa09ac1e100aa069421781ad182604d20d6c06b00d201b405480bd02b638048c3919b062104d602a81e1034a10bc2c781ad00d601a403681351c0238448c381a30496477ca628e1317f207d419984318eb6381a0fad3810ffe44b209ac1a522aa0154034806d03ea0c3494e8e2b286e18c43968e151bea04d471b41f5a9da07d405580bf097d07d60af805503c206940d681f51f5657020fac06702be2e8439e842f0b1e4554034842d08d607d44de929d008e4b348968aed25ca4e04386871d0f4233fa217c1ad00ce01bc034806d24d638cc706824d0496056c0cb91f319b2393c730911d04210e46034806d1c7638e43ad8e2c86173984108c75b1cb906960d281e180aa160c0f0816303421ffc03381631c1a01ac03680691c0209341088d310b06463c0d04211872231b20f0c21100aa0c2c2c180670346383420581e08617019c39d8009286a53f4185855b08163afc390914329e50c2e03780691cc21aac48d42118422242a0f0c2c31d7d06960d2894b03c2167c4a0421180ce01ac03688f111b6306440787db04220c2c4684211a2ee042410840559216023c02a41e180d624dc4aa853512950696478806f00d230f431a880f1062251202ac8f10c6a246a003c7650b12001c02a8a610eca0154a7e85890df601a403681a523824dd4984892903c2156471c8c331bea0e3e27c890083c34dd498489290eca01a40369401276a48ac7178e350bd20eec29989271249069602a82732349043e87591e5234d0156037806900da1cf439d8c1d00aa2f543d28be080ab3074a0e873b0e7a023c9288055032e095c02f80bf04d9015660e89cf00de01b46038c7110ee4b6c63a40078eca01bc034806d000e307492a8bd518e2494489e92db255d001e003810f16620b12003c10f0b121d942d48533071e001ca16842f00aa226c0c685f280ab1624037806900da06940f08e3319ee486c02a8e2504623902217c5330eca52bc1a493130bd1001e2d4838f10562454299810f22ee46942c4806900da10bc0d180071b0210c42198e370d762bec9848e271cca18bc72b443380d210cc0988df68867131447c443180de01a472d81311bf110be299806b00da10c40c6842f1a6e39f47b1813d1a7110c6299858927e614cc8bb8c85002e049c29f442f80d601bc218438f8a6616a408791a50b121d94035806f115a12644e58fb129022444869838f085e063421d84319ef234fc09e8e84885f068c225952908661efa1c7c5ef00de01a421b84471cb239843638e40821f46943b2842f021e14cc4b68777139610dc0c58e0c821f10bc089810f234a1d94037806900da18941c78395086e111c4888e3321a62312217c529085e10c40c888ed0f3a0adc33b479d8f3a0194037806900da) (ReplayFast.packedGroup 6 0x172c3e29343254a1c6c440884d0c260d5455240cb8dda4eca030d06b1b220f148418de30589015e38882ef0f1644d423f91ed09a63eb4377403b80c2351c030866f07f6005c06582dd069a0b5402b800d0096468c05083930076012c33783fb056e296c3e48e430ed20c3c0e280ef088205ec024904681970b1402bc0610cde0034161906b1b220f1402b866a80c318743118061002e0fec9fd82dd04163cec057812480c30b140068623002e01848358d91078a015c8414061801a0bbcb048fbb1e6203d48bb405f869a54ec5e54025a5c210140789202802f005c177800d0586009437386e30e2239cc02f806101de14fc06e9121127655e2030c01705de003416180250e220b5c29e8e731a1e39cc06f85d3169e4d0c2f780da80bf017c01287110bdd017e1078625002e0bbc01287111ce61b8c161800d00c203bc02f8eb304421282030c01705de00943888e7305ae1b8c006853b09b614f465285cb02fd017e00680ef177212aa012c01705de0094739805f0c3a018402f820b01e653d400b802505de39cc0658625058600343758c651e7614ec61d80ff01de10f422081a3177231ba079c017004a0bbc739805f0196082c30e804b05da480498180b1017602fc8f4853b187616d481040cb84161874025837901960bb490080b1017e43bc4b040cb841653d4877806187f61bba02fc025002e0bbc4d1804b1ce6017c2098a5b0ed2411c15b804916d5017e4d191a3014200ee10381a52b450096025801705de009401d8e81171d00ee012801700960b0c177800d29a602840308259040e069402f92d708720d24a4c81012bea1064351842d0f7e14f40cb94e1044a00ec001854b0c76343a01dc6b72836091c35a87912582115423b80f31936032c01d41978d4606940cb81b1256e09f2030c04b05de085433a87ec80bf005c01280a100960b0c006820703521faca4c8f3b0f2a1d2c02f860505a6230c8d6876d26921984030819e83530694006889903520b4c0d8873d0dd22f3c33041b1863e0bbc535853d0d4656142a5914f01c906a61778a6b0a7a1a8c00694e100be089400195850ca2172c31d817f8ba24d0c5a780db8eb639c2050c04b004e39bc10a86a3147d009600b82c305de003430e820b0c46083ca2a865705a60094aa695832592017c1c69575124624ac46a40258c3a003431186570c3a00343119455044a005c177853b01de47f435f401788fe005c388935b05d2088ca7a81210142009436c81830c3a2fccb0495fa8143088c388847f024200940c1826a804b0e342004017801a0284174877105ca1c3c90d830f009639cc90081fb1f7602c405580bb017e00942098017005a5274ac88ba308e614f429d80570b0a173c0bf40a38092420a050c0a1014619ca050c0a101471c3caf940a18142016416240a1a35e00348d6876d004a2efc93940259f7611fc107855102a21d4c8358d91078a420c2f0853c802f1bfc252400d8142028c06d8017068e00340d48933009633e200bc347001a06a44998025002e52ac20493cf14d202fc056876d05da0ba4326956d05de552c1ca8c3b0a76083c20f90ba835324cc23f877305da1db40d440db814200341a389330362036c07e94ab0f521bbc3b6805e83631ba437680a1001a0d1c499835b073652ac20480db0eda1954300801701ea0b9c36c94992bea162c28281b10e36221c4008065079d06c61778db915864e4403288028147028401580a301b752ac05e8124814752ac006834712661db417682230765003639e83471266036c00680a304a24e7c22680ff02be1bbc30e9310801b0034a55847b068e283c1d9400d868e510439e8933019e45dc0ff800d11c5036e1a3830b068e510439e893301b60c3c18a81b1058a083c10382d51e7603fc0af95a3082e452468741b1868e0164a2082ef22ee083c75f89b728b1036e1a38933049a028c00b8347041e462409a86d90726162c36440a3a8821cf479d40a181b600bc016802906a2006c1a780a100be2e4c1da80bf045202f485094b706a61c3c05190c30a7614f42c2952a8147036c1a780a100be099c1a940a181b60d4400d802d0052028423f8353172652dc1338e1c81430d3c016802905ae0b541a9873d0d72230c05191ad0eda0c0419781b10586028435b8061025a1d6206dc30b060e0bbc1c780cf01b653d41c7954908f60cc418382d305de24cc1d9853b0a7a4f44507953b2bd10e3e06d876d075d0cc619880bd075d0cc61838a692186036c17783af017e033c198431b8b1217a206dc9330f520ebc1d9805f017a036c21a86470c724c7a06dc3af017a1ea402f830705de24cc29d853d01b63d1c5e995e881b70c1c177853b075e02cc3d4805f07664f3c534893305da191c32a822309aa06943ab80d501b6370c3638dd083530e6c53787ab28361eec30282d5065e1ae40d48301036244fc05041a98e7a49445e781a901410c1e5348306861702b41d743078766387423f8933229218e4323937f297e2f9c9ad42678e1e190c3394255a3fe2f8a127c09b061d08463b2852f10de32ca102c5950b3e290a0fac1d7155907864d0924283a70ac44ed41a5841a43ba0bcc78d1af5053695d8410829735a46da862f1ba104d613987c8821f150495280cd029a0c642b78ac315563a0c41882d0819b083c4df80cd245e5104a8288cb116a)) (q (ReplayFast.packedGroup 6 0x34026874d0e9e453c3948a3f164619bc31d91e900aa394c90e85ab15c219fc574404d80a211fc10382c50e1e00ec03080af017602a405e92010c761bbc0d2895f2206013413d922d134d0136006805108fe018405782c5008e081c01d80bb240218ec53a870f23d24b7c1078a7b0de6497c3a9819b0099018638792d525360ba2028c2b7001a014453d803b058e018417982c5008e1f2410a841303de002c33788410c523ff452e82890f7248ec611824926ce213443688a080c30034420805100f21c3c6b9806105d60a8c209919f008e3a22030c051001a483c03c91ad08fe1db4030870f05be072c5d3800b18820a9c7fe81f10142338c80d82c720224bbc1558f3b0672403a050c66f007501e6028870f047a0b9a030c02700af005410a40518076198c322404b821257fa01dc00d07f600ec389806100a2012c10782c514f60164349935f21325354477897914fa15e43618a7280a300ec0068051041e29ec349805680a30b0c030803b07f6003415b88411afe035475280b1027a0b5416c8f8f207e3f7c0f385dd0ba6014482187530d121d6c9ea406180760034030884122b629fa030c03b001a1be4477820f14f61a4c9af910b237629f42fa835b0e2254dc4728a750a4229dc53989c50aa629c201dc03b00c2003454040618e1e0bbc39b960922ba14da01dc061001a00ec4cb4061801a05cc540803b85de582401d40579dc629fa025c2b71082406201dc00d05de079c6788f9c801b00ec161800c802f1c44a2a95690cad003602b8061009600ec1778017001a036c03c85cb11ee2994109820b2816180405087530bca216c07e81250a7602bcaa540a18b0a14ea03cc0db00760bbc00b800d01ca19d400680170096036c07287510e9a1a2401d82ef00ae01e4282806111ee1fb42f185eb126a028436a8bff08e2037ca2a86bf0dda17d405582a70542558c2528551061e1edc0658d6f221226b492540e58c021884a2a88f710ae037e11291f281b700ec02b806100960bbc00b800d0a76161427484b90976037c33880db11ee081c106948b0b96451c052855081bf084c1059115228e19cc05295051d51036e06f80570a0a00ec177804b01b61c6c440884d002e14ec48f8585001a19c447b8e870b9e431468781c5033e32ec0ba896b130a2fb44c340df80ae00ec177804b002e14ec2c284e9097612e403c800d2882133488a831f0ce23a1c07240db802e012c02b803b05de14ec2c2800d01b619cc15b94c71d0e032c7c740db841e522c33884610cf901e637380788197531c058cea5027235fa050c6570dda01e6ab1853a80af00ec00b82ef009601e402b8da905864d9461d405780760b0c00b800d067e00ec17786750076032c03c8017001a0cfc2d7806100960bbc31080a122420f140588056819701e400b800d067e16bc030804b00760bbc33a82c30c420b2c8908c3b00ae36a4058c1391d8501e600b800d067e16bc030804b00760bbc03c82c326ca19d4310912118761fa2050c33f0b5e19d43e1820f0c42448405094c70a561fa2050cbfd1aed01e601d82c3077a005c006833f0b5e0184025803b05de01e42c38675019e19cc10782130416188430c8acb0e224484a2d91e918de07149fd819f034d01e601d8017001a0cfc2d7806100960bbc03c8589178e19d406786732942083c109820b0c421864388940b282a44848f490fd234d01e601d8017001a0cfc2d7806105de19d433994a10c42186438888971e8e31ba030c017001a1e3c3c28061077a1e4a030c74b0dd600ec17780170a760b0c274404b80760bbc29e803b05de012c5758792809700ec1778017001a012c2d7833f090201840f38aeb00ae4b8433a820f23021012030c04b002e003401d85af05de128419f86750c42088202bc017001a2b32025c03b05de14f201dc017001a235c6be803b01be3e4a01dc2c5008e005c0068d7d11ae11fc01d895d0886012c02b8cbb022614da02bc47f002e003446b8d7d058a00ec4ae8057008e110c025820f011e14540304057808e110c250804b8bc2172c53090248077012c02b8017001a235c23f8d7d058a012c2e585eb15fe00ec03c81d10b12068403985cf0212044c0238949186614ec3879609066e351ca038259040e334402a82a5252e0a1c23480651b0a34946018d8880970b1401d8113002e003429b8d7c8077012c00b800d11ae00ec030820f17b6144457f406180760b1400b800d1afa235c23f927d175a2bfc6bc85110cde39ec36189a68077015c0068017058a00ec387960910be0c0a02bc47f002e003446b8d7d0b96188493e404b802e00346be88d708fe02ac05f804b0a2a172c2a884a5002e00346be88d70bc211fc565958d199200ea025c0bf0156005c00688d7095202fc0558017001a35f446b847f0b9615442528017001a35f446b85e108fe22b419b803b8cea49f200bc017001a00ec388804b00ae0b64311930c80af1804388847f28160b141a6820f09b23bd48e38623288253d415a88b6809700ec006805700960bbc33a404b80961c4423f834d030618dc20092ef014200c202bc03b00ae003438880171d020d3403082d928aa196c2f880cb01de11c48f981510162550c8d140cb8076003400b80570e223a041a6806105b251542fa86ed06b61414065804b234602843d8839301f65614351853d0ba2) (ReplayFast.packedGroup 6 0x5fca5d888a833f0124010419b807619ca0cbc00d00b905fe006805d150105ee355817590c622949a88bc882a70d8c28d8c8081ab3a740978e6b01a90546769811f85c2370a080c56f0ff103fe1a68f2e81f70dec22540f58fba310a077c6c523c1035e3349488819f02bc54f9285110221349b38a9c817302bc028ca9f250a221c028820f1532215454e40af80a202bc54d80cf017216a414a40b9801a033a050c72b0e5a3722028c05113ae02bc54d80cf056e0ac4177800d0cce4062028c0b91532275c34b80af019e0b1c47a8a9f250a2204443887f109a4a343bd8827001a0ac41dc8bb526ba1b4437c86b10d5e442c11982390db617ec2fe80d100720aac10f87b923ee2a4c05080510b4a047c28140b981722a7c06780af00762a6a05cc0af1536275c0678663056e0ac449640af8d5a03bc54c820f015e18a44eb8a9d2b7a473c4368bb4815f035c8f788a5114e213c3bd8a9d0d163fa40778a99015e2a7c38086290bfe17bc6f48633017208c41cd848101ea29cc1e083431ce21cbc6e540f58cd2374206bca9d01ea0a1406b40f58d163fa206bc0cf058e0bcc18f8a9d0d1617fc187823b0d062144453906f03760c940a991cf10da23d4365804d81ae116c02640afa50a221c3bd80af176a275a057c0af01df107418f80df153e1754067870f042e0bbc17340df8d264d7a067c0cf14e603cc54d80df153e03ec54c85f701de1d9407a86ad12862a0c2c38e8b1166275a07ec595240d03ee0798a9b0d5a083c4eb80cf14e6289c1588bb5043a08da07ac0f31536289c14e8a4a81bf1c4c06f40f381be03cc077ca97153a289c38280cf14e603bc1d140f38eca03cc54c8a9d144e1c140678a730bf21aac4a18a830b0e03d46a589d681eb1a4c3518e8b23720f4a079c0cf14e603b454b848f144e1c1454e8afd01df165c54940ed8eca03965988b40819f03b40728a9f019e2a4c0778765152e289c90c88a5114e213c3bd80f315364f2c541869509161b3c107865c81df039454f80cf0cd2289c549870b11f603b407785a90a66522454d86e51b8a517418f91b915061a5407a88a70eba16442cf8a950afa346499b85e9268e080c24095af09e503d641e80f398a22a72077c0ed01ca2a7c0678a93144e058454b85972432229c454877b108e03bc282894d0b8a2a0c0eb877912fa4f2452540ef8cd21cc4372945d22fd03b63558a9c81cb033c0728a9b0d5a519c10789d681cb033c10780cf0cca1c4c15b865d05e24062067c0cf01bf017454f40cf819e2a6c2d48a970cce289c54985970ef2047452594051bb63d24aee83ad08fa196a06dd0ad0b7a3ea2067ca990d26289c6e291b900de2a72057c20f153102962ff868080771804388803b001a51e49e5800328c61d24a73820b15ea5534a059599117d00ee01d86010e221c4c006820f0416084c3328003058614e41d38ed711aa335c760803127f6186a01dc03b063e1804388800d0cca000c16993db0cb100ee006866507f6083c06d800d00060b0c33293cb0426082c30087110076033c8f480a5015e3d1c2ef40cf8e2624f493480cf1add036e00693cb13e500eea05800d00060b0c9e582130416180438885892a8e2f1c07f8c33222a47a42f385d906a200ea067d3a52a69032e0ea89a481631a7ca234007800e0dca055c00701d9028e00385a68143001c3b54079800e1e62030c0070485017e00392c480a3001c914404d800e49fa008c007002100ee112866527ba215a001c6650076000c02684710c02005a026c665007641ac3f6800307de01441f5403b8cca000c32983ad24e60a5c35f4003807619949e586010e22196442b8a0f044a4c2400183db07aa44d4a4b956f299e1aec94789571431000e332907d0c0219649e59309009a0f5c001404d8cca41d49e58601292e189c82f86bb0e9a106c4ab8b41165d000e30086650cb2326489a83f129ba000c1c280fd23421e5a01dc03b009a180433287ed28aa41ac112804921064f74028c6651b220f84312907d00a241d423b8caa80a311641dc862929460cf43fb8bdf24920e043328c990c021c44a058051070a179c03885411c9a0ffc9fb807b0ff9014664c80fd23423c5c0978eb0809b199401d86a70c02194c005804921060f5c3138d910d121c6c443877b04621b3201dc6010cca4f2c1dc860d0e22422c32c8857075a0eac01d8d9120fa1174024908307ae525c82f86bb082200e44ab951320e900ee1ed80a2801b00ec02682ef048a01440068a7500c21bf402682ef007619cc3888675056e21044f490010c021a9c109820b00be19841978ce319f245243b68d2e80c3003402682ef1501014602682ef019e00ea026c04d008e0b12026c03b009a0144339405f842e2a04420823280a31c44028847f001a00ec0fd88ef0c761bbc87791e9009a00341628103150229dc6ba8d0714e50146162804d007657b4339404d8e1e0b14a918051040e00341078a7b058a1c3c01d82a508fe0134a208c2700be18ec37781a500c21dfc5ca83271946469413983150eea37ac78686ab26f22b72030c70f00c21cd4028804d2882081c23f803b184e18ec37781a50a6d0186028804d2882081c23f870f0076309c31d86ef034a0034162804723d20a94107914f0e5216ac570921d21121aac574404d80a211fc01d82a5040e0b14023820f0e1e))))) (q (q (q (ReplayFast.packedGroup 6 0x35e07980df18962a8405780d7155a27f43558ab281af03cc06f8c4b015e2a84334800f0b121d9406b85330e1e28ac2dc850d028704747a240df81e6050c2d4853315621d94557919101be28aa0a1caa1155a165c2d58aaf01e6050c1778d470cce421a0a1c5130b2e003c0798a2b023a1de4527873d280a3d0c78a85310e5a1c9c05790d3150e54441b28f2c82831c343b2845e81db16a407640f5822614c43f984bb170503ce079820f155e2ad49428881109a4d9c55940f3956a074c8ad8ab2803f57e400f4089811209a2067c2a9063e12042c88b24813b1224072401186c60392007c0110406003c4c080f50cce16a40fa81e7056e074c7c7401d85de457c17781c50a625632008c01d0d4628fc101800f01ea16a400e80110a62329ca868763013a07d44c0409d819e080c07a832d001e16a400885ab03ce199c00e8ca70cf214c47e18fc11dda3ea42778b6e8023027410180f5001e16a4067801d083209640ba898102c21a4c079890300222ab207ac0cf013a28ac55880df8d260a741148a4e819f080c0aa8d47040645dc081809d001e05d42d481c50a0a14c454a81610d2603d204ec155155d00760aa8aaf0406055400e8d47003a05d44e082d1101a06cc558401d8406003c2d4899d150e003c10186f302ea1a643fc886d0b522ab4a858ab280231bcc3a287b50ede207c3eb87a303ae147c0ac8105030e4f4c63e87cb028e0504369818903720d9c1ae86df096621743c387832412004404e92e90432055c19082ce801f037c55a8155155e003c00680e500ca26040678a2b06c6148c0828c7d104a1e9c0a1811d1541003e00780e5056e074c10f8144801f00740aa83fb001e079ca26877f0eca161429782411ea5003e0068233046e06a43b2800f01ca498489a9301030108de2e38401024d08ce9f685c7095500764838155003a1d243a6866f16621c347d68735058a1354377401d801a081c119953b003a08dc26e8dd6846f003410382332a76007416182370e9e1c745914237801a1d4c33c858503ce11ca119c1550466083410390ef2236079c11b84e509ce1d2c162872512ed08de00685c71eea00b4093933e8467083410390ef046629ac2e382c484670034a9d950d003a1ca4ac2421f801a003a0aac20f02a9080e06f8ab482ab037c0ba8155040628344e180cd056226cc5a186f524422b1c9e587d3163d080e0aa81750cd2312c10193cb2b2e4f840b085ab043e1bd459e8cda843f087c553922113fd087e3fc88a3043e2dc4abd8b76843f2c649108a0684070554625817513e626040579539154105560aa89c102aa0adc072817503a6276c4f98981150e01ec5eb4155856e037c1018873156a074c0aa4203856e039406f817513b62ad40e9869702aa02bc37a9221190e2ac424780ed1559055607282cb00ca1e3206fc0df02ea05549f0926882ab055406f821f0466065c9e582028467055406f8917135a06ac0cb421f82aa037c02e800d042e03c40d5887282ab27040aa817524d1055606f81750e7e1be47fb869713d9037e06f86930465037e119815501be2ac20aac17524d208cc9428881109a05549b389a482ab01740ba92690ace087c439800d09321a8c57b87110a5a22ecaa1919d06f6088c37581550c5908ce1078aae843f083c55781750d264e5c9344217abca30d44b381ab8356264a101d3e104060ac40ea86d716ed05d610b8aaf043e05d455a421fa50a087c37c9519156505d64c08233042e05d4177800d064e199c0f381f51f3905d610b8aaf043e28ac55987050d5605d4424936684672ac410f82170e822abc11482ef0e1e151a114ca2b00de2aca10fca4f0632260210bc20f0a15080e50581f7141107fe33695248027004cad641f9819a00320f7c22b1409071687f800c83630f1c072412b811e1a8c24c812b080e302c3b6879b164906962c186a3011e102c1b7845082b3041473f410f82b2262c0878abd05722aaa087c15913160bcc296810f111e2ad20acc2f31246044c0ac852d098e264c582415995561c0c089858d12462af42cb81b1152215cc0e282070fe606940ac851326d64fbc6048149156a16ac60a88c902664c9a0e2cabd03622a442b981130b1a033456182f32936279431e920f1336569ca968ac683632af455581130b1a033456186f305e63e5c20181f9293627942828ab50d36201a0bfc0e5001a0194953870681cb07144bc800d03de05fc3b280e5036211fc3a9858529fe29d45118a73200a29da0e2c00d03de03940bf91a5038a52ecadc41c58b1207120f7c00d14f207bc53d8a230e0a29d42cb8ca914fd07be53c81ff12f207bc52382b914e907be0bf81ef01ca2364331870d1bb64a820ffca230e0a07fca5d832d0406083c53d8b7914fd080e0bf8841056e21f20ffc17f03de1c340728ddb03fe29ec46c8663254107fe53f802329f608ac0ff41ef83de29f20ffca7f14ee40e453c41f18e7a469401141ef8c5205fc0068a23043a2cc414041c58e7a31fa0d8cb3102fd06a65988738834f51041628fad19a2011c09a930a81cb29fc0d387510e9a1d24344817f0d5606a453d933110823fa453e874d01c906a652f86ab034e0034344817f066a288c4e9870500de1a8c0ba8a7d14e22124386950b198629e442f89c4834f069c3508a7b001a52ec53f8e951445069e15b8841001a) (q (ReplayFast.packedGroup 6 0x940468aa300b60394244836109f62a9c386885f017234a42bb883a80b700943b286f30b5214cc553919111661ab402d8a2913b2305c05c884f01ea21a44bf408d891615cc01e8aa50d261bcc3f1877b28222aa201ecaa9004a00f4625881501ca2cc4006897f00ca02c4542869f011902c607284890af62ebc959403d804a2aa4355868b11fa02e437a803d150a15dc4fa88510ef602c45538663041e05043f29429154502c603388a30d561a2c2318a3925463b348f7906f05160fd4460848d0376028a01ec02515521aac34f803d041e276415b87e503e229340588aa70bb62ed2058d3cb0cc62cc480c408d945200941c388d9011900960128aaa811707bc554402581160092046c36d154d022e02e820f13b200ec4388aa680e326fc0cb403d95521aac10780b90dea2cfc4bf8a3713b1009655292851102213400ed3671551006e00e8531194e006c33382c32269006e00d801d189644cc2988ca7022600f47d8837b257a12e42128071004a1c6408a813480e3003c0388595065a079c045929316de075c2898fbe8117079c7d18fa70902480c07e8b1a80e30cb40f395170c0d00f600e8ca7022614c4899858b0b560ff43b284992841007600d805d00e200f400e407180e21d34351855680e3162c1bd945b0a5a0dd401e801b0c5606aa036c3a907d500f600d903a803b00742d5801b16ba0bc497081e71f35009608a858b28b654ec3b183a0803b00f400e93cb06f6327c296801b00da022c038805d05e200940db408b8036017400e93cb007a01b49c387c9193e14b400d82f1004a079c56994c71f1101b601e8c9f0a5a006c2c586a300d901c6aef87d880db0174178876725c2079c95f81b6807b0dec51e40299e3e3e9c0998d9c803b007464f83e70052102c1bd891f245e19b408691148053162c674866c803b327c296837b123e006c08989b480370dec20c801b0936126401482b700e2007439d922f193e247c25b913307b60f9c0898115021a07345c981e727620094a6990470bde3ee4710806d1f1e3ecc7768fc5007a2dec3f2828708ce03c47aa401d811601c4014801d003612642d5808b03ce003c03880290902009406c86f1250a023444088891f36211c8f880ef1a9e35b43498100811b022c00d849903ce01c4014849306f6162c1618cbb09d613a428283db07ce1bb406f8017208d01c61bd858b2a0a438c038408b937e00a400d849906f6162c089915d09d21d9c90786eb22aa2e642228b7480e34f2c00d837b0b1604a41f3846509c500a600d849906f6239410780290083083c29881c51a8d00a60f387672b0a1d64901916927fe4b8200dc01b0d460dec2c5802910a605541f58531135100a600d86a3111a02342c5837b28b618b4014948b0082454c1f44041821a13545c982c308fd00a600d86a30b160deca2d873b123e12dc97886168037006c1bd8145226612dc48f922f0e764e1c08982c3021a07345c980292ab219b41f593ed229a0eda014c3772229006e00d858b005202c46748a63015a010c4df80908053006c0ac8041028a0dec2c5802900ee454c53183eb07d202f43ab866d01e61c443ff8505142a01c400c811500864e146848da5298e2dec3f2959901e21bf46b78217243d01c690784130f2a514a014c01b00820dec2c5844901f61d243a6802900e21bb438881450b16022c49a8019044602440ab80a928c9055e376871106f6162ca2981570805022e1bd88cf0116104ca29407186f601c430b834080530dec2c580fb003605640a2866d07e20fac1db80ad017a03cc01484d503d6343a014c1750681006e8ca801b23ea0dd42828159028a0dec2c595590586044c0fc85ab22620d140799324803712e400d802d005205641bd858b111a02c4225874922a613fc1f54159989614c41bd83f10cce351a020c37b0b16010495e85310e1e1bac60884490e9a1df42f7404182b201041bd858b030e2234058844b0e9219b423b8f3914c5061e2f8817582264ec20acc14506f6162c0ac4041828a0dec2c5804102b313a437386eb182203ec98285f1008651940f592f3012101061bd83f107d613548a9825f01f647e403880410c9e2e4c2f741578082024489880f303c905561bd858b07b62c2a0a2c49f035503ce5e98125097613a206fc713123e15142d58025068a3f0a06bc581001d02be9c28a5a81431c3c399400f801e2ac40578aad01ae0514072400f81ae03940578aad0a4e03cc0aa800f09ee2fcc03280a0801f02bc007815501e6035c40a8536815f03cc0aa80df01ae03940ab80af09122a1c0ac8ab10cc6205a0acc00f02aa03cc06b80e502ae02bc2448a870eca4f2452780df14562a8408e870b0a5e1f74282839d0a0220bc4548a5682af003c0aa80f30eca035c07281590b1217a42c8815709122a1c9e48a4f09ee2ac406f829d1455056624080af02b22ac40798765001e162406f8a2b01ae039455094b70b723ba2057c0d701ca03cc0aa81591562037c51587090eca003c282852f154202bc3ee811d073a1404414882d103a20048cb83d1150e0014456415981e603b40aa415781e605540768ab101be28ac3848afd1565055655780d7001e05549d180df14562a8408e80d701ca03cc00780651662524c692415581ae0394079800f166220fc0329359015d051e46b80e4828b166455040df801a) (ReplayFast.packedGroup 6 0x4f9c15685250aee0acc22d832329d2017c05182f517be348435e8c5c809b251c942888300261bc4007804d1ac21dbc94280cf00d23fac05782f70d66022a067c013156d01360078197128e0964942887f21ea221c3bd8883002605cc3788589019e0bcc67a87f3160e1dbc560890d063a4f9c8ad94110b420ab402640cf801e065c0098155160e251c942888100261bc40578ac1151602e435582f8815f004c52940699106004c1fb8c4716260fe45b3405b995a50448ad80cf27cd015e389801b03360e92009d2851102213403493671106016c05784b7001e12ec25c805700261bc410680d32aae3be2034c057250a016c0098881109a1a640348614815f017402b869900b618343899285110221340cb828d0c22331c30a85f506b6350407380f10e2202ba078c1e7163619b47ce40e780b6015c34c9285110221340cb828d0c2a0d6c6a081e70c2217ec2fe85f5198e0ee443f882721ea0b1c1619391123e139caa8874b001e1414377871105b62c6c55387c11f0a4f5c15584fc815f11fc3774057a50a2204426805726ce2a3a02dc0570c1a251c9428881109a02e43088c6300ae17e4547405780ba015c0cb801b0e261834009805b250a220442693670d4602bc24c92f1001e05144c440af802601749428881109a065c00d805726ce1c4c306805b02c204ac057405b86de00b400d86a30b1e023c74681a5226e016c16182210e7a2dd202dc47f1e7207fa02bd3ff00ae065c00d8013250a21fc87a871300b6081c073812b01e2003c0a289b10ad60fdc4dd41458df23f9c54e412b832e006c00987130ece45e40078abb18aa02e2078c58106fe00c49568c61265d039e3898013250a22040cb805700b6006caab80af0e7e262470d8a9c815f2204aab88c680b7163c0478ebf041a016c044812b286a51a2044c20719ea00c202dc6a31a360834047858f040e0b0c905819d274e4b4494e4057a50a22044269367123900762ae800e80331f140074013803a03c400c9285110e1dec44087d1109a02bc0b980130e26065c1dc801b1e524d7407885b70d360ac419a81452301006600e80f10b6e006200ec01d0b6e065c009860d142a015c02d9268803b065c1dc8013117227749428019110e21fc20c877b21ea007404482b302a63bac07385a30922204c15680ab029d054e35589908113456c4f14057802603c44ee928513aa51cc440401980ae054c00c9285110e1dec44087d1109a015c0b98013032e0ee405c889513aa0ac419a85250d5e4d740449180803300640cb8155a4b604520a9c60d1429015e02b80af8026065c057801b0a5a054c648928511022134378861506b6325c080c101001d054e3788013250a220c440884d015e065c00d8963192225ec0a9935c815f4a14440884d015e4d9c4c440afa50a220400c80b90af202bc96189cc815f004c251405781e2277200cc60d0026006450a926880330064011816102aa4a14440884d26ce271a00cc19f003202bc02b41558036065a057c4b70b0a017439e860d015e1c449428881109a065c0ee95e31a81015e00c860d00ae07f4aae415386b60d84a3080e500433084007401980324a1401080b90af225a437e951912e5008600994ea803302e4009869b250a220470d92850df254644c4401380264a14440884d26ce56c2009c013250a220442693672b55004e00987131e520082009c7430e8218340cb801b02a603c49428881109a20cc009883f02260a4c2c6828327224dac721848509a6003c00c920f042a551cad39571008605240ad87ff24b2153ca048d0b0b2a27ba00cc01900565054011816e82a71be40cb87410c1a14b402b81530e2e325c440835b1d45015e0cb852d00ae22ea0a9c7410c1a006438b8881109a0a0c3e4955d1add0516357808882531a64aed41158a5a03ba086c35f01c903f6163836d158d03ee00d8059801a01648d54093801a024a07ac105251214349a740f3805652c2077c113170651bc58240df8292076a020c0410019036626c8e9a81630b143ba9448811b16bc1f480e481172aa40588aa5003a02340458a850bf21aac4a180e500de2a8c2458c2a80df256c3a08025064e16a4037408d81622a94046808b150a00740128aa90bf21aac4a180e501ea02e41b28a4905925394475848b001e212c11d8aa321ea31dc2d48a4d154e0bd477b406f954e01bc51440b1841e0236045801d0e8200944ec95b3062e2934554802303e21f9435286ab1fd203b4553408b803a00940458aa50d3e02344ec95b3062e163c2b88a4c811b022c1078aa4811700740458a4d12b60c5c4ec822b1551022e00e808b140a56ca045c01d01161cf4012877f154602342d5911f224a2a9c0f3948f1f363f0c3338b30811b1cf4012877f15461a8c55488550f662084422858112fe1d0ca47832b01ca006c05c81050a3e50ec2659199090212b42c88c8f030a157a02dc01b02c1007602d8a85007a2a94012808d003a3ec42d48591224a2a9a00ec05b150a023400d803d154a1a4c37981610ede212400e408d807a2a9402d8a850d2603940468aa3091e02c405c816102a502c65518025166203942c5852700ca36446c6872908fe362c8958be50fca35ca046c025166203945528765011a202c05c408d8d26130c1b1852310764dc459f800f21a645e452689d904c62aa202dc03d154a))) (q (ReplayFast.packedGroup 6 0x14d402e425f8ad216540a4950700d203ec9418e8284bb1fcc00640d782c606ec0ec40c18e7a1d9c89580d700ba0304128c20f02b1037e07b94ac81831aac9b390d1109608ec03880df06290226a20873d0d46163c0479151041a50fc10380892b8203fc1288493093612fc12e80c121da0a6494e425d82b638a48cd918684a300343b3871f0e42049c06e84728493023c2c786a319ea0834103803129f20162122c14903b101ae03581970129090e2138875036509066e68dbd1a8508f67de8fb90412355a00ec1b9003908e601d81b909c908de104907c846b070c67d423387720daa114c3b906d103961dd80e484330f040724217877e0392104c3c301c9080e1e280e483ff0f2407241f987960392032c06501c907de1de80e483eb0f3407241ef8a2e03920f5c39d01c9079628780e483bb150426041db8a8209b2007c55f001d07662b0800e83ab158c00741d38aca003a0aec15d001d0736206800e82cf059c007416382c6003a0e4c4bd001d06ee2c1800e837315fc00741b78afa003a0d9c68b282106ae081861a834f18040d341a987b62db20a6c46b0299069629688ba81b30d2c06c40cd989603320cfc68b07a506762b4917c83370d5c793419787f2167c1714189801a032a0aacce1242903eeabd805c80a3062407d8051003600340aa40fb81f601420c4c0610af60132028c04d0af201420c3d0a909e23c820c2c36101c906060c080e482ff356c6ac825d19d505d624380e482df2244072416999ca003a0aac2f102a903f6067941e8003000407e415980022b0a0abc00103f10556000817e821f000408740cd800203320a9c0011329053e0008ac6828b0004823412b80024c52080c001267503c6000918c81cf0004a4d40e180025062069c001298d033e0008b868197000495340b580024b4a057c0011b71028e0008922812b000459d409180022d92041c00114b101c60008abc80d70004586406980022c5a030c0011521017e0008b2680bb0004564405b800228d202bc00113c90136000898a8093000450293c91585010e18691da807f437c007403b896e003a01bc73d0ddd004e15889e0800f0bc480640018026001c00086890d3e00dc934816100e24e2a01bc00700021a7c1079285110e1dec009803b00460c14ad8950b2b7500060008007006e159c10789f324d2001c01d8071000e004c01b820f250a2224423803b0046160c18295bb0a3a53bc007403b80ba001c107803a806f159c1078197250a220437893cb0b1e580cae587f88003001c1078197250a220438980130de2000401b801b02c21d9c95f8d6f009100de0008007041e004c389876713e61d4c95f873b1ade26749344001802600dc003820f00461c4c00080ad235a1d9c98b8d0c8003004c01b800700e2083c56d8213012a004c0b0802302e64a1444088330e261bc43b382b713e64c5c3a987f9001e0cbc041803f0d6a0c14ada90b30002091a01bc00700e2065c0098713008608841fd803707ce1e4a021d2851102083c01186f100e205848e7819727960df4a8a83f300860126b0187f880871d04ad892a314a9004e00386f90092015c02e8013008627cc026924d007700ecae5404d819630d2021c013001e015c00382b700921a7c2c3819727960df43e6849919d2006c021936901220fcc05480ad009a298c2cf802d22ce1f940928d088027015c024800700b6065c332820b00be572cb01801280b7015c0248007032e3d2c02e86f90076565c02d89f32b96493202fc52d2121016e4b288f328cd015e107800680274a1444080b91c36004a024c007041e001c024805d007630fa024c049000e27cc02b805d13221b5c01d8a1680af001c0fb805d00762782024c19702e6001c1078049001e015c8e593cb06fa12641f99153009a167c1f485050fca2a9c59b88711405015e02b805c809b4a14440883318be1fbc809404980ba065c24c800706fa4f2c8e5949107d6001c0cb91cb00ee102c9e58619000e445439d804905864fec60480128093001c8e38013931207dc4c3400780260134003805b032e018402f8007009a006caac8069009202d2034c013003627c44cc926880930124003805f009a483c034859128f607249888e43270e1bdc3e48715061e21fc18f878080d3001c026805f0036556490789f10092018400986f100ba4a14440888300d2390c9c38c310f92104c20880bd02d20c3c3ab82d70ede344c296938880d31bc40804061800e0134009957c80bf001c02680132afa2854024924b0026017c2bc89fb03aa2d3202fc01300b727240ea896e800f01349428881000e016c00989c9169a2074009933280b7001c026805b032e161400989590a5a4e4c103900a80b7004c4e493b916fa0174942887f21ea1be42cd8889108e004c163804916ce01ac9e3924718d6320c35881d900bd001e00382f3250a21fc87a88870ef61be49f3915b0d16504465682b3055a116c0dd805b01c20c9202dd285110e4a3402d4007809a065c1dc80132b16004c4c2890d000d017e9428887251a220437882fb064a016e971806100a6013c11a404d802601345bd801322b62b02026c04d0df24a1443f90f5110e1dec00982fd00b62b02026c947250a21fc87a88870ef622048e7881d0026065c026854121f61fcc37c8209015e2b044868a8b0172456ca859411195a) (q (ReplayFast.packedGroup 6 0x139a012d0cb21b6080c6e0401d80021cc43868180800300741078001003a03340ab80d3056e016417881891bb1007e0398076803b007c0128159003e018434c800101161bcc00e805f0106039c01780710ae6043c024402f803a017c00f80a300020454017401d80ae056400e801f809a014400f804f0002006c0c482470cea024c82a404d80a2007c000801b00990146000801b043e034c33a9328809f000400d802e809b0034196404982ea05ba017c21f107d009600f815900020184041810f030a027415d805c803b01344f5806080133abc5e99324800f00ec00e400180ba1aac000804d01721bd40288153000e007c51b8056800f1aac028812b00ce1f8c43686cd01a621541284001800e015c00080610172022c794805d095e2b641284007800e01a405c800100c215dc37a802f02a6038404180c713ea1fe43f0885111460174355823f221a30dc342893f0dba0fcc2c8824506110006000800702a6003402e8025029e033c2f7804901a60adc0a28c8b00120fcc5fd4049841e08ac0ac402580ba00349e581590456017413180568003000404140098d3e472c110400180920002003c0070172020c00f8865004a058a003c2f301960cb405c805b0dea00240368061009e034c15b8006809f032c02787050ebe228c426820f02520562036c70505e600bc0a9806d01ce1a8c1078159033e0172036c705113e013e355805c80130bcc065805b058202e437a80a3065a15dc030805d045e1aac02b800905e2415a01ad0511ffe01b401a84731d5a30cc5e08f7121020bfc5288597011500d66c6804f192a07440f3943702e606f40df8f711e261e5c07582ff2222065452887af1c961e2401a80c500fe01f45dd85730d3a09842418d6a80db01b423992ff286d01b6619831280d7167c5534043846e3642010d16929b6480a00fc01f041e056402e85f9015e010c006801b01161c0c0bd88490c1e0d6c03581b300c2122c0cb802100e101ae436886b239e43d40aa404380ba083c05784c9041e05642fc8cc102f5007e107806d003e01bc0ac805d0bf202bc05c80431092183c0358010803f01b4107815900ba17e405786f3003e01443f187f510a243d4264815480db01b4037c20f00ba0564060806f1986213443680612a1601c2037c095017101b6036820f02b2573402e406d841e056402e85f9015e1bcc00f8051114602e403687e310a20554381808a80db0034035c01f009a056403787032512207c0bd40438086016a012c05f00021a7c02e8061004a043404e824280d30094006400f82c6003a021c70502f500de7c88d831bda04e40918ea6805f1624038858f037601849f2805c804b007c012816310c9009602f8001003e510402180d3056e0094066821300921d44034831103e64e7c16b8c39005e077401b406980d6017c06680b52882084c0af8c390292000400f8043056e034c024873d03b60214034940b0e22199400b835303b901a602e814f0bde033c05290452066150c034406b82be017c000801f2882008c24b86210c4a01b488a404380be007c00082b71bb618841789272804b000c07e4001804a46ac012805b00be082ca208ff50586016410d8000804b024418a823b06220c7c04780b9003e010c02f806b02e60bcc0128741001a034c258856b0c1a022c794859f0e063ccc93c87612222228c3d687d1103a20cc3f8923917024914083833b0466108c132402581220c4418f8043011e02e42b586f500d61a5c91f80248123010c04780b90ad6017c0a48091001a086c0a7879f011502460af9441222a017a047c58d2882017c1098edf02ae044c1bc820b135501de03b81d4811355c409a405f8112007c02f408980860184045805d07f215b40ac85f9248a20dc428825b04760ec2024c74d003e0122042d3cd17a101ae00f805680bf28140ac404382c6007c432402b84ea48b200fc05d003e00ac021831f02c6056c107815900be443c94e84c900c20fe43558cad23a20e6202fc20f02b217e400f815f02c6052402f94410492097405a86ab0d020182015c01f02be00ac12e903b005501a603486ab229500ae00f81630292017ca20820f02b20c3c02e80af047617e401582492992219c41c910100c100ae25880b8803f0c4402f9441041e02240358111010a00ac348802f003e0162015c5890056042c00f80f2810b162439e86a3011e461c89081a322ae042cae0406b80be510412480850122035c035805c81af083c0ac809586ca0182048c20f01e2056418a823b00ba17e4a6488631092330a044c31f0e7a017ca208589041e1b9c37683150476092c1268089260a077c1948bc521fa1a4406b835326f5022602e8315010a017ca20820f0112024425c86ab02b201742fc80af04761a0c43188511092229c682806929ca025206bc05d02b2053c06787011e21024602f9441062a093413885890359022618a824b0b121a8c0478bf91dca50ac0f6408580be51042c48311041a33d418a8691049607240ea800f039a073c616808522e5017ea83805f0376058c3b392bf0622083c0ac810100be06ec0b1873d063e022413a81a12892070404889f901ad024602e83f32706053c38892e52a8102260b1831480bf022412f805d01f6017c0cb809081f7017410781590bf24f9403480fb1146473ca06921484bf01c42ca814904be) (ReplayFast.packedGroup 6 0x240088af326420124a38805d07ce0a3c02f85bf20ca18bc83f405f801251c402f8f95173e4c1a02fc62f1f3e2e7c14d405d80163c0c2de833303823e543178f9e806f002c781932109de4d5201ac001006e016c05d803500224e9c19682c5193a50140b3804702c6045c298847280b7010c196404d8412412a025c66720a900de00880bb006d01265538dc5148501060ff904e806b02ec0088035006f4e9c01b40358002010401a91b300160cb40218299043a49cc333806a806b02ec05f801119f600d201bc009006d010605d80bf002233ec10280358012414c8d982992595005e035821d04090026000831f00220024387800d05ce0ba401a81c50446199c29880a122ee39b40238bd302125404ac88795017a0eac00b40358002002418f870f05d200046a38001001a1c3c0018c4b22ee012c736400980020104004831f08fe00d4032820f0cd2312c15b88b724e62f0c3868b410c02084c3a681fb058a55cc10d9590806b0024107804100b9002601a883f0012010403280112a2e4a4c0f381d71a9100d600880412a2e00245b781e50a6e01946c6400980822dbc02482c5000219e408186671786010414080112a2e144ca5e831f00121a9c62b8d130a6227f48dc40098012344c14d83df0c5e4c1ca354009802247344c792df0f360adc01a82771bd616cc12c83e507be0f9c3178009112616fc8324049858a01045b7951d0022545c18f81030092013408981612372143461484af103620c44138ddf2006286c2cb82f505fe1fec8438e8326ee3c240c8819302ba1a345ec8a250d12113a026c04125260044a8b81d70022079c7ce4049808208048e692728083000418f801106220c3c162804301ee080402380410a62547c3ba81910326056c024824f026a47543949272808300041628047063e0c3c0fe831101ee010ca208041070a19a461c8ca10e710106162894f00020c7c187820100160b14023813523121cf4a20831101ee07f401880410e9e013438e80ff1e760d4c02186670bde093c008808d1a262fbc02d829b04621d6c80b405b9a4a361c14784f1154d013618f830f049e0804939404180020c7c18782c503fa011c09a9441062203dc0188739257e01040c99166802300043b2804d063e00442998c1f0cd21cd4371805b06220c3c162944101ee07f4023900b006204d48d2916680b700040088c1f00b616a4334804d297a547402f88b32a35017e000805b009a00442d494bd1786002c10e88cd183e19a4a8e85f716de1d9429987350dc6441c1628103019210fc8dc40118002013402d876500862dbc23f81ef00ca363429791b900be54740088d911b0a16b48838b9c80bf013402d804300ca083c02ec2b72a360ac46b9404d8002016c026889d065a125416280430a66182c239404d80021d9423f804d00ba14bc00090550e46360c0c19049042e07fc82581a9209d017600087350e1a360c828820303f2412c2049048809b000402d804d0a664b7c9308e1680b700043b291910a660032026c0010eca01340768bc3058a19e470b847f1bda17743a9862124e501361628001009a1d9423f91070002323422b800b050224bc38681410b522fc442f839711be051a026d20f024e3a3c8ba81fb08ae002a024c20f0045010e000800d166201340248ddb20d649cc02180e3053d013610f804c80b3062c0f3404d80020b140238049001a376ca20804d0e1a0ed4056829f24e5013639e8353143a338c9e780bd2b0255da024c00100b21cbc16280470e7a1c8c0249441001a016c026805d0dde45247d681a7028e543c2e5930119390136000805b0cc60164397873d058a1c8c024804d0e5200346ed9441174a3344377805f0ea602249be830f017e0a9c343405b80020164394873d00b62e94639805f8b1214da02dc05900b619ba02ec6ed09aa55ca02dc0010e5e0b1402387230e521cf43108619257e1bbc268957280b30034a02821f00ba016400082c501b2510439e866f22521c347d6818280b3000402e8059001a376c005873d1a26016c1188d85036207dc6c3939d08da19bc3868ce280bb188c026847280b735cc0fc900e80b3003402bc171049d0136000800d01622e9410881e68093137c0c1402f803a19e426784e4803b00043a7858b0b0a16340dc80410e721cc437386f70e1a1c3c15781e7005e0074026956b012e24c402480570b3e3f0a02bcaa70d5a3f12024c04901150076000874f00821cc42c6858503ce1c3c386801d07e2450427080bd24c214fa024cb1b0d5a480c58d84050de617dc2cf84b5055e0124289808113cd012625a8a89130628b403d811d10f637f4a028a50808300043a780410e6a1c3c2c2858d03ce012402082c4809f27c43f28b7b0de6013cad6854d2b29013e288804e80a3144c2c98fbe809f0ac44ee89d509160672020c2c3000216342c281e7009e4bdc3a780410efa015c1db80bd00a1015e2c6858503ce013c2c5808d010e0146137853e809f0004392858d0082312c3a584d7005e4eca020c21f000216143a7858d03ce1cd4373870f0082012427340418c4600043a7821f173500be3a8802f0b16013c61992670082498410380bb01524b7ca97956080830104000404f8b0a079c270853e809b000462584a0805f0004271874f1966139c97c802f0e6a000438781e7009319e4239402f8586)))) (q (q (ReplayFast.packedGroup 6 0x1a403d80770d2e1bd43a6876f1092207c01e80a7156d00f60428db70079003604b84e5285a0634050400b8006023402f800b00190386001808d00be0faa06cc6ad1659035e05c842113f9034e3f28597284503462c8859f036e033e03b85ec81970074a2240c98cf64d12012c0bf004a167c5b740c7892a2faa05fc0c7017e07d410c8d96818f366484a8203213d02fe6cd8209212d024ea7680bf13421a9424e809280f301e40014025804a031c6d982191b8d031e0fa8209219d003600690be818b11e4060c01d076e287c25c84e28003050400040bf83e2000205ac179000102c628c8000815f1df400040ad8b8e0002054c99f0001028e415800081430594000409b8efe000204bc50900010256484800081274fcc0004091a9120002047d3d9000102268178000810b236400040838fce000203ec533000101ee398800080f31cac00040778eca0002038c727000101be390800080db1c3c00040698e1a0002033c53100010196333800080c319a4000405f8e5e000202ec72d000101362978000808f0124023404b8b2e2dba023c04b009a017c02e8047002e0184750812f02723c04a288f8a80c300040328017000608c4030872f0cce2f0c3204061802e3fcc76991b124c2047a02ec00100ba005c001850500c240746cc823121463f743958bc311be1df4101909480c3005c0d7405f80be005c370405f8b6e263c4dc404d80ba0c3c04d8017280a0c4402a8edd0b6e01340f387ff231e058c2ca891280bb000c1618017065a12542db8beb280a26e2026cf811d323542025c04b0099015600b8dda809b00040268039002e01545e191b30cce428a02ac001009a005c0018055065a427c39790a280ab005c02b80010006005ca0282c3009a00e4320853300aa4df49d389b880ab000400186410e5e3f7c00b91ff092a5014161919b137101360008039002e000c18f82c3009a0154a02830f062201743978533137206f4a1b811f1d39017604d864080ab000401c804d00060b0c00b9517237214cc6658ed1020a4a4c8d282790c81013600080171bb62f0c2d4951680970124025813702623452025c04b0092005ca288e77027a34b2025c0030586012c68a813b1aa1012e09f813d1d2101261618002808f00040018dc30e5e36fa008c0bd015a02fc2378010808300042988039843e000a015c58d0076058c0b481d5062a11d48c7802a806f00742048dd2806b51340e18bd0804300043b28531003a312c00d9441257e069410386a4802f00041778002801f06ec0074011a41a001a005c00b1b5a03946da400da19a085c6e1400b83fe082485b400982c60c42001c0010016170c000800b001a002433390550002002c006866701421d3400b81fb000645dc8ba8a3f008e089423f870f00221e54090803100aa0eac1ac40118002002c0068667002e07ec8bb847f002200b407b810901f21954acd8021230a3b843b686490002002c008800d03ce199c4ab91691f390086000800b002200340f3866700060c5411d80211f39005e000800b0e1e0bac17381cb25a9002e0008039006e00d4497800b0cce05c4939400b808200d4497800b007200dc00b801123fe0ccc8c181710d820704939829b07ce238480382311cd1010601a80390c3e0ccc0e084728073010400482c5007219e47854039800200e400b8aa7006e002428982c5023a41440818531196a2902020c039002e004455c4039800200dc004804a806f00d4497805b0012360c01a800b006e412422b8bad0f36413ca55804c806f00dc02d80091b0600d410b81ff2096413c82a8bad0c8e06d480640378012016c6c18039006e412a01cc035045a002c02d80091b0608248278bad08ad00de20494b70082412200bc01700b600d4314822d0016002482a866f03c6115a00bc629006a00240248039002e1b048ff847d08f613b200bc039009200240088037002e095423c918f20a23e4409f8d82802f00043148049007200dca4880350012005c6c0861f1ed64134829854903a6076437393a0802f012401c80370c52002400b90511e1613bc8294017806a08b40059491002247fc19983b7038e07041a881d3002e42048398f9b027e2b9a01bc0350c5208b40058009002251c430f8255006d00e60008049006a18a4116800b00221414298816100be0174033806115e60f941f3828f00d216441578be308aa11d4162810300da3c64836906120fe41dc1cf8039106a106c35e88090fe204cc114823310863012036c053052218bc787906520b2418c06886bd01d2046c03c4069806a18a4116800b1a0218bc11881712021019e005800900c251c202fc049006a18a4004805f0d8202f423e847b24c251d4829405f806a18a402f40498332012202fd1ff0d810126024805d8cf20b12024c0350c5208b4005800900220174024806720ae3c6427a805e80cf002c31780671e1e017e147813300bd019e004801109ea0f7c82a4049806a18a4116800b0012004412a804928e211e482a918f07ba378202ec0350c5208b4004801100ba0184024806700d2420484385c107ba41ea034c5bd0b7e420c1ee907880cf00d4314822d0016002403383dd00d2414c858905080d300d424a8333057a070480382311a91019e01a800920aa3e740e0833280c300241ef93eb20aa3e745cf927280bb00d4314822d0016) (q (ReplayFast.packedGroup 6 0x1f9428680491dad003e00382b7002e058405c800f2846022c06984af13fa016c36382cc801f0124752400b80923ae2003c015000e020c01c40078072001c0108018800f00e40038029004e006400a8067003a01ec27194cb09ca01b41b8800b001e4502005c02900ce00742718371002a009c03d806d09ca532c00380190016003e05980bd23fe078406f802700ce005403d806d23fe0c4400c400b8016019c00a802700f601b400d8019010e3272005c02900ce00742718371002a009c03d806d09ca532c00d80cd000e002c00c807301ee00c404384a7295a12540494007804e003c00394910072019c1f68371029a0fba007c00f0016009c00f8479002211f4011823d01162c6c0f586ad21ad008e01380672081007eaee8018801f006400a816d0056008a005c02900320054006802f0b1a00cc02680670ffe05dc1da800b09be007c007816322d9007e0178019002a00cc033804d02ee00343ff83b5004e08d400f858d0016137c9b5915500ba02740a84033805e163401b402f805200bc01984e3006a00e2019c04d03cd00be2c281e68053005401386e7008201ea013c03d003a00e402484e50976005427583710706006c0668019257e5104a3486a4803f43846e6820921a9006600b80190b6e007c0208039006a233c0f3401f803216dc00a8039019a020c033801b003a007c157803b09c60d6c01480272a3a52f451286990d5a4864451884d1d8d00a601c8067003216dc00f82af047219e41968b6f00ce181a00fc03900ce007400c832d003e00a47d180332bce165401d4029803e012c00c401f80720cb400c8067005e08e433c802900362dbc01d801d003e144c7df8f4301de0202017c03900ce0cb401786070072019c017801900362dbc28980511e86020407788d311b900ce06d90a8803300e40199517008e013400c80950cf212aa00cc0332a2e16140238019009a0f8c03140478066545c0268585006f00e401a80628067022c1968015006600dc01c8067003a011c33c84eb09ca0f8c04740478036019c02383dd17de180a023c067003a005403d86e709c60f540c3909a806f0cb42c2804d006e033c023804f00be0f8c01c405f809a025484d8679030d013e026804926c9011e0268015294a02c425c8cb2806f013400685d70196180c23680c08067009c019804d001a161400a85e9018a00e401a80e08067009c1968041001a032c0198035006e02fa019c01d001a138c01d87ff055e03043014027865a01040178606803300542c2804d0be5005601c8079006600541f6804900720e0c0238033002e00bc00a801b019a1d3c03c8077047213941578215225e009c00c802301dd006615b804f0032022a023c0390e9e1d340198a3f008e0e0c02482072929011e00a803900f200cc1f6401580f21d3c01980150182005c05e905b00ee1ffc2554015807203343a68047004e005451f8214808f00343a78747008e00ccaa186ef00be018e02484ea80bf005c019802f09b214fa02dc6ab1465011603a800d110a0a8404f87c7008a24c4a268077063500d6024823900360e0c1b8800d006a1ffc03187c703ce43dc00d805b03820784077405b803a13940f390f7237e006c25d800d024a016c06c82390ada4e9c3ff8c0f003a079c006805f27de3cd40a48d631341017e3568aa680b708e43ff8235003a1394256800d0eaa016c0358bcd0a920174052859f0b2a2d8a02ec5951b5500d6024801d09ca1b9c11c801b00ee0244ae880a30069016e68e8d350262372a001c5c900050166054800280a701c4001404780de000a01ec05f000500ce02e8002804b005c02d400d801a019401c4019965222c441180b6801b005c00c800d0bc603741ed87ff274e00f411386bf0c12022200cc019001a14140e8800103ce009401985670b1a163c0dd818f002e031c1888053060a56ec245804680a70e2c05c805309622a249bb8ab680a727c42ca92748067005c019403d80d24c72019c001274e24bc001800d0002031c0f393f1274e00948b881730ffe006402e8023231e514401e80590d523bcc22980c30ea600cc35f8069241e55da019c25300661afc352841919fe3f7c03f951b0f0603546e18c0102fe014c0558dcc807b514400087ff03ce4e9c9f886bf00d219646688bdd17661e52012c0010ffe4e9c0f38069004a005ca208ddb041a5124779815f2a410096001800d015a000c006800103ce1ffc02e8069002e031c0428025007a09ec8e9403d80060b0c001800d00021ffc9d3898f03ce01a400b80c700ba021401280192a220234103822704ae49749a2803d1fbd0236034934c804b00944d7408592a65334a7e403d889605f2012c19b283500660068001274e1ffc01c80170c0201a435f892f28a5003600182c3002e01a403d8077274e00341038227131e079ca808085018e1ffc3a3874d0d7e196c32c820d06a637ec0f0818d2109003600b803d00d201ec03b81e7022601a403d8077007a031c3ff918f0032079c0f4874f012e139400691950142006c1c483af03c2226c01240198472016400c408580ee079c3a780c8807b02e4034807b00ee00f49d39171002e0214158903f0a0e022a042d3a722e2031c28f80852a3642a2042cddb16d500f6034807b00ee058400b8a97274e45c406389dd056200f41828ddb0622501402c890e807b) (ReplayFast.packedGroup 4 0x10ca02800912ea026403e808b0022050a004c0010206003c00480150086015400b940500320044045800f062205240008103002a005ca0280550e7a343c06a8b6b03a200343ff87c700a6232455c8b510295003e00780010206005c00581052526008400e8d8128a249846918127268a006c05d80bd005a00fc2c795551f0e23fc09c8240803b000400b800b020a4a4c0818021007206ac687800d003a1f1c4c794bd01aa052c1ed90c68043005c02c85890022014ca498e62801f000400b8103001e01640088053131a366ca2881391f49003e0088017001e498405d92df2aaa3f7a007c08b0002005c005800f023a3c82007c00702c2003c516401f803a005c012832d018e501400c401d801a005c5e1401b8002040c15b8cd5002a0afc9768d0e803301f43de4015802e015a008c007003202e2007d4d1025a32e2000c00100aa0044000824f002e05c400080550021002e00380b8800300e400b800b0002003c00a80198a1a022a00ac007065a46e42f79013215d003e005800f00b21b8c04d820f00fa000400b832d2152001c0b5400b800e02e40058017002a022c4fe86ab24dd005600380b9196a022a005c017065a545c005401180923a72007c039002e0adc007807d00223a9481f86791e0e04dc6bf4011800e00e4007807d0cba))) (q (q (ReplayFast.packedGroup 3 0x50141878efb008a012429f40038022000c01e8000800700e400685ef007200646b280031b6200346e5862f0d562b1200cc039002e003402a916b291a006a001c039002e1e4c0068003001200e4006839b003a2afc00b800b0f2600041ec8da906ca2a3400f82b702e21e6c96f8c570032026c2d885cc803f00e4006800b0f2602d40098049001e345c0828986803b00246b28017043a28bc349805b0e0232fa00dcd9b1b961ab4a5e4009801200e2003c00701ad003600680ae803300348954015801a434a007d4fd001b01e4000400980c200060008103002e00240b88ca3003e343a004c0010016041400b8103001e) (ReplayFast.packedGroup 2 0x34003400f800200f4007801500260adc19694bd203d001e0038aa6801b000c00680110d26006466791c510d9006611885d48023002400b8a2e801b00243568003000200f410e8919001a0a746e28119026604dc529831f00aa0c3c13f80451ff10036004821d000200f400b86ad053a3714529831f00aa)) (q (ReplayFast.packedGroup 1 0xe005800d154e00e4003807d001a005c5188003130e03d46af81d101a1000e004800d157e000c0028017095e14340078a8d15b22b12003c00d1572) (ReplayFast.packedGroup 0 0xe400180650001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41664 : (runProg 6 (evenMask 217) (s41664,get4 s41664 0) p41664).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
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
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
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
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h32 h52 h56 h63 h64 h68 h76 h82 h84 h89 h90 h94 h96 h107 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s41664 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3656,(R Z7649 u28 28),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R Z5278 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1894,Z6172,Z1894,Z1894⟩,⟨(R u121 Z2535 121),Z6920,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z270,Z3859,(R Z7763 u28 28),Z270⟩,⟨(R u7 Z1132 7),(R (R Z5596 u32 32) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,Z6512,Z2030,Z2030⟩,⟨(R Z2740 u61 61),Z7060,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R Z436 u89 89),(R (R (R Z4435 u32 32) u96 96) u107 107),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1464,(R Z5708 u107 107),Z1464,Z1464⟩,⟨Z2213,(R Z6731 u68 68),Z2213,Z2213⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7243,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z664,(R (R Z4983 u32 32) u96 96),Z664,Z664⟩,⟨Z1752,Z5845,Z1752,Z1752⟩,⟨(R u126 Z2382 126),(R Z6838 u68 68),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3341,Z7418,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3712,(R Z7703 u52 52),(R u65 Z26 65)⟩,⟨Z956,(R Z5427 u117 117),Z956,Z956⟩,⟨Z1928,Z6252,Z1928,Z1928⟩,⟨(R u82 Z2599 82),(R Z6944 u52 52),(R u82 Z2599 82),(R u82 Z2599 82)⟩⟩,⟨⟨(R u7 Z310 7),Z3881,Z7788,(R u7 Z310 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z5617 u32 32) u96 96) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2077 u120 120),Z6580,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z2816 126),Z7123,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z519,(R (R Z4463 u32 32) u96 96),Z519,Z519⟩,⟨(R u63 Z1566 63),Z5732,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2256,(R Z6751 u68 68),Z2256,Z2256⟩,⟨Z3104,(R Z7263 u52 52),Z3104,Z3104⟩⟩,⟨⟨(R Z702 u94 94),Z5006,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1787,(R Z5961 u68 68),Z1787,Z1787⟩,⟨(R u63 Z2417 63),(R Z6855 u68 68),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3430,Z7453,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,Z7729,(R u65 Z66 65)⟩,⟨Z1038,Z5468,Z1038,Z1038⟩,⟨Z1963,Z6324,Z1963,Z1963⟩,⟨Z2646,Z6986,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z333 71),Z4214,Z7812,(R u71 Z333 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z5639 u32 32) u96 96) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2131 u107 107),Z6652,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7147,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4595 u107 107),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u1 Z1675 1),(R Z5764 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2295,(R Z6774 u68 68),Z2295,Z2295⟩,⟨(R u62 Z3192 62),(R Z7285 u52 52),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z739 71),(R Z5032 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1823,(R Z6020 u68 68),Z1823,Z1823⟩,⟨Z2472,(R Z6875 u68 68),Z2472,Z2472⟩,⟨Z3508,(R Z7484 u52 52),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z3803,(R Z7747 u28 28),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1084,Z5537,Z1084,Z1084⟩,⟨(R u7 Z1992 7),Z6440,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2665,Z7026,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z369 71),Z4390,(R Z7846 u52 52),(R u71 Z369 71)⟩,⟨Z1385,(R Z5672 u107 107),Z1385,Z1385⟩,⟨Z2180,(R Z6712 u52 52),Z2180,Z2180⟩,⟨(R (R u57 Z2948 57) u61 61),Z7193,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z632,Z4922,Z632,Z632⟩,⟨Z1724,(R Z5797 u107 107),Z1724,Z1724⟩,⟨Z2345,(R Z6811 u68 68),Z2345,Z2345⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7338,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z799,(R (R Z5242 u32 32) u96 96),Z799,Z799⟩,⟨Z1855,Z6080,Z1855,Z1855⟩,⟨Z2497,Z6892,Z2497,Z2497⟩,⟨Z3596,Z7604,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3665,(R Z7671 u52 52),(R u1 Z13 1)⟩,⟨(R u82 Z897 82),Z5287,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1899,Z6192,Z1899,Z1899⟩,⟨(R u121 Z2548 121),Z6924,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z289,Z3863,(R Z7767 u28 28),Z289⟩,⟨(R u7 Z1141 7),(R (R Z5601 u32 32) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 Z2042 56),(R Z6528 u52 52),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2772,(R Z7072 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4442 u32 32) u96 96),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1472 u61 61),Z5712,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2244,(R Z6737 u68 68),Z2244,Z2244⟩,⟨(R u57 Z3033 57),Z7247,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z678,(R (R (R Z4987 u32 32) u96 96) u117 117),Z678,Z678⟩,⟨Z1756,Z5878,Z1756,Z1756⟩,⟨(R u126 Z2390 126),(R (R Z6842 u28 28) u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3376,(R Z7434 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3718,Z7713,(R u65 Z30 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5434 u32 32) u96 96) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1948,Z6268,Z1948,Z1948⟩,⟨Z2613,(R Z6969 u52 52),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z320 71),Z3885,(R Z7792 u52 52),(R u71 Z320 71)⟩,⟨Z1182,(R (R (R (R Z5621 u32 32) u96 96) u107 107) u117 117),Z1182,Z1182⟩,⟨(R Z2081 u120 120),(R Z6596 u52 52),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u56 Z2826 56),(R Z7130 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4478 u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1591,(R Z5739 u117 117),Z1591,Z1591⟩,⟨(R u12 Z2261 12),(R Z6756 u68 68),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3114,Z7267,Z3114,Z3114⟩⟩,⟨⟨(R u7 Z707 7),(R Z5012 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1792,(R Z5980 u68 68),Z1792,Z1792⟩,⟨Z2429,(R Z6859 u68 68),Z2429,Z2429⟩,⟨Z3441,(R Z7459 u52 52),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R Z7733 u28 28),(R u65 Z70 65)⟩,⟨Z1049,(R (R Z5510 u32 32) u96 96),Z1049,Z1049⟩,⟨Z1971,Z6337,Z1971,Z1971⟩,⟨Z2651,(R Z6995 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z337 7),Z4230,Z7823,(R u7 Z337 7)⟩,⟨Z1355,(R (R (R Z5648 u32 32) u96 96) u117 117),Z1355,Z1355⟩,⟨Z2157,Z6672,Z2157,Z2157⟩,⟨(R u56 Z2894 56),Z7154,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨Z599,(R Z4616 u107 107),Z599,Z599⟩,⟨(R u65 Z1692 65),(R Z5770 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2310,(R (R Z6783 u28 28) u68 68),Z2310,Z2310⟩,⟨(R u126 Z3197 126),(R Z7290 u52 52),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z746 71),(R Z5043 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1831,Z6029,Z1831,Z1831⟩,⟨(R Z2480 u64 64),(R (R Z6879 u52 52) u68 68),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3521,(R Z7578 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3823,(R Z7751 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1102 u18 18),Z5559,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u7 Z1997 7),(R Z6456 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2706,Z7040,Z2706,Z2706⟩⟩,⟨⟨(R u1 Z392 1),Z4416,(R Z7851 u52 52),(R u1 Z392 1)⟩,⟨(R Z1390 u89 89),(R (R Z5676 u107 107) u117 117),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨(R Z2187 u122 122),(R Z6716 u68 68),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z2958 121),Z7198,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z646,(R Z4928 u107 107),Z646,Z646⟩,⟨Z1734,(R (R Z5807 u107 107) u117 117),Z1734,Z1734⟩,⟨(R u62 Z2351 62),(R (R Z6816 u52 52) u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3318,Z7342,Z3318,Z3318⟩⟩,⟨⟨(R Z808 u96 96),(R Z5254 u117 117),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1866 u68 68),Z6104,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2501,Z6896,Z2501,Z2501⟩,⟨Z3611,Z7615,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3677,(R Z7690 u28 28),(R u1 Z18 1)⟩,⟨(R u82 Z909 82),(R Z5294 u117 117),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R Z1920 u117 117),Z6208,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2582 u18 18) u52 52),Z6929,(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩⟩,⟨⟨Z294,Z3873,(R Z7774 u52 52),Z294⟩,⟨(R u7 Z1148 7),(R (R Z5606 u32 32) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2052,(R Z6548 u28 28),Z2052,Z2052⟩,⟨(R u62 Z2781 62),Z7077,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z484,(R (R Z4447 u32 32) u96 96),Z484,Z484⟩,⟨(R (R Z1496 u89 89) u94 94),(R Z5718 u107 107),(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨Z2248,(R Z6741 u68 68),Z2248,Z2248⟩,⟨(R u121 Z3059 121),(R Z7252 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z683,Z4994,Z683,Z683⟩,⟨Z1760,Z5918,Z1760,Z1760⟩,⟨Z2401,(R (R (R Z6846 u28 28) u52 52) u68 68),Z2401,Z2401⟩,⟨Z3384,(R Z7444 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,Z7717,(R u65 Z34 65)⟩,⟨(R u20 Z976 20),(R (R Z5438 u32 32) u96 96),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1953,(R Z6288 u52 52),Z1953,Z1953⟩,⟨Z2633,Z6975,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4072 u32 32) u96 96),Z7798,(R u71 Z325 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z5627 u32 32) u96 96),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u57 Z2089 57),Z6616,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 (R u56 Z2834 56) 63),(R (R Z7135 u28 28) u52 52),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u12 Z550 12),Z4508,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5753 u107 107),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2282,(R Z6761 u68 68),Z2282,Z2282⟩,⟨(R Z3118 u122 122),Z7273,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u7 Z716 7),(R Z5017 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1814,(R (R Z5992 u28 28) u68 68),Z1814,Z1814⟩,⟨(R Z2451 u127 127),(R Z6865 u68 68),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3447,Z7465,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3780,(R Z7737 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1072 u117 117),(R (R Z5514 u32 32) u96 96),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1975,Z6408,Z1975,Z1975⟩,⟨Z2657,Z7008,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4319 u32 32) u96 96),(R Z7828 u52 52),(R u7 Z341 7)⟩,⟨(R Z1364 u28 28),Z5656,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2163,(R Z6684 u52 52),Z2163,Z2163⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),Z7163,(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨Z620,Z4644,Z620,Z620⟩,⟨(R u65 Z1700 65),(R Z5779 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2319 u61 61),(R Z6788 u68 68),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u126 Z3207 126),Z7298,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z758,(R Z5231 u117 117),Z758,Z758⟩,⟨(R Z1843 u52 52),Z6044,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2486,(R (R Z6883 u52 52) u68 68),Z2486,Z2486⟩,⟨Z3528,(R Z7591 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3829,(R Z7755 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u82 Z1108 82),(R (R Z5587 u32 32) u96 96),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u71 Z2013 71),Z6472,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2716 u84 84),Z7045,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4427 u32 32) u96 96),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5687,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2198,(R (R Z6721 u28 28) u68 68),Z2198,Z2198⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7220,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z651,Z4932,Z651,Z651⟩,⟨Z1740,Z5818,Z1740,Z1740⟩,⟨(R u62 Z2360 62),(R (R Z6827 u52 52) u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3322,(R Z7358 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z823 1),Z5262,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1870 u68 68),Z6124,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2505,Z6900,Z2505,Z2505⟩,⟨Z3635,Z7624,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3696,(R (R Z7695 u28 28) u52 52),(R u65 Z22 65)⟩,⟨(R u20 Z919 20),(R Z5308 u117 117),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1924,Z6232,Z1924,Z1924⟩,⟨(R u82 Z2590 82),Z6937,(R u82 Z2590 82),(R u82 Z2590 82)⟩⟩,⟨⟨Z298,Z3877,Z7779,Z298⟩,⟨(R u71 Z1163 71),(R (R Z5611 u32 32) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2067,(R (R Z6564 u28 28) u52 52),Z2067,Z2067⟩,⟨(R u62 Z2789 62),Z7102,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z493,(R (R (R Z4454 u32 32) u96 96) u117 117),Z493,Z493⟩,⟨(R u62 Z1510 62),Z5725,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u12 Z2252 12),(R Z6745 u68 68),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7256 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z693,Z5002,Z693,Z693⟩,⟨Z1764,Z5950,Z1764,Z1764⟩,⟨Z2408,(R Z6851 u68 68),Z2408,Z2408⟩,⟨Z3390,(R Z7449 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,(R Z7725 u52 52),(R u1 Z39 1)⟩,⟨(R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52),Z5448,(R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52),(R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52)⟩,⟨Z1957,Z6308,Z1957,Z1957⟩,⟨Z2642,Z6979,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4201 u32 32) u96 96),Z7804,(R u71 Z329 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5633 u32 32) u96 96),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2117 121),Z6636,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 Z2842 63),(R Z7143 u52 52),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u12 Z557 12),Z4548,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u1 Z1663 1),(R (R Z5757 u107 107) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6767 u68 68),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R Z3123 u122 122),Z7278,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u7 Z723 7),(R Z5023 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1818,(R Z6008 u68 68),Z1818,Z1818⟩,⟨Z2455,(R Z6869 u68 68),Z2455,Z2455⟩,⟨Z3500,(R Z7472 u52 52),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3786,(R Z7741 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,(R (R Z5519 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u7 Z1984 7),Z6424,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2661,Z7022,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z362 71),Z4342,Z7839,(R u71 Z362 71)⟩,⟨Z1375,(R Z5663 u107 107),Z1375,Z1375⟩,⟨Z2171,Z6700,Z2171,Z2171⟩,⟨(R u57 Z2940 57),Z7171,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z626,(R Z4680 u117 117),Z626,Z626⟩,⟨Z1706,(R Z5791 u107 107),Z1706,Z1706⟩,⟨Z2336,(R Z6806 u68 68),Z2336,Z2336⟩,⟨(R u63 Z3230 63),Z7329,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z773,(R (R (R Z5238 u32 32) u96 96) u107 107),Z773,Z773⟩,⟨Z1847,Z6060,Z1847,Z1847⟩,⟨Z2490,Z6888,Z2490,Z2490⟩,⟨Z3579,(R (R Z7595 u28 28) u52 52),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z247,Z3835,(R Z7759 u28 28),Z247⟩,⟨(R u82 Z1115 82),(R (R Z5591 u32 32) u96 96),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u71 Z2021 71),Z6492,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2729,Z7049,Z2729,Z2729⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4431 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1455,Z5696,Z1455,Z1455⟩,⟨Z2207,(R Z6726 u68 68),Z2207,Z2207⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7225 u52 52),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z656,(R (R Z4979 u32 32) u96 96),Z656,Z656⟩,⟨Z1746,Z5830,Z1746,Z1746⟩,⟨(R u62 Z2367 62),(R Z6834 u68 68),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3333,Z7384,Z3333,Z3333⟩⟩,⟨⟨(R u1 Z830 1),Z5270,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1879,Z6148,Z1879,Z1879⟩,⟨(R u57 Z2512 57),Z6911,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3645,Z7629,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3658,(R (R Z7650 u28 28) u52 52),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R (R Z5281 u107 107) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1895,Z6176,Z1895,Z1895⟩,⟨(R u121 Z2541 121),Z6921,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z271,Z3860,(R (R Z7764 u28 28) u52 52),Z271⟩,⟨(R u7 Z1135 7),(R (R Z5598 u32 32) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2032,Z6513,Z2032,Z2032⟩,⟨(R Z2741 u61 61),Z7061,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z440,(R (R Z4437 u32 32) u96 96),Z440,Z440⟩,⟨(R Z1469 u61 61),Z5709,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2215,(R Z6732 u68 68),Z2215,Z2215⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7244,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z665,(R (R Z4984 u32 32) u96 96),Z665,Z665⟩,⟨Z1753,(R Z5848 u117 117),Z1753,Z1753⟩,⟨(R u126 Z2384 126),(R (R Z6839 u28 28) u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3372,Z7419,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3713,Z7704,(R u65 Z27 65)⟩,⟨Z958,(R (R Z5431 u32 32) u96 96),Z958,Z958⟩,⟨Z1931,(R Z6256 u28 28),Z1931,Z1931⟩,⟨(R u82 Z2602 82),(R Z6961 u28 28),(R u82 Z2602 82),(R u82 Z2602 82)⟩⟩,⟨⟨(R u7 Z317 7),Z3882,(R Z7789 u52 52),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z5618 u32 32) u96 96) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2078,Z6584,Z2078,Z2078⟩,⟨(R u126 Z2818 126),Z7124,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4464 u32 32) u96 96),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u63 Z1569 63),Z5733,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u12 Z2257 12),(R Z6753 u68 68),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3105,Z7264,Z3105,Z3105⟩⟩,⟨⟨(R Z703 u94 94),Z5007,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1788,(R Z5964 u68 68),Z1788,Z1788⟩,⟨(R u63 Z2418 63),(R Z6856 u68 68),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3434,Z7456,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3760,(R Z7730 u52 52),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1044,(R Z5474 u107 107),Z1044,Z1044⟩,⟨Z1965,Z6328,Z1965,Z1965⟩,⟨Z2647,(R Z6990 u52 52),Z2647,Z2647⟩⟩,⟨⟨Z334,Z4221,(R Z7813 u52 52),Z334⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z5641 u32 32) u96 96),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2136,Z6656,Z2136,Z2136⟩,⟨(R (R Z2877 u117 117) u127 127),Z7148,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z4598 u107 107),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R u1 Z1677 1),Z5766,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2297,(R (R Z6777 u52 52) u68 68),Z2297,Z2297⟩,⟨(R u62 Z3193 62),Z7287,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z740 71),Z5034,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1825,(R (R Z6021 u52 52) u68 68),Z1825,Z1825⟩,⟨(R Z2475 u64 64),(R (R Z6876 u52 52) u68 68),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3510,(R Z7486 u52 52),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3805,(R Z7748 u28 28),(R u20 Z160 20)⟩,⟨(R Z1098 u18 18),(R Z5538 u117 117),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u7 Z1993 7),(R Z6444 u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2694,(R Z7032 u52 52),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z370 71),Z4392,(R Z7848 u52 52),(R u71 Z370 71)⟩,⟨Z1387,(R Z5673 u107 107),Z1387,Z1387⟩,⟨(R Z2183 u122 122),(R Z6713 u68 68),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z2954 121),Z7194,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z635,(R (R Z4924 u32 32) u96 96),Z635,Z635⟩,⟨Z1726,(R (R Z5798 u107 107) u117 117),Z1726,Z1726⟩,⟨Z2346,(R Z6813 u68 68),Z2346,Z2346⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7339,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R (R Z5243 u32 32) u96 96) u117 117),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1856,Z6084,Z1856,Z1856⟩,⟨Z2498,Z6893,Z2498,Z2498⟩,⟨Z3603,Z7608,Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3666,(R Z7683 u52 52),(R u1 Z15 1)⟩,⟨(R u90 (R u82 Z899 82) 90),(R Z5288 u117 117),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1902,(R Z6196 u28 28),Z1902,Z1902⟩,⟨(R Z2556 u117 117),Z6925,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z291,Z3864,(R (R Z7768 u28 28) u52 52),Z291⟩,⟨(R u7 Z1143 7),(R (R Z5602 u32 32) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 Z2044 56),Z6532,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7073,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨Z473,(R (R Z4443 u32 32) u96 96),Z473,Z473⟩,⟨(R Z1473 u61 61),(R Z5713 u117 117),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2245,(R (R Z6738 u28 28) u68 68),Z2245,Z2245⟩,⟨(R u57 Z3034 57),(R Z7248 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z679,(R (R Z4989 u32 32) u96 96),Z679,Z679⟩,⟨Z1757,Z5886,Z1757,Z1757⟩,⟨(R u126 Z2391 126),(R (R Z6843 u28 28) u68 68),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3378,Z7439,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,Z7714,(R u65 Z31 65)⟩,⟨(R Z967 u84 84),(R (R Z5435 u32 32) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1949,Z6272,Z1949,Z1949⟩,⟨Z2629,(R Z6972 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z321 71),Z3886,Z7793,(R u71 Z321 71)⟩,⟨(R u20 Z1183 20),(R (R (R Z5623 u32 32) u96 96) u107 107),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R Z2082 u120 120),Z6597,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z7132 u28 28),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4480 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1600 u96 96),Z5741,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u12 Z2262 12),(R Z6757 u68 68),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3115,Z7268,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z710 7),Z5013,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1794,(R Z5984 u68 68),Z1794,Z1794⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6860 u68 68),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3443,Z7461,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3775,(R Z7734 u28 28),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1051,(R (R Z5511 u32 32) u96 96),Z1051,Z1051⟩,⟨Z1972,Z6340,Z1972,Z1972⟩,⟨Z2652,(R Z6997 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z338 7),Z4248,Z7824,(R u7 Z338 7)⟩,⟨Z1358,Z5653,Z1358,Z1358⟩,⟨Z2159,Z6676,Z2159,Z2159⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),(R Z7156 u52 52),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨Z606,Z4623,Z606,Z606⟩,⟨(R u65 Z1694 65),Z5772,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2313,(R Z6784 u68 68),Z2313,Z2313⟩,⟨(R u126 Z3198 126),Z7291,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5209 u32 32) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1833,Z6032,Z1833,Z1833⟩,⟨Z2481,(R Z6880 u68 68),Z2481,Z2481⟩,⟨Z3522,(R Z7588 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3826,(R (R Z7752 u28 28) u52 52),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u82 Z1103 82),Z5561,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u71 Z2007 71),Z6460,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2713 u120 120),Z7042,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4422 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1391 u89 89),(R Z5678 u107 107),(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨(R Z2188 u122 122),(R Z6718 u68 68),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u121 Z2959 121),Z7199,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z647,Z4929,Z647,Z647⟩,⟨Z1735,(R Z5809 u107 107),Z1735,Z1735⟩,⟨(R u62 Z2354 62),(R (R Z6819 u28 28) u68 68),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3319,(R Z7353 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z5258,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R Z1867 u68 68),Z6108,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2502,Z6897,Z2502,Z2502⟩,⟨Z3613,(R Z7616 u52 52),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3689,(R Z7692 u28 28),(R u65 Z19 65)⟩,⟨(R u90 (R u82 Z910 82) 90),Z5296,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R Z1921 u117 117),Z6212,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z2584 u18 18) u52 52),Z6931,(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩⟩,⟨⟨Z295,Z3874,Z7775,Z295⟩,⟨(R u7 Z1149 7),(R (R (R Z5608 u32 32) u96 96) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2057,(R Z6552 u28 28),Z2057,Z2057⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7078,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4450 u32 32) u96 96),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R Z1497 u94 94),(R Z5719 u107 107),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u12 Z2249 12),(R Z6742 u68 68),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3071,(R Z7253 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z685,Z4995,Z685,Z685⟩,⟨Z1761,Z5926,Z1761,Z1761⟩,⟨Z2402,(R (R Z6847 u28 28) u68 68),Z2402,Z2402⟩,⟨Z3385,(R Z7445 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z35,Z3735,Z7722,Z35⟩,⟨(R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52),(R (R (R Z5439 u32 32) u96 96) u117 117),(R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52),(R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52)⟩,⟨Z1954,Z6292,Z1954,Z1954⟩,⟨(R Z2634 u52 52),Z6976,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z326 71),Z4094,Z7799,(R u71 Z326 71)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R (R (R Z5628 u32 32) u96 96) u117 117),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u57 Z2093 57),Z6620,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u63 Z2836 63),Z7137,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4518 u107 107),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5754 u107 107),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2285,(R (R Z6762 u52 52) u68 68),Z2285,Z2285⟩,⟨(R Z3119 u122 122),Z7274,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u7 Z719 7),Z5019,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1815 u107 107),(R Z5996 u68 68),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6866 u68 68),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3455,(R Z7466 u52 52),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3782,(R Z7738 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1073 u117 117),(R (R Z5515 u32 32) u96 96),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1976,(R Z6412 u28 28),Z1976,Z1976⟩,⟨Z2658,Z7012,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4320 u32 32) u96 96),Z7829,(R u7 Z342 7)⟩,⟨Z1372,Z5658,Z1372,Z1372⟩,⟨Z2164,Z6685,Z2164,Z2164⟩,⟨(R u57 Z2933 57),(R Z7165 u52 52),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z621,Z4654,Z621,Z621⟩,⟨(R u65 Z1701 65),(R Z5784 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2320 u61 61),(R Z6789 u68 68),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7299,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z762,(R (R Z5235 u32 32) u96 96),Z762,Z762⟩,⟨(R Z1844 u52 52),Z6052,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2487,Z6884,Z2487,Z2487⟩,⟨Z3531,(R Z7592 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3830,(R Z7756 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u82 Z1109 82),(R (R Z5588 u32 32) u96 96),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u71 Z2016 71),Z6476,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7046,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4428 u32 32) u96 96),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1447,(R Z5689 u117 117),Z1447,Z1447⟩,⟨Z2200,(R Z6723 u68 68),Z2200,Z2200⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7222,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z652,(R Z4933 u117 117),Z652,Z652⟩,⟨Z1741,(R Z5819 u117 117),Z1741,Z1741⟩,⟨(R u62 Z2362 62),(R (R Z6829 u28 28) u68 68),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3324,(R (R Z7360 u28 28) u52 52),Z3324,Z3324⟩⟩,⟨⟨(R u1 Z825 1),(R Z5264 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1871,Z6128,Z1871,Z1871⟩,⟨Z2506,Z6901,Z2506,Z2506⟩,⟨Z3641,(R Z7625 u52 52),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,(R Z7696 u28 28),(R u65 Z23 65)⟩,⟨(R u20 Z921 20),(R (R Z5418 u32 32) u96 96),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1925,Z6236,Z1925,Z1925⟩,⟨(R u82 Z2593 82),Z6938,(R u82 Z2593 82),(R u82 Z2593 82)⟩⟩,⟨⟨(R u7 Z304 7),Z3878,(R Z7780 u52 52),(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),(R (R Z5612 u32 32) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2069,(R Z6568 u28 28),Z2069,Z2069⟩,⟨(R u62 Z2790 62),Z7103,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u12 Z500 12),(R (R (R Z4455 u32 32) u96 96) u117 117),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u62 Z1520 62),Z5726,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2253,(R (R Z6746 u52 52) u68 68),Z2253,Z2253⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7258,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z696,(R Z5003 u107 107),Z696,Z696⟩,⟨Z1765,(R Z5956 u68 68),Z1765,Z1765⟩,⟨(R u63 Z2409 63),(R Z6852 u68 68),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3425,(R Z7450 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3754,Z7726,(R u1 Z40 1)⟩,⟨Z1023,Z5454,Z1023,Z1023⟩,⟨Z1960,(R Z6312 u28 28),Z1960,Z1960⟩,⟨Z2643,Z6981,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4202 u32 32) u96 96),Z7808,(R u71 Z330 71)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R (R Z5634 u32 32) u96 96) u117 117),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u121 Z2119 121),Z6640,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7144,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u12 Z559 12),(R Z4554 u107 107),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u1 Z1666 1),(R Z5759 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2292 u76 76) u107 107),(R (R Z6769 u28 28) u68 68),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7279,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5025 u107 107) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1819,(R Z6012 u68 68),Z1819,Z1819⟩,⟨Z2459,(R Z6871 u68 68),Z2459,Z2459⟩,⟨Z3501,Z7480,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3787,(R Z7743 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1078,Z5524,Z1078,Z1078⟩,⟨(R u7 Z1986 7),Z6428,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2662,Z7023,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4371 u32 32) u96 96),Z7843,(R u71 Z363 71)⟩,⟨Z1376,Z5665,Z1376,Z1376⟩,⟨Z2173,(R Z6701 u52 52),Z2173,Z2173⟩,⟨(R u57 Z2945 57),Z7189,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z628,Z4686,Z628,Z628⟩,⟨Z1712,(R (R Z5792 u107 107) u117 117),Z1712,Z1712⟩,⟨Z2339,(R Z6807 u68 68),Z2339,Z2339⟩,⟨(R u63 Z3231 63),Z7332,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u12 Z776 12),(R (R Z5239 u32 32) u96 96),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1849,Z6068,Z1849,Z1849⟩,⟨Z2491,Z6889,Z2491,Z2491⟩,⟨Z3589,(R Z7596 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z267,Z3837,(R Z7760 u28 28),Z267⟩,⟨(R u82 Z1121 82),(R (R Z5592 u32 32) u96 96),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u71 Z2022 71),Z6500,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2731,(R Z7051 u52 52),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4432 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1458,(R Z5698 u117 117),Z1458,Z1458⟩,⟨Z2209,(R Z6727 u68 68),Z2209,Z2209⟩,⟨(R u57 Z3020 57),Z7226,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z657,(R (R Z4980 u32 32) u96 96),Z657,Z657⟩,⟨Z1749,(R Z5833 u117 117),Z1749,Z1749⟩,⟨(R u62 Z2368 62),(R Z6835 u68 68),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3335,(R Z7393 u52 52),Z3335,Z3335⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z5271,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1885,Z6152,Z1885,Z1885⟩,⟨(R u57 Z2515 57),Z6912,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3647,(R Z7630 u52 52),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3661,Z7663,(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R Z5283 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,Z6184,Z1897,Z1897⟩,⟨(R u121 Z2542 121),(R Z6922 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z287,Z3861,(R Z7765 u28 28),Z287⟩,⟨(R u7 Z1137 7),(R (R (R Z5599 u32 32) u96 96) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u56 Z2038 56),Z6516,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R Z2743 u61 61),Z7062,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4439 u32 32) u96 96),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1470 u61 61),Z5710,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2242,(R Z6733 u68 68),Z2242,Z2242⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7245,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z674,(R (R Z4985 u32 32) u96 96),Z674,Z674⟩,⟨Z1754,(R Z5858 u117 117),Z1754,Z1754⟩,⟨(R u126 Z2386 126),(R (R Z6840 u28 28) u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3373,Z7420,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3715,Z7705,(R u65 Z28 65)⟩,⟨Z961,(R (R Z5432 u32 32) u96 96),Z961,Z961⟩,⟨Z1937,Z6260,Z1937,Z1937⟩,⟨(R u82 Z2605 82),Z6965,(R u82 Z2605 82),(R u82 Z2605 82)⟩⟩,⟨⟨(R u71 Z318 71),Z3883,Z7790,(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5619 u32 32) u96 96) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2079 u120 120),Z6588,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7126 u52 52),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4471,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1574 u32 32),(R Z5734 u117 117),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u12 Z2258 12),(R (R Z6754 u28 28) u68 68),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3106,Z7265,Z3106,Z3106⟩⟩,⟨⟨(R Z704 u94 94),(R Z5008 u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1790,(R Z5968 u68 68),Z1790,Z1790⟩,⟨(R u63 Z2420 63),(R Z6857 u68 68),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3437,Z7457,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3761,Z7731,(R u65 Z68 65)⟩,⟨Z1046,(R Z5479 u107 107),Z1046,Z1046⟩,⟨Z1966,Z6329,Z1966,Z1966⟩,⟨Z2648,(R Z6993 u28 28),Z2648,Z2648⟩⟩,⟨⟨(R u7 Z335 7),Z4224,(R Z7815 u52 52),(R u7 Z335 7)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R Z5643 u32 32) u96 96) u117 117),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨Z2151,Z6661,Z2151,Z2151⟩,⟨(R u56 Z2881 56),(R Z7150 u52 52),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R (R Z4607 u107 107) u117 117),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R u1 Z1678 1),Z5768,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2304,(R Z6780 u68 68),Z2304,Z2304⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7288 u52 52),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),Z5036,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1827,(R (R Z6024 u52 52) u68 68),Z1827,Z1827⟩,⟨(R Z2477 u64 64),(R Z6877 u68 68),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3512,(R Z7488 u52 52),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z3806,(R Z7749 u28 28),(R u20 (R u12 Z161 12) 20)⟩,⟨(R Z1099 u18 18),(R Z5551 u107 107),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨(R u7 Z1995 7),Z6448,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2695,Z7033,Z2695,Z2695⟩⟩,⟨⟨Z387,Z4402,(R Z7849 u52 52),Z387⟩,⟨(R Z1388 u89 89),(R Z5674 u107 107),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R Z2185 u122 122),(R Z6714 u68 68),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z2955 121),Z7195,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z637,Z4926,Z637,Z637⟩,⟨Z1729,(R Z5800 u107 107),Z1729,Z1729⟩,⟨Z2347,(R Z6814 u68 68),Z2347,Z2347⟩,⟨(R u126 Z3302 126),Z7340,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z5245 u32 32) u96 96),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1858,Z6092,Z1858,Z1858⟩,⟨Z2499,Z6894,Z2499,Z2499⟩,⟨Z3609,Z7613,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3670,(R Z7688 u28 28),(R u1 Z16 1)⟩,⟨(R u90 (R u82 Z907 82) 90),Z5290,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1908,Z6200,Z1908,Z1908⟩,⟨Z2560,Z6926,Z2560,Z2560⟩⟩,⟨⟨Z292,Z3866,Z7769,Z292⟩,⟨(R u7 Z1145 7),(R (R Z5603 u32 32) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u56 Z2046 56),(R Z6536 u28 28),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u62 Z2777 62),Z7074,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4445 u32 32) u96 96),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1487,Z5715,Z1487,Z1487⟩,⟨(R u12 Z2246 12),(R Z6739 u68 68),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u121 Z3046 121),(R Z7249 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z680,Z4991,Z680,Z680⟩,⟨Z1758,Z5902,Z1758,Z1758⟩,⟨(R u126 Z2393 126),(R (R Z6844 u28 28) u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3380,Z7441,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3721,Z7715,(R u65 Z32 65)⟩,⟨(R Z968 u84 84),(R (R Z5436 u32 32) u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1951,Z6276,Z1951,Z1951⟩,⟨Z2630,Z6973,Z2630,Z2630⟩⟩,⟨⟨(R u71 Z322 71),(R Z3939 u107 107),(R Z7794 u52 52),(R u71 Z322 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R (R Z5625 u32 32) u96 96),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2083,Z6600,Z2083,Z2083⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z7133 u28 28),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u12 Z547 12),Z4486,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5743 u117 117),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2279,(R Z6759 u68 68),Z2279,Z2279⟩,⟨Z3116,Z7269,Z3116,Z3116⟩⟩,⟨⟨(R u7 Z713 7),Z5015,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1797,(R Z5988 u68 68),Z1797,Z1797⟩,⟨(R Z2449 u107 107),(R (R Z6861 u52 52) u68 68),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3445,Z7463,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z88,Z3776,(R Z7735 u28 28),Z88⟩,⟨Z1054,(R (R (R Z5512 u32 32) u96 96) u107 107),Z1054,Z1054⟩,⟨Z1973,Z6348,Z1973,Z1973⟩,⟨Z2655,(R (R Z6999 u28 28) u52 52),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z339 7),Z4316,(R Z7825 u52 52),(R u7 Z339 7)⟩,⟨Z1361,(R Z5654 u107 107),Z1361,Z1361⟩,⟨Z2160,Z6677,Z2160,Z2160⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),Z7158,(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨Z609,(R Z4635 u117 117),Z609,Z609⟩,⟨(R u65 Z1695 65),(R Z5775 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2316 u61 61),(R Z6785 u68 68),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u126 Z3201 126),(R Z7292 u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5222 u32 32) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1836,Z6036,Z1836,Z1836⟩,⟨Z2482,(R (R Z6881 u52 52) u68 68),Z2482,Z2482⟩,⟨Z3524,(R Z7589 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3827,(R Z7753 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,(R Z5562 u117 117),Z1105,Z1105⟩,⟨(R u71 Z2010 71),Z6464,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7043 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4423 u32 32) u96 96),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1393 u89 89),Z5680,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2194,(R Z6719 u68 68),Z2194,Z2194⟩,⟨(R u121 Z2961 121),(R Z7200 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z649,Z4930,Z649,Z649⟩,⟨Z1736,(R (R Z5812 u107 107) u117 117),Z1736,Z1736⟩,⟨(R u62 Z2356 62),(R Z6822 u68 68),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3320,(R Z7356 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5260,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z1868 u68 68),Z6112,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2503,Z6898,Z2503,Z2503⟩,⟨Z3620,Z7617,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3690,(R Z7693 u28 28),(R u65 Z20 65)⟩,⟨(R (R u82 Z913 82) u84 84),(R Z5299 u117 117),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R Z1922 u117 117),Z6216,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2586 u18 18) u52 52),Z6934,(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩⟩,⟨⟨Z296,Z3875,Z7777,Z296⟩,⟨(R u71 Z1158 71),(R (R Z5609 u32 32) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2058,(R Z6553 u28 28),Z2058,Z2058⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7080 u52 52),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4451 u32 32) u96 96),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R Z1498 u89 89) u94 94),(R (R Z5721 u107 107) u117 117),(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩,⟨Z2250,(R Z6743 u68 68),Z2250,Z2250⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7254 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z689,(R Z4998 u117 117),Z689,Z689⟩,⟨Z1762,Z5934,Z1762,Z1762⟩,⟨(R u63 Z2404 63),(R Z6848 u68 68),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3386,(R Z7446 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3737,Z7723,(R u1 Z36 1)⟩,⟨(R (R (R u20 (R Z994 u18 18) 20) u28 28) u52 52),(R (R Z5441 u32 32) u96 96),(R (R (R u20 (R Z994 u18 18) 20) u28 28) u52 52),(R (R (R u20 (R Z994 u18 18) 20) u28 28) u52 52)⟩,⟨Z1955,Z6300,Z1955,Z1955⟩,⟨(R Z2635 u52 52),Z6977,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z327 71),Z4116,Z7800,(R u71 Z327 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5630 u32 32) u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u57 Z2095 57),Z6628,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 Z2839 63),Z7141,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u12 Z553 12),Z4526,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R Z1605 u127 127),(R Z5755 u107 107),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2289 u107 107),(R Z6763 u68 68),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R Z3120 u122 122),Z7275,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u7 Z720 7),(R Z5021 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1816 u107 107),(R Z6000 u68 68),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z6867 u52 52) u68 68),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3458,Z7470,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3783,(R (R Z7739 u28 28) u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1074 u117 117),(R (R Z5516 u32 32) u96 96),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1977,Z6416,Z1977,Z1977⟩,⟨Z2659,Z7016,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z343 7),Z4322,(R Z7830 u52 52),(R u7 Z343 7)⟩,⟨Z1373,(R Z5659 u117 117),Z1373,Z1373⟩,⟨Z2166,Z6688,Z2166,Z2166⟩,⟨(R u57 Z2935 57),Z7167,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z623,(R Z4659 u117 117),Z623,Z623⟩,⟨(R u65 Z1703 65),(R Z5789 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2321 u61 61),(R Z6790 u68 68),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u63 Z3228 63),Z7300,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u12 Z765 12),(R (R Z5236 u32 32) u96 96),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1845,Z6056,Z1845,Z1845⟩,⟨Z2488,Z6885,Z2488,Z2488⟩,⟨Z3534,(R Z7593 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3831,(R (R Z7757 u28 28) u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1112,(R (R (R Z5589 u32 32) u96 96) u107 107),Z1112,Z1112⟩,⟨(R u71 Z2018 71),Z6484,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7047,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4429 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1449,Z5691,Z1449,Z1449⟩,⟨Z2204,(R Z6724 u68 68),Z2204,Z2204⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7223,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z653,(R (R Z4953 u32 32) u96 96),Z653,Z653⟩,⟨Z1743,Z5821,Z1743,Z1743⟩,⟨(R u62 Z2364 62),(R Z6830 u68 68),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3326,Z7378,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z827 1),(R Z5268 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1874,Z6136,Z1874,Z1874⟩,⟨Z2507,Z6905,Z2507,Z2507⟩,⟨Z3642,Z7627,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3708,Z7700,(R u65 Z24 65)⟩,⟨(R u20 Z926 20),(R Z5422 u107 107),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1926,Z6244,Z1926,Z1926⟩,⟨(R u82 Z2596 82),Z6939,(R u82 Z2596 82),(R u82 Z2596 82)⟩⟩,⟨⟨(R u7 Z306 7),Z3879,Z7786,(R u7 Z306 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5613 u32 32) u96 96) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2071,Z6572,Z2071,Z2071⟩,⟨(R u62 Z2792 62),(R Z7105 u52 52),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u12 Z503 12),(R (R (R Z4456 u32 32) u96 96) u117 117),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1521 u26 26) u32 32),(R Z5728 u117 117),(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨Z2254,(R Z6747 u68 68),Z2254,Z2254⟩,⟨Z3102,Z7261,Z3102,Z3102⟩⟩,⟨⟨(R Z699 u94 94),Z5004,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1773,(R Z5957 u68 68),Z1773,Z1773⟩,⟨(R u63 Z2411 63),(R Z6853 u68 68),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3427,(R (R Z7451 u28 28) u52 52),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,Z7727,(R u1 Z42 1)⟩,⟨Z1027,Z5457,Z1027,Z1027⟩,⟨Z1961,Z6316,Z1961,Z1961⟩,⟨Z2644,Z6984,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4203 u32 32) u96 96),Z7809,(R u71 Z331 71)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R Z5636 u32 32) u96 96),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R u121 Z2126 121),Z6641,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7145,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u12 Z561 12),(R Z4590 u107 107),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u1 Z1672 1),Z5761,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6771 u68 68),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7283,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z733 71),Z5029,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1820,(R Z6013 u68 68),Z1820,Z1820⟩,⟨Z2461,(R (R Z6872 u52 52) u68 68),Z2461,Z2461⟩,⟨Z3503,(R Z7481 u52 52),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z3789,(R Z7744 u28 28),(R u20 (R u12 Z155 12) 20)⟩,⟨Z1079,Z5527,Z1079,Z1079⟩,⟨(R u7 Z1987 7),Z6432,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2663,Z7024,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4372 u32 32) u96 96),(R Z7844 u52 52),(R u71 Z364 71)⟩,⟨Z1377,(R Z5668 u117 117),Z1377,Z1377⟩,⟨Z2175,Z6705,Z2175,Z2175⟩,⟨(R u57 Z2946 57),Z7191,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z629,Z4704,Z629,Z629⟩,⟨Z1720,(R Z5794 u107 107),Z1720,Z1720⟩,⟨Z2342,(R (R Z6808 u28 28) u68 68),Z2342,Z2342⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7333 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z782 u32 32),(R (R Z5240 u32 32) u96 96),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1850,Z6072,Z1850,Z1850⟩,⟨Z2493,Z6890,Z2493,Z2493⟩,⟨Z3591,Z7600,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z268,Z3854,(R (R Z7761 u28 28) u52 52),Z268⟩,⟨(R Z1126 u94 94),(R (R Z5593 u32 32) u96 96),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2023 71),Z6504,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2735,Z7056,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4433 u32 32) u96 96) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1459,Z5700,Z1459,Z1459⟩,⟨Z2210,(R Z6728 u68 68),Z2210,Z2210⟩,⟨(R u57 Z3021 57),(R Z7238 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z661,(R (R Z4981 u32 32) u96 96),Z661,Z661⟩,⟨Z1750,(R Z5839 u117 117),Z1750,Z1750⟩,⟨(R u126 Z2377 126),(R Z6836 u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3337,Z7396,Z3337,Z3337⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z5273 u117 117),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1888,Z6160,Z1888,Z1888⟩,⟨(R u57 Z2516 57),Z6914,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3649,(R Z7633 u28 28),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3663,Z7669,(R u1 Z12 1)⟩,⟨(R u90 (R u82 Z895 82) 90),Z5285,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1898,Z6188,Z1898,Z1898⟩,⟨(R u121 Z2547 121),Z6923,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z288,Z3862,(R (R Z7766 u28 28) u52 52),Z288⟩,⟨(R u7 Z1139 7),(R (R Z5600 u32 32) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2041,Z6524,Z2041,Z2041⟩,⟨(R Z2744 u61 61),Z7071,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u12 Z455 12),(R (R Z4440 u32 32) u96 96),(R u12 Z455 12),(R u12 Z455 12)⟩,⟨(R Z1471 u61 61),Z5711,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2243,(R Z6735 u68 68),Z2243,Z2243⟩,⟨(R u57 Z3032 57),(R Z7246 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z675,(R (R Z4986 u32 32) u96 96),Z675,Z675⟩,⟨Z1755,(R Z5864 u117 117),Z1755,Z1755⟩,⟨(R u126 Z2388 126),(R (R Z6841 u28 28) u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3375,(R Z7421 u52 52),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3716,Z7708,(R u65 Z29 65)⟩,⟨(R Z964 u84 84),(R (R Z5433 u32 32) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1945,Z6264,Z1945,Z1945⟩,⟨(R Z2607 u122 122),Z6967,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u71 Z319 71),Z3884,Z7791,(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5620 u32 32) u96 96) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2080 u120 120),Z6592,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z2825,(R Z7128 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4475,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1590,Z5736,Z1590,Z1590⟩,⟨(R u12 Z2260 12),(R Z6755 u68 68),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3107,Z7266,Z3107,Z3107⟩⟩,⟨⟨Z705,Z5010,Z705,Z705⟩,⟨Z1791,(R Z5972 u68 68),Z1791,Z1791⟩,⟨Z2423,(R Z6858 u68 68),Z2423,Z2423⟩,⟨Z3439,Z7458,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3762,(R Z7732 u52 52),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1047,(R (R Z5509 u32 32) u96 96),Z1047,Z1047⟩,⟨Z1969,Z6332,Z1969,Z1969⟩,⟨Z2649,(R Z6994 u28 28),Z2649,Z2649⟩⟩,⟨⟨(R u7 Z336 7),Z4226,(R Z7821 u52 52),(R u7 Z336 7)⟩,⟨Z1341,(R (R Z5645 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2154,Z6664,Z2154,Z2154⟩,⟨(R u56 Z2888 56),Z7153,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z4614 u107 107),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u65 Z1689 65),Z5769,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2306,(R Z6782 u68 68),Z2306,Z2306⟩,⟨(R u126 Z3195 126),Z7289,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z745 71),(R Z5038 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1829,(R Z6028 u68 68),Z1829,Z1829⟩,⟨(R Z2478 u64 64),(R Z6878 u68 68),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3519,(R Z7568 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z194,Z3808,(R Z7750 u28 28),Z194⟩,⟨Z1100,(R Z5552 u107 107),Z1100,Z1100⟩,⟨(R u7 Z1996 7),Z6452,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2700,Z7038,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z389 1),(R Z4408 u117 117),Z7850,(R u1 Z389 1)⟩,⟨(R Z1389 u89 89),(R Z5675 u107 107),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨(R Z2186 u122 122),(R Z6715 u68 68),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z2956 121),Z7197,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z644,Z4927,Z644,Z644⟩,⟨Z1732,(R (R Z5803 u107 107) u117 117),Z1732,Z1732⟩,⟨Z2348,(R Z6815 u68 68),Z2348,Z2348⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),(R Z7341 u52 52),(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z5249 u107 107),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1861,Z6100,Z1861,Z1861⟩,⟨Z2500,Z6895,Z2500,Z2500⟩,⟨Z3610,Z7614,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3671,(R Z7689 u28 28),(R u1 Z17 1)⟩,⟨(R u90 (R u82 Z908 82) 90),Z5293,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1919,Z6204,Z1919,Z1919⟩,⟨(R Z2581 u52 52),Z6928,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨Z293,Z3868,Z7772,Z293⟩,⟨(R u7 Z1146 7),(R (R (R Z5604 u32 32) u96 96) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 Z2047 56),(R Z6544 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u62 Z2780 62),Z7075,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4446 u32 32) u96 96),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R Z1495 u89 89) u94 94),(R Z5717 u107 107),(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨Z2247,(R Z6740 u68 68),Z2247,Z2247⟩,⟨(R u121 Z3048 121),(R Z7250 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z682,(R Z4993 u107 107),Z682,Z682⟩,⟨Z1759,Z5906,Z1759,Z1759⟩,⟨(R u126 Z2394 126),(R (R Z6845 u28 28) u68 68),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3382,(R Z7442 u52 52),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3722,(R Z7716 u52 52),(R u65 Z33 65)⟩,⟨Z969,(R (R Z5437 u32 32) u96 96),Z969,Z969⟩,⟨Z1952,Z6284,Z1952,Z1952⟩,⟨Z2632,Z6974,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4071 u32 32) u96 96),(R Z7796 u52 52),(R u71 Z324 71)⟩,⟨(R u20 Z1194 20),(R (R Z5626 u32 32) u96 96),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u57 Z2086 57),Z6604,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z7134 u28 28),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u12 Z548 12),Z4491,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5748 u117 117),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2280,(R Z6760 u68 68),Z2280,Z2280⟩,⟨Z3117,(R Z7270 u52 52),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z714 7),Z5016,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1813 u107 107),(R (R Z5989 u28 28) u68 68),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6864 u68 68),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3446,Z7464,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3778,(R Z7736 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1070,(R (R Z5513 u32 32) u96 96),Z1070,Z1070⟩,⟨Z1974,Z6404,Z1974,Z1974⟩,⟨Z2656,Z7003,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4318 u32 32) u96 96),Z7827,(R u7 Z340 7)⟩,⟨(R Z1363 u28 28),Z5655,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2162,Z6680,Z2162,Z2162⟩,⟨(R (R u56 Z2902 56) u64 64),Z7159,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨Z615,(R Z4636 u117 117),Z615,Z615⟩,⟨(R u65 Z1698 65),Z5777,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2318 u61 61),(R Z6786 u68 68),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u126 Z3202 126),Z7295,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z751 71),Z5227,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1842 u52 52),Z6040,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2485,(R Z6882 u68 68),Z2485,Z2485⟩,⟨Z3527,(R Z7590 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3828,(R Z7754 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1106,(R Z5577 u117 117),Z1106,Z1106⟩,⟨(R u71 Z2012 71),Z6468,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2715 u84 84) u120 120),Z7044,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4424 u32 32) u96 96),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u90 Z1424 90),(R Z5683 u117 117),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2196,(R Z6720 u68 68),Z2196,Z2196⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u122 122),(R Z7217 u28 28),(R (R u121 (R Z2964 u89 89) 121) u122 122),(R (R u121 (R Z2964 u89 89) 121) u122 122)⟩⟩,⟨⟨Z650,Z4931,Z650,Z650⟩,⟨Z1739,Z5817,Z1739,Z1739⟩,⟨(R u62 Z2358 62),(R Z6826 u68 68),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3321,(R Z7357 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z811,Z5261,Z811,Z811⟩,⟨(R Z1869 u68 68),Z6120,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2504,(R Z6899 u52 52),Z2504,Z2504⟩,⟨Z3632,Z7623,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R Z7694 u28 28),(R u65 Z21 65)⟩,⟨Z917,(R Z5303 u117 117),Z917,Z917⟩,⟨(R Z1923 u117 117),Z6224,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2589,(R Z6936 u28 28),Z2589,Z2589⟩⟩,⟨⟨Z297,Z3876,Z7778,Z297⟩,⟨(R u71 Z1161 71),(R (R Z5610 u32 32) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2061,(R Z6560 u28 28),Z2061,Z2061⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7097 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4452 u32 32) u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u62 Z1509 62),(R Z5723 u107 107),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u12 Z2251 12),(R Z6744 u68 68),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z7255 u28 28) u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z691,Z5000,Z691,Z691⟩,⟨Z1763,Z5942,Z1763,Z1763⟩,⟨(R u63 Z2407 63),(R Z6849 u68 68),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3388,(R Z7448 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3738,Z7724,(R u1 Z37 1)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),Z5443,(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨Z1956,Z6304,Z1956,Z1956⟩,⟨Z2640,Z6978,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z328 71),Z4200,(R Z7801 u52 52),(R u71 Z328 71)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R Z5632 u32 32) u96 96),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R u121 Z2115 121),Z6632,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u63 Z2840 63),Z7142,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u12 Z555 12),Z4527,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1659,(R Z5756 u107 107),Z1659,Z1659⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6764 u68 68),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R Z3121 u122 122),Z7277,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u7 Z722 7),(R Z5022 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1817 u107 107),(R Z6004 u68 68),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2454,(R Z6868 u68 68),Z2454,Z2454⟩,⟨Z3469,Z7471,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3784,(R Z7740 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1075 u117 117),(R (R (R Z5517 u32 32) u96 96) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1981 7),Z6420,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2660,Z7018,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z344 7),Z4330,(R Z7832 u52 52),(R u7 Z344 7)⟩,⟨Z1374,Z5661,Z1374,Z1374⟩,⟨Z2167,(R Z6696 u52 52),Z2167,Z2167⟩,⟨(R u57 Z2939 57),(R Z7168 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z625,Z4666,Z625,Z625⟩,⟨(R u65 Z1704 65),(R Z5790 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2332,(R (R Z6791 u52 52) u68 68),Z2332,Z2332⟩,⟨(R u63 Z3229 63),(R Z7322 u28 28),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z5237 u32 32) u96 96),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1846,Z6057,Z1846,Z1846⟩,⟨Z2489,Z6886,Z2489,Z2489⟩,⟨Z3575,(R Z7594 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3833,(R Z7758 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u82 Z1114 82),(R (R Z5590 u32 32) u96 96),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u71 Z2019 71),(R Z6488 u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2722,Z7048,Z2722,Z2722⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4430 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1450,(R Z5694 u117 117),Z1450,Z1450⟩,⟨Z2206,(R Z6725 u68 68),Z2206,Z2206⟩,⟨Z3018,Z7224,Z3018,Z3018⟩⟩,⟨⟨Z654,(R (R Z4966 u32 32) u96 96),Z654,Z654⟩,⟨Z1744,(R Z5828 u117 117),Z1744,Z1744⟩,⟨(R u62 Z2365 62),(R Z6832 u68 68),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3328,Z7380,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z828 1),Z5269,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1876,Z6144,Z1876,Z1876⟩,⟨(R u57 Z2509 57),Z6909,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3644,(R Z7628 u52 52),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,Z7701,(R u65 Z25 65)⟩,⟨Z943,Z5423,Z943,Z943⟩,⟨Z1927,Z6248,Z1927,Z1927⟩,⟨Z2598,Z6940,Z2598,Z2598⟩⟩,⟨⟨(R u7 Z308 7),Z3880,Z7787,(R u7 Z308 7)⟩,⟨(R u71 Z1169 71),(R (R Z5615 u32 32) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2074,Z6576,Z2074,Z2074⟩,⟨(R u126 Z2815 126),(R Z7118 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z506,(R (R Z4462 u32 32) u96 96),Z506,Z506⟩,⟨Z1553,Z5730,Z1553,Z1553⟩,⟨(R u12 Z2255 12),(R Z6749 u68 68),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3103,Z7262,Z3103,Z3103⟩⟩,⟨⟨(R Z701 u94 94),Z5005,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1779,(R Z5960 u68 68),Z1779,Z1779⟩,⟨(R u63 Z2413 63),(R (R Z6854 u52 52) u68 68),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3428,(R Z7452 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,(R Z7728 u52 52),(R u1 Z44 1)⟩,⟨Z1032,Z5466,Z1032,Z1032⟩,⟨Z1962,Z6320,Z1962,Z1962⟩,⟨Z2645,Z6985,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4204 u32 32) u96 96),(R Z7810 u52 52),(R u71 Z332 71)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R Z5638 u32 32) u96 96),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R u121 Z2128 121),Z6644,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7146,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u12 Z564 12),(R Z4594 u107 107),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u1 Z1674 1),Z5762,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2294 u76 76),(R Z6773 u68 68),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u62 Z3191 62),Z7284,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z736 71),Z5030,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1822,(R Z6016 u68 68),Z1822,Z1822⟩,⟨Z2463,(R Z6874 u68 68),Z2463,Z2463⟩,⟨Z3505,Z7483,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3801,(R (R Z7746 u28 28) u52 52),(R u20 Z157 20)⟩,⟨Z1080,(R Z5528 u117 117),Z1080,Z1080⟩,⟨(R u7 Z1990 7),Z6436,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2664,(R Z7025 u52 52),Z2664,Z2664⟩⟩,⟨⟨(R u71 Z368 71),Z4380,Z7845,(R u71 Z368 71)⟩,⟨Z1384,Z5670,Z1384,Z1384⟩,⟨Z2177,Z6708,Z2177,Z2177⟩,⟨(R u57 Z2947 57),(R Z7192 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z631,(R Z4716 u117 117),Z631,Z631⟩,⟨Z1723,(R Z5796 u107 107),Z1723,Z1723⟩,⟨Z2344,(R Z6810 u68 68),Z2344,Z2344⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7334,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z788,(R (R Z5241 u32 32) u96 96),Z788,Z788⟩,⟨Z1852,Z6076,Z1852,Z1852⟩,⟨Z2495,(R Z6891 u28 28),Z2495,Z2495⟩,⟨Z3594,(R Z7603 u52 52),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z269,Z3858,(R Z7762 u28 28),Z269⟩,⟨Z1129,(R (R (R Z5594 u32 32) u96 96) u117 117),Z1129,Z1129⟩,⟨Z2024,Z6508,Z2024,Z2024⟩,⟨Z2738,Z7059,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4434 u32 32) u96 96) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1461,(R Z5703 u117 117),Z1461,Z1461⟩,⟨Z2212,(R (R Z6729 u52 52) u68 68),Z2212,Z2212⟩,⟨(R u57 Z3022 57),Z7241,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z663,(R (R (R Z4982 u32 32) u96 96) u107 107),Z663,Z663⟩,⟨Z1751,(R Z5843 u117 117),Z1751,Z1751⟩,⟨(R u126 Z2380 126),(R (R Z6837 u52 52) u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3339,(R Z7413 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R Z5277 u107 107),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1893,Z6168,Z1893,Z1893⟩,⟨(R u57 Z2518 57),Z6919,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3651,(R Z7648 u28 28),Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41664 ok41664)
