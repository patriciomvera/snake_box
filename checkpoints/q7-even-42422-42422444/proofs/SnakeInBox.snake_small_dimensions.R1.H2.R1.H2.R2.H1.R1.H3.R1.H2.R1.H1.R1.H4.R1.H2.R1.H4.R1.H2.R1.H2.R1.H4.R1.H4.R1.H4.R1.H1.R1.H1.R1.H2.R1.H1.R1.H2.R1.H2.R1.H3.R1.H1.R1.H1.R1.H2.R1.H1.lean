import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s35515 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359091) (lf 882806693175001126) (lf 57349)) (node (lf 15235113123) (lf 918820090991296540) (lf 15235113123) (lf 15235113123)) (node (lf 114912724082885) (lf 8412724216084984234060) (lf 114912724082885) (lf 114912724082885)) (node (lf 892973) (lf 114361021104136) (lf 892973) (lf 892973))) (node (node (lf 1663115) (lf 94561892663307) (lf 936856486981271620) (lf 1663115)) (node (lf 7449468967) (lf 1116987273641410604) (lf 7449468967) (lf 7449468967)) (node (lf 1794259) (lf 1130494775330652172) (lf 1794259) (lf 1794259)) (node (lf 16577781943) (lf 7674539165976971395084) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 1117009263874179083) (lf 12013756563) (lf 12013756563)) (node (lf 4094009373) (lf 8043735279319965663286) (lf 4094009373) (lf 4094009373)) (node (lf 6510321755) (lf 1130525563267301412) (lf 6510321755) (lf 6510321755)) (node (lf 3195157) (lf 792724803814735892) (lf 3195157) (lf 3195157))) (node (node (lf 51129237020685) (lf 7114014744) (lf 51129237020685) (lf 51129237020685)) (node (lf 98531217785703672605851654) (lf 1035937872303685696) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 1130525565817438282) (lf 1876069) (lf 1876069)) (node (lf 3211591) (lf 936853186433122330) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335429) (lf 3441021) (lf 1071984265803972646) (lf 1335429)) (node (lf 6912663591) (lf 1116978477548437532) (lf 6912663591) (lf 6912663591)) (node (lf 8117504253868195217548) (lf 8486511196778003169364) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 61030076833871) (lf 15570812936) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 139275) (lf 112155286781963) (lf 107764890927172) (lf 139275)) (node (lf 11879694480) (lf 8412634126500250615852) (lf 11879694480) (lf 11879694480)) (node (lf 120960574963860) (lf 1130534358286712852) (lf 120960574963860) (lf 120960574963860)) (node (lf 2056411) (lf 765688908372852748) (lf 2056411) (lf 2056411))) (node (node (lf 954848892909928580) (lf 1117018059967332363) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 6644359235) (lf 9150611981338590085174) (lf 6644359235) (lf 6644359235)) (node (lf 15101304989) (lf 138001461362730) (lf 15101304989) (lf 15101304989)) (node (lf 3277083) (lf 882786896731209748) (lf 3277083) (lf 3277083))) (node (node (lf 990878240020267148) (lf 1035937872303685656) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 48933166964745) (lf 1008926169741606976) (lf 48933166964745) (lf 48933166964745)) (node (lf 1062977070777794724) (lf 675621309442588680) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3244369) (lf 7453250305681208459296) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630585349) (lf 100059182202891) (lf 15570763952) (lf 4630585349)) (node (lf 90067113590792198824411146) (lf 8265096193911231774748) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448523) (lf 1035947768177016922) (lf 14027448523) (lf 14027448523)) (node (lf 958515) (lf 1071971067906097160) (lf 958515) (lf 958515))) (node (node (lf 1695883) (lf 119852807749643) (lf 999906875724726340) (lf 1695883)) (node (lf 12349374612) (lf 1026915280154820652) (lf 12349374612) (lf 12349374612)) (node (lf 1108007568218308758) (lf 1130491477735243802) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 25636487262) (lf 7453376395475658784780) (lf 25636487262) (lf 25636487262))) (node (node (lf 18143619751945) (lf 1035913683047514136) (lf 18143619751945) (lf 18143619751945)) (node (lf 46734412161093) (lf 1117002666804314170) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690051105) (lf 138002669371472) (lf 53332690051105) (lf 53332690051105)) (node (lf 3424553) (lf 792724803948953622) (lf 3424553) (lf 3424553))) (node (node (lf 12819095703) (lf 1008926169741606936) (lf 12819095703) (lf 12819095703)) (node (lf 50032947060803) (lf 8265060189303468556360) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407143297191) (lf 882787994900283400) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539291) (lf 7674737335355692335136) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1237127) (lf 136348502523928) (lf 127556906254410) (lf 1237127)) (node (lf 130304007577771) (lf 9150611967044938924060) (lf 130304007577771) (lf 130304007577771)) (node (lf 123709085573325) (lf 137999044263944) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859763) (lf 7674512144379207122956) (lf 1859763) (lf 1859763))) (node (node (lf 11879456909) (lf 1035937874786959432) (lf 1044957173300052048) (lf 11879456909)) (node (lf 9076653869361651925142) (lf 1026920777310011446) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52233044189259) (lf 138001058627616) (lf 52233044189259) (lf 52233044189259)) (node (lf 3211529) (lf 855768601528057876) (lf 3211529) (lf 3211529))) (node (node (lf 85232590957989897410068490) (lf 918834384642424856) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125908377215173) (lf 119853881704506) (lf 125908377215173) (lf 125908377215173)) (node (lf 1013431976714698912) (lf 138002669486160) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3391803) (lf 7231844337501482516506) (lf 3391803) (lf 3391803))) (node (node (lf 1008894837821505680) (lf 7822194192156302082076) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1679437) (lf 9150593976835685220424) (lf 1679437) (lf 1679437)) (node (lf 136355080093896) (lf 127554354970632) (lf 136355080093896) (lf 136355080093896)) (node (lf 3359079) (lf 936853187104210980) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548869) (lf 3375481) (lf 101166210547750) (lf 548869)) (node (lf 10773348923200854310916) (lf 1026906483658801180) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 121509793849541) (lf 8486529206778466173004) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906676941) (lf 12752191496) (lf 15906676941) (lf 15906676941))) (node (node (lf 81000833945388945089052676) (lf 954857684640038923) (lf 108863999901766) (lf 81000833945388945089052676)) (node (lf 16040468655) (lf 981879282807078956) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 138001461116940) (lf 14698569875) (lf 14698569875)) (node (lf 206716307161204) (lf 7305631306099873546252) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 46731190542357) (lf 119856096428122) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819218590) (lf 954863183674900534) (lf 12819218590) (lf 12819218590)) (node (lf 6510321749) (lf 101166210785318) (lf 6510321749) (lf 6510321749)) (node (lf 3162391) (lf 7453250299084138692628) (lf 3162391) (lf 3162391))) (node (node (lf 85837127663780156267462668) (lf 116553870213144) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13490512067) (lf 981896874993221696) (lf 13490512067) (lf 13490512067)) (node (lf 13134604257418382180388) (lf 138004280361054) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3342663) (lf 891797394520850458) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597575) (lf 3359103) (lf 909831589742592042) (lf 1597575)) (node (lf 127005875364007) (lf 8265042150715703230492) (lf 127005875364007) (lf 127005875364007)) (node (lf 8707854109071898083468) (lf 1026937270387376212) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040902830) (lf 936856480001851400) (lf 16040902830) (lf 16040902830))) (node (node (lf 253963) (lf 126450682773515) (lf 114361960693840) (lf 253963)) (node (lf 1466531) (lf 8043735273822407524396) (lf 1466531) (lf 1466531)) (node (lf 14967005383) (lf 1130494776001740822) (lf 14967005383) (lf 14967005383)) (node (lf 1711431637323710524) (lf 891809492638416908) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 10256632912558071889926) (lf 1117019160754192486) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 13624713411) (lf 112155286831162) (lf 13624713411) (lf 13624713411)) (node (lf 8265136760400524181660) (lf 1130517867088445482) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3473693) (lf 8191246162823429537812) (lf 3473693) (lf 3473693))) (node (node (lf 2214846487) (lf 981896874993221656) (lf 2214846487) (lf 2214846487)) (node (lf 48933703852041) (lf 1117012562409111616) (lf 48933703852041) (lf 48933703852041)) (node (lf 13208400242012121219142) (lf 96766955520008) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490133) (lf 104465953980448) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630683653) (lf 109960491499544) (lf 114361961414736) (lf 4630683653)) (node (lf 96218878664867) (lf 9150539909450900865052) (lf 96218878664867) (lf 96218878664867)) (node (lf 13893198023) (lf 1026943867457142880) (lf 13893198023) (lf 13893198023)) (node (lf 811091) (lf 5534689831825006821388) (lf 811091) (lf 811091))) (node (node (lf 1433759) (lf 125351036977163) (lf 936857580050448454) (lf 1433759)) (node (lf 101717107957911) (lf 1116987273641803820) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426865737) (lf 138000521707546) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195139) (lf 127552744783884) (lf 3195139) (lf 3195139))) (node (node (lf 10330573015638421454868) (lf 94561892663320) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 55531042021381) (lf 1035940071326974010) (lf 55531042021381) (lf 55531042021381)) (node (lf 53332555800609) (lf 138004682637422) (lf 53332555800609) (lf 53332555800609)) (node (lf 3195179) (lf 96767090294806) (lf 3195179) (lf 3195179))) (node (node (lf 1318945) (lf 1026943867054456856) (lf 1318945) (lf 1318945)) (node (lf 99740291179273090748661770) (lf 9150503904843137646664) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8781695141208057757862) (lf 720660604922314760) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3318163) (lf 127554086961184) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1677860873) (lf 819740897712504843) (lf 15570698328) (lf 1677860873)) (node (lf 97318390243469) (lf 7379517379178834346028) (lf 97318390243469) (lf 97318390243469)) (node (lf 8265082710607389065360) (lf 16845832200) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 958565) (lf 8781316788803793485836) (lf 958565) (lf 958565))) (node (node (lf 14027202705) (lf 1117002668079775816) (lf 14027202705) (lf 14027202705)) (node (lf 16644513974) (lf 7527172402059630149686) (lf 16644513974) (lf 16644513974)) (node (lf 12765570287955624935450) (lf 1130512368859136032) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3178765) (lf 7674539170375017906196) (lf 3178765) (lf 3178765))) (node (node (lf 8043492070650799079562) (lf 1026920777309929496) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 117111747289221) (lf 123152416636986) (lf 117111747289221) (lf 117111747289221)) (node (lf 1153045214430625952) (lf 16846225598) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3375425) (lf 828753601236353050) (lf 3375425) (lf 3375425))) (node (node (lf 123156108116112) (lf 774704904928591900) (lf 123156108116112) (lf 123156108116112)) (node (lf 44535388921869) (lf 1117002666804592712) (lf 44535388921869) (lf 44535388921869)) (node (lf 13355938164705535475786) (lf 882796790993436680) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3391851) (lf 936838888352776228) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548875) (lf 3473785) (lf 936853187238428710) (lf 548875)) (node (lf 11611185285) (lf 900805692213428252) (lf 11611185285) (lf 11611185285)) (node (lf 121510062301381) (lf 9150621000632472748108) (lf 121510062301381) (lf 121510062301381)) (node (lf 1957999) (lf 12348751880) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049477) (lf 94567328989228) (lf 1071967774337515594) (lf 95118293049477)) (node (lf 12819226791) (lf 94565114052652) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726248130400632900) (lf 1130517865075179532) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303956299961) (lf 828753600296828940) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10182981046451145187332) (lf 1035951068658057312) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 175926223011872) (lf 981884781439172662) (lf 175926223011872) (lf 175926223011872)) (node (lf 6241820701) (lf 1130512369261789222) (lf 6241820701) (lf 6241820701)) (node (lf 3293463) (lf 104465953882132) (lf 3293463) (lf 3293463))) (node (node (lf 86322065875085) (lf 126450682822680) (lf 86322065875085) (lf 86322065875085)) (node (lf 15503843527) (lf 112157300195392) (lf 15503843527) (lf 15503843527)) (node (lf 130307766132933) (lf 693631310173929480) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260747) (lf 855774099891585056) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1335443) (lf 3473791) (lf 909820589123387434) (lf 1335443)) (node (lf 1035927981531652230) (lf 7822338307344378200092) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6376005711) (lf 1117009263874359380) (lf 6376005711) (lf 6376005711)) (node (lf 202317522370640) (lf 1071964470836232200) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 81605370723245044590002182) (lf 136348770959418) (lf 127558248546398) (lf 81605370723245044590002182)) (node (lf 12416606373) (lf 9150539918246993887276) (lf 12416606373) (lf 12416606373)) (node (lf 14966907031) (lf 138001461198870) (lf 14966907031) (lf 14966907031)) (node (lf 2105581) (lf 909828289194442764) (lf 2105581) (lf 2105581))) (node (node (lf 12282224791) (lf 819740897712504856) (lf 12282224791) (lf 12282224791)) (node (lf 14161600707) (lf 125351036977210) (lf 14161600707) (lf 14161600707)) (node (lf 12913153249393756454942) (lf 12349472885) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211553) (lf 792721505414021142) (lf 3211553) (lf 3211553))) (node (node (lf 6375596055) (lf 112157300195352) (lf 6375596055) (lf 6375596055)) (node (lf 128107132035271) (lf 1117015860944044096) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108608643239) (lf 936830091722391560) (lf 128108608643239) (lf 128108608643239)) (node (lf 3227993) (lf 1071957877122252832) (lf 3227993) (lf 3227993)))) (node (node (node (lf 13221601413) (lf 123154362794008) (lf 130854635831406) (lf 13221601413)) (node (lf 95668988559498) (lf 981870487788011548) (lf 95668988559498) (lf 95668988559498)) (node (lf 16040714439) (lf 9150621013826612281444) (lf 16040714439) (lf 16040714439)) (node (lf 2056439) (lf 6124985642184786214924) (lf 2056439) (lf 2056439))) (node (node (lf 1187857) (lf 9329000512) (lf 127556637098054) (lf 1187857)) (node (lf 101717107859607) (lf 1008906378532044854) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287234073) (lf 1130512368456482842) (lf 53332287234073) (lf 53332287234073)) (node (lf 3318163) (lf 6124994653782087483412) (lf 3318163) (lf 3318163))) (node (node (lf 50029859676187) (lf 981879282806915096) (lf 50029859676187) (lf 50029859676187)) (node (lf 112713432342723) (lf 1008922871206674490) (lf 112713432342723) (lf 112713432342723)) (node (lf 12986944727638820388896) (lf 138002266783818) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3391789) (lf 999900282413105174) (lf 3391789) (lf 3391789))) (node (node (lf 53330676293661) (lf 1035953265466703896) (lf 53330676293661) (lf 53330676293661)) (node (lf 120410416455883) (lf 8486457146985404858440) (lf 120410416455883) (lf 120410416455883)) (node (lf 136904835916005) (lf 882790193923571720) (lf 136904835916005) (lf 136904835916005)) (node (lf 3514795) (lf 101166882258980) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1138699) (lf 981870486713761803) (lf 111063426596938) (lf 1138699)) (node (lf 792728653582860428) (lf 9150404810258172526636) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1008921229187940496) (lf 138002668584968) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8121147447) (lf 675616915825278988) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812127763) (lf 112157300195339) (lf 1812127763) (lf 1812127763)) (node (lf 1414163272303001626) (lf 8412616117599299239990) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 122610245066907) (lf 1130525562998865952) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293453) (lf 7231844334202947633172) (lf 3293453) (lf 3293453))) (node (node (lf 1286173) (lf 4295442456) (lf 1286173) (lf 1286173)) (node (lf 7822338331541218279556) (lf 126450951569466) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778806339) (lf 1130534361507938372) (lf 6778806339) (lf 6778806339)) (node (lf 3506497) (lf 7231889373497756303386) (lf 3506497) (lf 3506497))) (node (node (lf 11208532131) (lf 7822239228152575868956) (lf 11208532131) (lf 11208532131)) (node (lf 51132727140421) (lf 8486457149184428113996) (lf 51132727140421) (lf 51132727140421)) (node (lf 13355938164155175485482) (lf 1071947978161569800) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3539307) (lf 828755801064947750) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 1044946175365038118) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 1008892084880932892) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130306155323533) (lf 8486484175180238897236) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449927727) (lf 111063425695752) (lf 7449927727) (lf 7449927727))) (node (node (lf 6346382602072256233604) (lf 100059853537291) (lf 130854232637528) (lf 6346382602072256233604)) (node (lf 97318457409680) (lf 8486403088396713525292) (lf 97318457409680) (lf 97318457409680)) (node (lf 102762974726248130400518164) (lf 1130491477332590612) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1153058410315186360) (lf 1044926382410612748) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10537312389) (lf 1117015860944044043) (lf 10537312389) (lf 10537312389)) (node (lf 1597507) (lf 1008906379203444790) (lf 1597507) (lf 1597507)) (node (lf 14832853197) (lf 1130525563401519142) (lf 14832853197) (lf 14832853197)) (node (lf 3522841) (lf 104463537471508) (lf 3522841) (lf 3522841))) (node (node (lf 121506572181645) (lf 954873077803057176) (lf 121506572181645) (lf 121506572181645)) (node (lf 48933166964805) (lf 1026937269984591936) (lf 48933166964805) (lf 48933166964805)) (node (lf 1062977070778040516) (lf 104462999977992) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3457357) (lf 828753601639006240) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1089541) (lf 85771235328024) (lf 108864000622662) (lf 1089541)) (node (lf 19864535048) (lf 8486421093999130017820) (lf 19864535048) (lf 19864535048)) (node (lf 7449731147) (lf 9150593986731289870426) (lf 7449731147) (lf 7449731147)) (node (lf 24696946768) (lf 111056580591624) (lf 24696946768) (lf 24696946768))) (node (node (lf 1433745) (lf 112155286831115) (lf 8191246189211708604484) (lf 1433745)) (node (lf 12349489316) (lf 981879283881033772) (lf 12349489316) (lf 12349489316)) (node (lf 122059885166742) (lf 1130517865746268182) (lf 122059885166742) (lf 122059885166742)) (node (lf 7986864223) (lf 104463000600588) (lf 7986864223) (lf 7986864223))) (node (node (lf 48929945346069) (lf 954848888546885656) (lf 48929945346069) (lf 48929945346069)) (node (lf 8338874188302428700867) (lf 1008916274136809530) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14967070879) (lf 138001864065092) (lf 14967070879) (lf 14967070879)) (node (lf 3309861) (lf 720658409657204758) (lf 3309861) (lf 3309861))) (node (node (lf 14966595743) (lf 1026937269984591896) (lf 14966595743) (lf 14966595743)) (node (lf 127557309112518) (lf 126450951569472) (lf 127557309112518) (lf 127557309112518)) (node (lf 128108608413863) (lf 747680004065902600) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391835) (lf 104464342777888) (lf 3391835) (lf 3391835)))) (node (node (node (lf 73735) (lf 125353654517784) (lf 936857585956028486) (lf 73735)) (node (lf 11068532865973856059404) (lf 1008892085552283676) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 5436448841) (lf 137999045009434) (lf 5436448841) (lf 5436448841)) (node (lf 2056419) (lf 855765302456254476) (lf 2056419) (lf 2056419))) (node (node (lf 2214731785) (lf 918844280247222283) (lf 1071967769371279434) (lf 2214731785)) (node (lf 105015642841239) (lf 918834384642506806) (lf 105015642841239) (lf 105015642841239)) (node (lf 12691900403601361141784) (lf 1130494776672829472) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3514795) (lf 7305586274501646270484) (lf 3514795) (lf 3514795))) (node (node (lf 50031738740763) (lf 1116987273641295896) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907840311491) (lf 1117009263874179130) (lf 125907840311491) (lf 125907840311491)) (node (lf 141302345490593) (lf 138001864179780) (lf 141302345490593) (lf 141302345490593)) (node (lf 3359031) (lf 882787996242837526) (lf 3359031) (lf 3359031))) (node (node (lf 87046201075363972919787536) (lf 136347495776280) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 927853687049044106) (lf 981894677043822664) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1117020816129425608) (lf 104464342319112) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3424613) (lf 96768029818916) (lf 3424613) (lf 3424613)))) (node (node (node (lf 614411) (lf 85769020735499) (lf 15570813112) (lf 614411)) (node (lf 1062946280693858444) (lf 954857684640153644) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1745107) (lf 1130484879725854732) (lf 1745107) (lf 1745107)) (node (lf 16712130791) (lf 855768600991186956) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161191059) (lf 981901276328181844) (lf 14161191059) (lf 14161191059)) (node (lf 4094124077) (lf 8043699250522946633782) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956933029675162) (lf 138001461313572) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244303) (lf 1044923084412551188) (lf 3244303) (lf 3244303))) (node (node (lf 15944730714125) (lf 119852807700504) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412670172896167501956) (lf 954873077803057216) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15369789603) (lf 138004280164422) (lf 15369789603) (lf 15369789603)) (node (lf 3195205) (lf 891809493577941018) (lf 3195205) (lf 3195205))) (node (node (lf 11476983971) (lf 8486322014807327686684) (lf 11476983971) (lf 11476983971)) (node (lf 100344827939109294114947140) (lf 8412697194487219961932) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742797) (lf 12752125960) (lf 7315742797) (lf 7315742797)) (node (lf 3441009) (lf 96768164036646) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 90117) (lf 3506547) (lf 891813892429758502) (lf 90117)) (node (lf 8338730055520019054755) (lf 954848888547131420) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 121510062301387) (lf 8486511192379956658252) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315693645) (lf 11811880968) (lf 7315693645) (lf 7315693645))) (node (node (lf 1155085) (lf 94562295316491) (lf 107764488273988) (lf 1155085)) (node (lf 11879702699) (lf 900814488306450476) (lf 11879702699) (lf 11879702699)) (node (lf 1728707) (lf 1130496974353940492) (lf 1728707) (lf 1728707)) (node (lf 2023607) (lf 693631314334793740) (lf 2023607) (lf 2023607))) (node (node (lf 14161240211) (lf 1008926169741606923) (lf 14161240211) (lf 14161240211)) (node (lf 105015575691422) (lf 8265096208204882935862) (lf 105015575691422) (lf 105015575691422)) (node (lf 6241869909) (lf 1130534359360454692) (lf 6241869909) (lf 6241869909)) (node (lf 3227925) (lf 828753600833699860) (lf 3227925) (lf 3227925))) (node (node (lf 85835946946058649289785356) (lf 136347495383064) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12027736542807803314182) (lf 109958276907072) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13134604257418382426180) (lf 1130534361910591562) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3227975) (lf 104463940124698) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597573) (lf 3473789) (lf 101166882308138) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 7527172387765978988572) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707800064226900869260) (lf 1008922871877861460) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449960527) (lf 130854635290632) (lf 7449960527) (lf 7449960527))) (node (node (lf 253969) (lf 119852807700491) (lf 936857586895552582) (lf 253969)) (node (lf 11879678096) (lf 8486421102795223040044) (lf 11879678096) (lf 11879678096)) (node (lf 117112082825364) (lf 1130488178931875862) (lf 117112082825364) (lf 117112082825364)) (node (lf 893021) (lf 8191120057635816423436) (lf 893021) (lf 893021))) (node (node (lf 1237015) (lf 1117018061242564708) (lf 1237015) (lf 1237015)) (node (lf 5570650179) (lf 1035927976967716918) (lf 5570650179) (lf 5570650179)) (node (lf 14832804045) (lf 1130511270018580522) (lf 14832804045) (lf 14832804045)) (node (lf 3375389) (lf 8191237155624174780436) (lf 3375389) (lf 3375389))) (node (node (lf 990879889489035404) (lf 109958276907032) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 48933703852101) (lf 1026940568519524416) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892455) (lf 693635708220506120) (lf 1892455) (lf 1892455)) (node (lf 3342673) (lf 104465417109536) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1409392645) (lf 9328607256) (lf 130854233178222) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 8412670146501176623132) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448519) (lf 9150621008329054142554) (lf 14027448519) (lf 14027448519)) (node (lf 974947) (lf 15569977352) (lf 974947) (lf 974947))) (node (node (lf 1302663) (lf 119856096297024) (lf 127556502880324) (lf 1302663)) (node (lf 1499191) (lf 9150611975841031946284) (lf 1499191) (lf 1499191)) (node (lf 53332287332425) (lf 1130493676758532122) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249018081) (lf 891789697939456012) (lf 17249018081) (lf 17249018081))) (node (node (lf 48930482233365) (lf 85769020735512) (lf 48930482233365) (lf 48930482233365)) (node (lf 55530505183301) (lf 954875276826345530) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332690018385) (lf 138003608895582) (lf 53332690018385) (lf 53332690018385)) (node (lf 3457321) (lf 828753600967917590) (lf 3457321) (lf 3457321))) (node (node (lf 14966579351) (lf 1026940568519524376) (lf 14966579351) (lf 14966579351)) (node (lf 58829979623499) (lf 8412634141893413404744) (lf 58829979623499) (lf 58829979623499)) (node (lf 135805189808295) (lf 936831191234035720) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211615) (lf 891800693055733792) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1368199) (lf 136347495104523) (lf 114361021169744) (lf 1368199)) (node (lf 95119232770189) (lf 1035913683316555804) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085556937) (lf 137999446966280) (lf 123709085556937) (lf 123709085556937)) (node (lf 1728691) (lf 666609716570521612) (lf 1728691) (lf 1728691))) (node (node (lf 14026940557) (lf 109958276907019) (lf 1071984268622544976) (lf 14026940557)) (node (lf 9076626847213796245654) (lf 1035927976698970166) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909840411) (lf 104464343015456) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227913) (lf 7231817312605183361044) (lf 3227913) (lf 3227913))) (node (node (lf 120407194837147) (lf 954863182198259736) (lf 120407194837147) (lf 120407194837147)) (node (lf 117111478853765) (lf 1117012562409111610) (lf 117111478853765) (lf 117111478853765)) (node (lf 1153045214564941984) (lf 16845881432) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3473723) (lf 7305631313796454940698) (lf 3473723) (lf 3473723))) (node (node (lf 123156108132508) (lf 8043555121041219354652) (lf 123156108132508) (lf 123156108132508)) (node (lf 44535388921925) (lf 1026930673317609544) (lf 44535388921925) (lf 44535388921925)) (node (lf 136355080077512) (lf 96768163627016) (lf 136355080077512) (lf 136355080077512)) (node (lf 3424615) (lf 127556100849700) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 548871) (lf 3408249) (lf 999900283486847014) (lf 548871)) (node (lf 11611185315) (lf 1035913683047759900) (lf 11611185315) (lf 11611185315)) (node (lf 130305886871749) (lf 1026932872340865100) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906676909) (lf 107764488110088) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000834017446539126980612) (lf 981879282806915083) (lf 127556637884486) (lf 81000834017446539126980612)) (node (lf 11745452199) (lf 1008900880973955116) (lf 11745452199) (lf 11745452199)) (node (lf 1744981) (lf 1130511268005314572) (lf 1744981) (lf 1744981)) (node (lf 1693419988264583256) (lf 7453205258689818394636) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10182728842672787832836) (lf 1117012563415990362) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 105015575691422) (lf 8265123229802647207990) (lf 105015575691422) (lf 105015575691422)) (node (lf 6510321741) (lf 138001058676774) (lf 6510321741) (lf 6510321741)) (node (lf 3211543) (lf 104465417011220) (lf 3211543) (lf 3211543))) (node (node (lf 85837127663781805736230924) (lf 119852807749656) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 13893181639) (lf 1008918473160097856) (lf 13893181639) (lf 13893181639)) (node (lf 128108474425541) (lf 1130534363252768862) (lf 128108474425541) (lf 128108474425541)) (node (lf 3490121) (lf 909811793030365210) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1204363) (lf 3383707) (lf 104465013866538) (lf 1204363)) (node (lf 819750800901554310) (lf 8486403079600620503068) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1695823) (lf 9150611997831264501844) (lf 1695823) (lf 1695823)) (node (lf 16040706222) (lf 107758045659144) (lf 16040706222) (lf 16040706222))) (node (node (lf 647179) (lf 7114014731) (lf 127557309022288) (lf 647179)) (node (lf 1466515) (lf 8265096202707324796972) (lf 1466515) (lf 1466515)) (node (lf 14967005335) (lf 1130496975025029142) (lf 14967005335) (lf 14967005335)) (node (lf 2105595) (lf 909823891147931660) (lf 2105595) (lf 2105595))) (node (node (lf 10256632915856673923078) (lf 136347495776267) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 14161584323) (lf 116553870213178) (lf 14161584323) (lf 14161584323)) (node (lf 1826911) (lf 1130525563669954602) (lf 1826911) (lf 1826911)) (node (lf 3490077) (lf 1044949472692011028) (lf 3490077) (lf 3490077))) (node (node (lf 6375612447) (lf 1008918473160097816) (lf 6375612447) (lf 6375612447)) (node (lf 12101460473106039078920) (lf 1026943867054456896) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 13208400242012121219110) (lf 101165002031112) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3539285) (lf 936849888300892192) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630814725) (lf 116557292929048) (lf 12752126040) (lf 4630814725)) (node (lf 783720904639398026) (lf 8265123215508996046876) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972619) (lf 9150612004428334268512) (lf 14966972619) (lf 14966972619)) (node (lf 811059) (lf 5682263784414951669772) (lf 811059) (lf 811059))) (node (node (lf 1695903) (lf 126452897726528) (lf 8191291226307494019142) (lf 1695903)) (node (lf 105015777091751) (lf 900819985864540214) (lf 105015777091751) (lf 105015777091751)) (node (lf 48933972287513) (lf 138001058578458) (lf 48933972287513) (lf 48933972287513)) (node (lf 3219847) (lf 1071933684510818316) (lf 3219847) (lf 3219847))) (node (node (lf 10330573015638421438472) (lf 94562295316504) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 97926090784102505085681668) (lf 112157300195386) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332287299617) (lf 12752191605) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244331) (lf 127555161210902) (lf 3244331) (lf 3244331))) (node (node (lf 35736342749209) (lf 1035951066443415576) (lf 35736342749209) (lf 35736342749209)) (node (lf 99740291233317385855918090) (lf 8043735289215570313288) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9076843046387410583718) (lf 765696601867108360) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3375457) (lf 1044957170078826528) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4899086345) (lf 85765799510027) (lf 130857454403694) (lf 4899086345)) (node (lf 130304007577765) (lf 7822239236948668891180) (lf 130304007577765) (lf 130304007577765)) (node (lf 941365585509941392) (lf 16845881352) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 958549) (lf 5682272791614206427148) (lf 958549) (lf 958549))) (node (node (lf 1204243) (lf 954875280517398604) (lf 1204243) (lf 1204243)) (node (lf 33539064422427) (lf 7822320307239519846454) (lf 33539064422427) (lf 33539064422427)) (node (lf 12765561280206010400794) (lf 1130514567882424352) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3195149) (lf 693635712381304852) (lf 3195149) (lf 3195149))) (node (node (lf 981871590655615114) (lf 1035927976698888216) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 125907840311429) (lf 1117015860944044090) (lf 125907840311429) (lf 125907840311429)) (node (lf 1859683) (lf 138004682752110) (lf 1859683) (lf 1859683)) (node (lf 3408193) (lf 792727003240677402) (lf 3408193) (lf 3408193))) (node (node (lf 1335331) (lf 9150359765465805717532) (lf 1335331) (lf 1335331)) (node (lf 51132458688581) (lf 8043735291414593568844) (lf 51132458688581) (lf 51132458688581)) (node (lf 13355938164705535475754) (lf 891803990382395400) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3441003) (lf 127554355396644) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 286739) (lf 3506553) (lf 127556100866086) (lf 286739)) (node (lf 15369347237) (lf 918820090991345692) (lf 15369347237) (lf 15369347237)) (node (lf 130306155323589) (lf 1117004865827848268) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449960551) (lf 15570763784) (lf 7449960551) (lf 7449960551))) (node (node (lf 112710479093893) (lf 1116987273641295883) (lf 114361558040656) (lf 112710479093893)) (node (lf 16040452263) (lf 1116987273641459756) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400632852) (lf 1130534357749841932) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775456441) (lf 7231871351402665394188) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537312403) (lf 123152416636939) (lf 10537312403) (lf 10537312403)) (node (lf 175926223011872) (lf 9150566945342316298294) (lf 175926223011872) (lf 175926223011872)) (node (lf 6241755165) (lf 1130514568285077542) (lf 6241755165) (lf 6241755165)) (node (lf 3326231) (lf 101165002588180) (lf 3326231) (lf 3326231))) (node (node (lf 88521223348365) (lf 7114063896) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486430125394151096454) (lf 1117004865827602496) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307766132901) (lf 720652908340805640) (lf 130307766132901) (lf 130307766132901)) (node (lf 3293515) (lf 7305649331493499338784) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1597587) (lf 3506559) (lf 127554758049834) (lf 1597587)) (node (lf 8486322024707295297670) (lf 8043699236229295472668) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449747535) (lf 8412724223781565628506) (lf 7449747535) (lf 7449747535)) (node (lf 24696963180) (lf 936857579513495560) (lf 24696963180) (lf 24696963180))) (node (node (lf 1187979) (lf 109960223064128) (lf 130857454518382) (lf 1187979)) (node (lf 12416606357) (lf 8265123224305089069100) (lf 12416606357) (lf 12416606357)) (node (lf 16577716375) (lf 1130511268676403222) (lf 16577716375) (lf 16577716375)) (node (lf 2105565) (lf 936849886958714892) (lf 2105565) (lf 2105565))) (node (node (lf 819742003734659206) (lf 85765799510040) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 15235342531) (lf 126450682822714) (lf 15235342531) (lf 15235342531)) (node (lf 15101321435) (lf 16845832368) (lf 15101321435) (lf 15101321435)) (node (lf 3244321) (lf 828750302432985110) (lf 3244321) (lf 3244321))) (node (node (lf 10805829787) (lf 1117004865827602456) (lf 10805829787) (lf 10805829787)) (node (lf 128107132035269) (lf 1035953265466703936) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407277777095) (lf 81369766199304) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277145) (lf 882809991307231264) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11074183301) (lf 123151744958475) (lf 891820490170613828) (lf 11074183301)) (node (lf 1417261) (lf 9150566931048665137180) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 1117018059967381604) (lf 16040845519) (lf 16040845519)) (node (lf 2023651) (lf 6272559594774731063308) (lf 2023651) (lf 2023651))) (node (node (lf 1140957193) (lf 136348502523968) (lf 1071965570348023878) (lf 1140957193)) (node (lf 135802102669479) (lf 1035927976698921014) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769369) (lf 1130514567479771162) (lf 66526963769369) (lf 66526963769369)) (node (lf 3350935) (lf 792716007721582612) (lf 3350935) (lf 3350935))) (node (node (lf 32437539397651) (lf 1008900880973791256) (lf 32437539397651) (lf 32437539397651)) (node (lf 117111478853827) (lf 1026937269984591930) (lf 117111478853827) (lf 117111478853827)) (node (lf 123710025212113) (lf 138002669437008) (lf 123710025212113) (lf 123710025212113)) (node (lf 3457325) (lf 936853186164686870) (lf 3457325) (lf 3457325))) (node (node (lf 35736342700049) (lf 125351439925272) (lf 35736342700049) (lf 35736342700049)) (node (lf 120410282221763) (lf 954873079279550536) (lf 120410282221763) (lf 120410282221763)) (node (lf 128108608659657) (lf 909811792090447880) (lf 128108608659657) (lf 128108608659657)) (node (lf 3539297) (lf 104465417142308) (lf 3539297) (lf 3539297)))) (node (node (node (lf 106507) (lf 981870490002604060) (lf 114361961480272) (lf 106507)) (node (lf 1062946280693907620) (lf 94562295431212) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1728595) (lf 16845045768) (lf 1728595) (lf 1728595)) (node (lf 974951) (lf 6272586616372495335436) (lf 974951) (lf 974951))) (node (node (lf 10134659219) (lf 1117004865827602439) (lf 10134659219) (lf 10134659219)) (node (lf 1414163272302936090) (lf 8486403093894271664182) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 122610245001371) (lf 1130534359092019232) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326221) (lf 7305631310497920057364) (lf 3326221) (lf 3326221))) (node (node (lf 18143888236565) (lf 109955995090968) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412634141899923931268) (lf 1117019159478976570) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7181492323) (lf 1130514570432561222) (lf 7181492323) (lf 7181492323)) (node (lf 3522881) (lf 7453250302382673575962) (lf 3522881) (lf 3522881))) (node (node (lf 11476967587) (lf 8043600157037493141532) (lf 11476967587) (lf 11476967587)) (node (lf 59928820162629) (lf 954875278302806092) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 909820588183601160) (lf 1941613) (lf 1941613)) (node (lf 3285391) (lf 101166882275366) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1106053) (lf 3375485) (lf 936839987864404006) (lf 1106053)) (node (lf 1368103) (lf 1026906483658850332) (lf 1368103) (lf 1368103)) (node (lf 121509793800333) (lf 981901274113589332) (lf 121509793800333) (lf 121509793800333)) (node (lf 909391) (lf 114361960628232) (lf 909391) (lf 909391))) (node (node (lf 7526974222789667537028) (lf 1008906378532012043) (lf 130857454469230) (lf 7526974222789667537028)) (node (lf 11879694508) (lf 900814490588217388) (lf 11879694508) (lf 11879694508)) (node (lf 117112149942421) (lf 138000521658388) (lf 117112149942421) (lf 117112149942421)) (node (lf 140754200477880) (lf 855777397084340236) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 117108525670533) (lf 1117015862219309152) (lf 117108525670533) (lf 117108525670533)) (node (lf 4765294659) (lf 9150593966940080570422) (lf 4765294659) (lf 4765294659)) (node (lf 14832853149) (lf 1130534359494672422) (lf 14832853149) (lf 14832853149)) (node (lf 3162395) (lf 127556100718612) (lf 3162395) (lf 3162395))) (node (node (lf 720662262378037388) (lf 981894675969933336) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 40136939708425) (lf 1035944469373550656) (lf 40136939708425) (lf 40136939708425)) (node (lf 1062977070778040484) (lf 882782497342062600) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3490125) (lf 855775199403229216) (lf 3490125) (lf 3490125)))) (node (node (node (lf 872488965) (lf 94567060045848) (lf 111063023878218) (lf 872488965)) (node (lf 19864518664) (lf 918820093004709916) (lf 19864518664) (lf 19864518664)) (node (lf 6375989319) (lf 8486529214475047567450) (lf 6375989319) (lf 6375989319)) (node (lf 974965) (lf 127556905418760) (lf 974965) (lf 974965))) (node (node (lf 1695889) (lf 112159514787904) (lf 1044943978355015748) (lf 1695889)) (node (lf 12349489300) (lf 9150566939844758159404) (lf 12349489300) (lf 12349489300)) (node (lf 135254830104726) (lf 137998776336406) (lf 135254830104726) (lf 135254830104726)) (node (lf 210014640652382) (lf 127556100653068) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 18143619768329) (lf 981870486713761816) (lf 18143619768329) (lf 18143619768329)) (node (lf 1613893) (lf 1026930672914726970) (lf 1613893) (lf 1613893)) (node (lf 1008928926708908190) (lf 138001998282822) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227943) (lf 1044923084546768918) (lf 3227943) (lf 3227943))) (node (node (lf 10671579287) (lf 1035944469373550616) (lf 10671579287) (lf 10671579287)) (node (lf 127557309112516) (lf 1117019159478976576) (lf 127557309112516) (lf 127557309112516)) (node (lf 131407143526599) (lf 96767089754120) (lf 131407143526599) (lf 131407143526599)) (node (lf 3440987) (lf 127556100816928) (lf 3440987) (lf 3440987)))) (node (node (node (lf 188423) (lf 126452897726488) (lf 108863463030854) (lf 188423)) (node (lf 11068532865973856010252) (lf 9150593952646429409308) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 6510223437) (lf 16845881461) (lf 6510223437) (lf 6510223437)) (node (lf 2056403) (lf 7231790286609372577804) (lf 2056403) (lf 2056403))) (node (node (lf 5435957257) (lf 954873077803057163) (lf 1071984268219891786) (lf 5435957257)) (node (lf 105015642742935) (lf 954863182198341686) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691900407449987383320) (lf 1130496975696117792) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3547567) (lf 675621313871790100) (lf 3547567) (lf 3547567))) (node (node (lf 50031738707987) (lf 100059450884120) (lf 50031738707987) (lf 50031738707987)) (node (lf 125908377182403) (lf 1008926169741606970) (lf 125908377182403) (lf 125908377182403)) (node (lf 123709890896033) (lf 138001998397510) (lf 123709890896033) (lf 123709890896033)) (node (lf 3424567) (lf 936831191771381782) (lf 3424567) (lf 3424567))) (node (node (lf 123705863954589) (lf 774704901707366428) (lf 123705863954589) (lf 123705863954589)) (node (lf 981897982156300426) (lf 9150566955237920948296) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 136355080093924) (lf 882793492458504200) (lf 136355080093924) (lf 136355080093924)) (node (lf 3457381) (lf 127555161325604) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1155211) (lf 1116978477548142603) (lf 130854635896942) (lf 1155211)) (node (lf 1433647) (lf 1008900880973905964) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 1130485979237498892) (lf 14698586323) (lf 14698586323)) (node (lf 2040055) (lf 7231817308207136849932) (lf 2040055) (lf 2040055))) (node (node (lf 10403111059) (lf 1008922873824018516) (lf 10403111059) (lf 10403111059)) (node (lf 4094124061) (lf 8265060179407863906358) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956933029609626) (lf 1130511269615927332) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260687) (lf 792723704303091732) (lf 3260687) (lf 3260687))) (node (node (lf 18143888187405) (lf 123151745237016) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630279) (lf 981894675969933376) (lf 1630279) (lf 1630279)) (node (lf 15504007363) (lf 1130534361642156102) (lf 15504007363) (lf 15504007363)) (node (lf 3260741) (lf 104465953931290) (lf 3260741) (lf 3260741))) (node (node (lf 12013854883) (lf 9150404801462079504412) (lf 12013854883) (lf 12013854883)) (node (lf 100344827939109294114947084) (lf 8486484170782192386124) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742765) (lf 107763951239176) (lf 7315742765) (lf 7315742765)) (node (lf 3457393) (lf 127555161341990) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 155653) (lf 3539315) (lf 909828290939273254) (lf 155653)) (node (lf 1351717) (lf 981870486714007580) (lf 1351717) (lf 1351717)) (node (lf 130306155323595) (lf 1008918473831350348) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315693613) (lf 15570698248) (lf 7315693613) (lf 7315693613))) (node (node (lf 42334217805837) (lf 900814488306286603) (lf 127556503666756) (lf 42334217805837)) (node (lf 11879702695) (lf 918828887084367916) (lf 11879702695) (lf 11879702695)) (node (lf 1728659) (lf 96766419443724) (lf 1728659) (lf 1728659)) (node (lf 2039929) (lf 855771899526119436) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 1008926172627337306) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819284142) (lf 8412670160794827784246) (lf 12819284142) (lf 12819284142)) (node (lf 6241869901) (lf 1130496976098770982) (lf 6241869901) (lf 6241869901)) (node (lf 3277077) (lf 7674593213570546450452) (lf 3277077) (lf 3277077))) (node (node (lf 85837127663781805736280084) (lf 109955995140120) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12027736546106405347334) (lf 1117002666804314176) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13134604257418382426148) (lf 1130525566220091472) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3260743) (lf 7305793443383040573466) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1204359) (lf 3506557) (lf 104465417191466) (lf 1204359)) (node (lf 100617059360931) (lf 7822320292945868685340) (lf 100617059360931) (lf 100617059360931)) (node (lf 8707854109071898132620) (lf 9150593983432754987092) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449927727) (lf 891820483057057800) (lf 7449927727) (lf 7449927727))) (node (node (lf 385041) (lf 119856096297018) (lf 108864402554950) (lf 385041)) (node (lf 3959873587) (lf 918828889097732140) (lf 3959873587) (lf 3959873587)) (node (lf 990909030104334484) (lf 1130491477466808342) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 892989) (lf 104465416945676) (lf 892989) (lf 892989))) (node (node (lf 84022336846697872777953286) (lf 126450951569419) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 6644392003) (lf 1116992771199942710) (lf 6644392003) (lf 6644392003)) (node (lf 14832803997) (lf 1130512369530224682) (lf 14832803997) (lf 14832803997)) (node (lf 3391773) (lf 7674737328758622568468) (lf 3391773) (lf 3391773))) (node (node (lf 1302559) (lf 1117002666804314136) (lf 1302559) (lf 1302559)) (node (lf 44535120437257) (lf 1035947767908483136) (lf 44535120437257) (lf 44535120437257)) (node (lf 61029808136231) (lf 720657306387382280) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391829) (lf 891809493980594208) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483134469) (lf 4295163915) (lf 107764891648068) (lf 2483134469)) (node (lf 90068884532267570048622602) (lf 8486457122796149047324) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966989007) (lf 1117012562409242714) (lf 14966989007) (lf 14966989007)) (node (lf 974931) (lf 130849266401288) (lf 974931) (lf 974931))) (node (node (lf 1433735) (lf 123151745286155) (lf 1071984267817238596) (lf 1433735)) (node (lf 1396180759362289702) (lf 1035922479409578028) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 66526963769429) (lf 1130494776270176282) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249009888) (lf 909804096448970764) (lf 17249009888) (lf 17249009888))) (node (node (lf 48929945329673) (lf 1116978477548142616) (lf 48929945329673) (lf 48929945329673)) (node (lf 55531042054213) (lf 981896874993221690) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332690018337) (lf 15570698357) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522857) (lf 101166882144278) (lf 3522857) (lf 3522857))) (node (node (lf 14966841503) (lf 1035947767908483096) (lf 14966841503) (lf 14966841503)) (node (lf 58829979639883) (lf 8486421118188385828936) (lf 58829979639883) (lf 58829979639883)) (node (lf 9076870068535266394310) (lf 82469277843464) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244383) (lf 1044943975939096608) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1630343) (lf 136348770959384) (lf 127557308907600) (lf 1630343)) (node (lf 130303739125925) (lf 9150620974244193681436) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085556881) (lf 137999715434504) (lf 123709085556881) (lf 123709085556881)) (node (lf 1126035161941164210) (lf 8191020978444014092300) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 11879587985) (lf 109960491778120) (lf 127558247759960) (lf 11879587985)) (node (lf 9076653868811560468630) (lf 100062672191542) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765570287955625001034) (lf 138001461280800) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3260681) (lf 7305604288900155785236) (lf 3260681) (lf 3260681))) (node (node (lf 120407060603027) (lf 981884780365135896) (lf 120407060603027) (lf 120407060603027)) (node (lf 125907571875973) (lf 1026943867054456890) (lf 125907571875973) (lf 125907571875973)) (node (lf 9445746397716005126304) (lf 138003609010270) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3522875) (lf 7674566195271317061658) (lf 3522875) (lf 3522875))) (node (node (lf 1008894837821505680) (lf 8264916049926136627228) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 51132727140427) (lf 9150611991234194735176) (lf 51132727140427) (lf 51132727140427)) (node (lf 61030211084331) (lf 101166210138120) (lf 61030211084331) (lf 61030211084331)) (node (lf 3457383) (lf 7674737337554715590692) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 155659) (lf 3424633) (lf 127555698212902) (lf 155659)) (node (lf 125905692565667) (lf 85769020981276) (lf 125905692565667) (lf 125905692565667)) (node (lf 112713566560397) (lf 9150611993433217990732) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906480301) (lf 108863999754248) (lf 15906480301) (lf 15906480301))) (node (node (lf 81000834017453136196747268) (lf 1008900880973791243) (lf 1071965575314260038) (lf 81000834017453136196747268)) (node (lf 12819226795) (lf 1026915279751872556) (lf 12819226795) (lf 12819226795)) (node (lf 51133264076869) (lf 1130512367516958732) (lf 51133264076869) (lf 51133264076869)) (node (lf 206716307144792) (lf 7674566187574735667212) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 83418980732527781374738436) (lf 1117012562409111563) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015575691422) (lf 8412697182392592056374) (lf 105015575691422) (lf 105015575691422)) (node (lf 6510321693) (lf 138001461329958) (lf 6510321693) (lf 6510321693)) (node (lf 3227927) (lf 96766956077076) (lf 3227927) (lf 3227927))) (node (node (lf 88521223397525) (lf 123151745286168) (lf 88521223397525) (lf 88521223397525)) (node (lf 15503794375) (lf 1026932871938015296) (lf 15503794375) (lf 15503794375)) (node (lf 128108474425509) (lf 138004683096174) (lf 128108474425509) (lf 128108474425509)) (node (lf 3162443) (lf 127553684307994) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1335435) (lf 3408255) (lf 999903582290165802) (lf 1335435)) (node (lf 1035923583015338118) (lf 900805694495195164) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465227) (lf 1035944469642133588) (lf 5436465227) (lf 5436465227)) (node (lf 131407076245678) (lf 999906875724562440) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 647199) (lf 9329000506) (lf 15570813016) (lf 647199)) (node (lf 12282388643) (lf 8486457131592242069548) (lf 12282388643) (lf 12282388643)) (node (lf 14161600663) (lf 138000521674774) (lf 14161600663) (lf 14161600663)) (node (lf 2056429) (lf 127555161128972) (lf 2056429) (lf 2056429))) (node (node (lf 10256632915856606773254) (lf 136348770959466) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 15235326147) (lf 119852807749690) (lf 15235326147) (lf 15235326147)) (node (lf 6510338139) (lf 138004279935018) (lf 6510338139) (lf 6510338139)) (node (lf 3522845) (lf 127553281654804) (lf 3522845) (lf 3522845))) (node (node (lf 2080595991) (lf 1026932871938015256) (lf 2080595991) (lf 2080595991)) (node (lf 114912455614661) (lf 1035951066443415616) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407277777123) (lf 104463536914440) (lf 131407277777123) (lf 131407277777123)) (node (lf 3178841) (lf 101165807894560) (lf 3178841) (lf 3178841)))) (node (node (node (lf 10000375941) (lf 116557561364504) (lf 122058542809182) (lf 10000375941)) (node (lf 95669055742090) (lf 8412697168098940895260) (lf 95669055742090) (lf 95669055742090)) (node (lf 16040714443) (lf 1035951066711900256) (lf 16040714443) (lf 16040714443)) (node (lf 679987) (lf 5903624713299868942348) (lf 679987) (lf 679987))) (node (node (lf 1695919) (lf 126450682822667) (lf 1044949476047454278) (lf 1695919)) (node (lf 105015777091735) (lf 954863182198292534) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426865689) (lf 138001461231642) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227907) (lf 5903633724897170210836) (lf 3227907) (lf 3227907))) (node (node (lf 1269787) (lf 900814488306286616) (lf 1269787) (lf 1269787)) (node (lf 97926681079912863791333380) (lf 1117004865827602490) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600517712) (lf 16845881528) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309867) (lf 104465953898518) (lf 3309867) (lf 3309867))) (node (node (lf 35736342732825) (lf 123152416636952) (lf 35736342732825) (lf 35736342732825)) (node (lf 99740291233317385788735498) (lf 8265096218100487585864) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9076870068535266164902) (lf 96767358222344) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408225) (lf 1071984265401319456) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4899151881) (lf 85766202163211) (lf 107764891713604) (lf 4899151881)) (node (lf 130304007577741) (lf 8043600165833586163756) (lf 130304007577741) (lf 130304007577741)) (node (lf 1008921229322190992) (lf 138001863180296) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 991351) (lf 7231799293808627335180) (lf 991351) (lf 991351))) (node (node (lf 1543675923) (lf 981896878281670732) (lf 1543675923) (lf 1543675923)) (node (lf 32439015923739) (lf 8043681236124437119030) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610379350219) (lf 1130517866417356832) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244301) (lf 828750302298767380) (lf 3244301) (lf 3244301))) (node (node (lf 981870491076804746) (lf 100062672109592) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 125908377182341) (lf 125351439925306) (lf 125908377182341) (lf 125908377182341)) (node (lf 6913040483) (lf 1130512371275055172) (lf 6913040483) (lf 6913040483)) (node (lf 3440961) (lf 828755800259641370) (lf 3440961) (lf 3440961))) (node (node (lf 2885984291) (lf 7379517370382741323804) (lf 2885984291) (lf 2885984291)) (node (lf 59928551710789) (lf 8265096220299510841420) (lf 59928551710789) (lf 59928551710789)) (node (lf 13355938164705535279146) (lf 936839987327189000) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3457387) (lf 1071946878650351652) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 548883) (lf 3539321) (lf 7674737338654227218470) (lf 548883)) (node (lf 125905692565637) (lf 954848888547180572) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912724033677) (lf 8265123246295321624660) (lf 114912724033677) (lf 114912724033677)) (node (lf 909419) (lf 107764890763272) (lf 909419) (lf 909419))) (node (node (lf 112711552835717) (lf 1116987274916986924) (lf 127557308973136) (lf 112711552835717)) (node (lf 16040583343) (lf 7822320301741961707564) (lf 16040583343) (lf 16040583343)) (node (lf 102762974708232082422267924) (lf 1130485979774369812) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 141303956185273) (lf 7453232280287582666764) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 117108525670547) (lf 123154631311456) (lf 117108525670547) (lf 117108525670547)) (node (lf 21475368992) (lf 8412724203990356328502) (lf 21475368992) (lf 21475368992)) (node (lf 15101305051) (lf 1130517866820010022) (lf 15101305051) (lf 15101305051)) (node (lf 3424537) (lf 882809990501924884) (lf 3424537) (lf 3424537))) (node (node (lf 121506840682645) (lf 136347495432216) (lf 121506840682645) (lf 121506840682645)) (node (lf 1646665) (lf 981901273039798336) (lf 1646665) (lf 1646665)) (node (lf 128108474179749) (lf 765688905285599240) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375437) (lf 1044925284241145888) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1597603) (lf 3539327) (lf 12752191664) (lf 1597603)) (node (lf 2617548809) (lf 8265060165114212745244) (lf 2617548809) (lf 2617548809)) (node (lf 5302214727) (lf 8486511200076538052698) (lf 5302214727) (lf 5302214727)) (node (lf 202317522370640) (lf 108857557303304) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 1187975) (lf 109955995140107) (lf 7674737355146901635140) (lf 1187975)) (node (lf 12013838485) (lf 8412697176895033917484) (lf 12013838485) (lf 12013838485)) (node (lf 16577519767) (lf 1130512368188047382) (lf 16577519767) (lf 16577519767)) (node (lf 1941725) (lf 909831587729326092) (lf 1941725) (lf 1941725))) (node (node (lf 18143619768341) (lf 85766202163224) (lf 18143619768341) (lf 18143619768341)) (node (lf 14161633475) (lf 7114063930) (lf 14161633475) (lf 14161633475)) (node (lf 15101321423) (lf 12752126069) (lf 15101321423) (lf 15101321423)) (node (lf 3277089) (lf 855771900197208086) (lf 3277089) (lf 3277089))) (node (node (lf 10805829783) (lf 981901273039798296) (lf 10805829783) (lf 10805829783)) (node (lf 114362699792580) (lf 125351439925312) (lf 114362699792580) (lf 114362699792580)) (node (lf 131407277777063) (lf 127553281097736) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342681) (lf 891817190561988640) (lf 3342681) (lf 3342681)))) (node (node (node (lf 13221666949) (lf 123154631229464) (lf 936856486444400708) (lf 13221666949)) (node (lf 24741897609229) (lf 8412724189696705167388) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125297862) (lf 1117019159479009382) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023635) (lf 792714907673067532) (lf 2023635) (lf 2023635))) (node (node (lf 2214731789) (lf 136347495432203) (lf 1071984267951456326) (lf 2214731789)) (node (lf 135802102669463) (lf 1116992771199549494) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426767385) (lf 1130517866014703642) (lf 66526426767385) (lf 66526426767385)) (node (lf 3449251) (lf 828744804740546580) (lf 3449251) (lf 3449251))) (node (node (lf 50029725442067) (lf 1035922479140667416) (lf 50029725442067) (lf 50029725442067)) (node (lf 125907571876035) (lf 1035944469373550650) (lf 125907571876035) (lf 125907571876035)) (node (lf 141302345490641) (lf 138003608961118) (lf 141302345490641) (lf 141302345490641)) (node (lf 3506477) (lf 104463671689238) (lf 3506477) (lf 3506477))) (node (node (lf 53330676293657) (lf 1117018059967332376) (lf 53330676293657) (lf 53330676293657)) (node (lf 981897982156300482) (lf 9150539933640156676168) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 136904835915977) (lf 96767760924680) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375461) (lf 891809494249029668) (lf 3375461) (lf 3375461)))) (node (node (node (lf 221195) (lf 1008892084880637963) (lf 12752191576) (lf 221195)) (node (lf 1062946280693907596) (lf 900814488306401324) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107603027) (lf 16846225416) (lf 6107603027) (lf 6107603027)) (node (lf 974903) (lf 792718206208000012) (lf 974903) (lf 974903))) (node (node (lf 10403094675) (lf 1117004865827602443) (lf 10403094675) (lf 10403094675)) (node (lf 11584825526706189451290) (lf 900819988146356278) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 120410684874907) (lf 1130494776941264932) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162383) (lf 7674566191972782178324) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236557) (lf 112155286781976) (lf 18143888236557) (lf 18143888236557)) (node (lf 8412670170696942895236) (lf 136347495776314) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504023779) (lf 1130517868967493702) (lf 15504023779) (lf 15504023779)) (node (lf 3547567) (lf 765696604954247194) (lf 3547567) (lf 3547567))) (node (node (lf 12013838499) (lf 8264961085922410414108) (lf 12013838499) (lf 12013838499)) (node (lf 44535388872717) (lf 9150539935839179931724) (lf 44535388872717) (lf 44535388872717)) (node (lf 893035) (lf 93464394285064) (lf 893035) (lf 893035)) (node (lf 3375473) (lf 104465417158694) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 1044949473899970598) (lf 1138821)) (node (lf 3691307043) (lf 1035913683047809052) (lf 3691307043) (lf 3691307043)) (node (lf 130305886822541) (lf 9150566961834990714964) (lf 130305886822541) (lf 130305886822541)) (node (lf 909359) (lf 12751405064) (lf 909359) (lf 909359))) (node (node (lf 7527046280383705464964) (lf 4295442443) (lf 891820491110137924) (lf 7527046280383705464964)) (node (lf 97318457409680) (lf 8043699245025388494892) (lf 97318457409680) (lf 97318457409680)) (node (lf 121510330671253) (lf 138001461182484) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905708339384) (lf 7231889365801174908940) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 14295474325) (lf 125351439925259) (lf 14295474325) (lf 14295474325)) (node (lf 5033730115) (lf 8486529194683838267446) (lf 5033730115) (lf 5033730115)) (node (lf 15101305045) (lf 138000521838634) (lf 15101305045) (lf 15101305045)) (node (lf 3195163) (lf 7305793440084505690132) (lf 3195163) (lf 3195163))) (node (node (lf 990879889489084564) (lf 1008916274136809496) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 48933703852103) (lf 116555346772032) (lf 48933703852103) (lf 48933703852103)) (node (lf 1044961022799544484) (lf 909804095508938760) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3178833) (lf 7305658338692754096160) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1409359877) (lf 94560952975371) (lf 114361558761552) (lf 1409359877)) (node (lf 1400875) (lf 9150503880653881835548) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 1026940568922259546) (lf 7449731143) (lf 7449731143)) (node (lf 958563) (lf 114355115524104) (lf 958563) (lf 958563))) (node (node (lf 1302667) (lf 116553870213131) (lf 936856480538820676) (lf 1302667)) (node (lf 101167016476820) (lf 1008900881645305900) (lf 101167016476820) (lf 101167016476820)) (node (lf 135254024700054) (lf 1130525562327777302) (lf 135254024700054) (lf 135254024700054)) (node (lf 25636552814) (lf 7305793435686459179020) (lf 25636552814) (lf 25636552814))) (node (node (lf 48930482233367) (lf 1008892084880637976) (lf 48930482233367) (lf 48930482233367)) (node (lf 55530236715075) (lf 1035937872303685690) (lf 55530236715075) (lf 55530236715075)) (node (lf 1843297) (lf 138002266718282) (lf 1843297) (lf 1843297)) (node (lf 3260711) (lf 792723704437309462) (lf 3260711) (lf 3260711))) (node (node (lf 12819095707) (lf 116555346771992) (lf 12819095707) (lf 12819095707)) (node (lf 1663051) (lf 136347495776320) (lf 1663051) (lf 1663051)) (node (lf 127008828350631) (lf 101165136265224) (lf 127008828350631) (lf 127008828350631)) (node (lf 3473755) (lf 7305793446681575456800) (lf 3473755) (lf 3473755)))) (node (node (node (lf 319495) (lf 9060565016) (lf 999907980739330118) (lf 319495)) (node (lf 97318390292645) (lf 8486529180390187106332) (lf 97318390292645) (lf 97318390292645)) (node (lf 6510223433) (lf 137998641561608) (lf 6510223433) (lf 6510223433)) (node (lf 2056371) (lf 7305577262904345001996) (lf 2056371) (lf 2056371))) (node (node (lf 5436088337) (lf 954873081494143048) (lf 999913472794493008) (lf 5436088337)) (node (lf 135802505322647) (lf 981884780365217846) (lf 135802505322647) (lf 135802505322647)) (node (lf 103972048137830297449857048) (lf 96767761621024) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3383707) (lf 1044917586854330388) (lf 3383707) (lf 3383707))) (node (node (lf 85231410240267290920763402) (lf 100059853537304) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 117111747322053) (lf 1026940568519524410) (lf 117111747322053) (lf 117111747322053)) (node (lf 141302345375905) (lf 138002266832970) (lf 141302345375905) (lf 141302345375905)) (node (lf 3522871) (lf 127553415872534) (lf 3522871) (lf 3522871))) (node (node (lf 123705863938193) (lf 774704902110019612) (lf 123705863938193) (lf 123705863938193)) (node (lf 981896882577490058) (lf 8486511190180933402696) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 128108541542600) (lf 87966836064264) (lf 128108541542600) (lf 128108541542600)) (node (lf 3506533) (lf 104465954013220) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1269899) (lf 1116978478823964700) (lf 891820490707484740) (lf 1269899)) (node (lf 3154468903) (lf 1035922479140782124) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 1130491476795719692) (lf 14295916739) (lf 14295916739)) (node (lf 16712130743) (lf 7305604284502109274124) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013723795) (lf 116555346771979) (lf 12013723795) (lf 12013723795)) (node (lf 4362575917) (lf 8412634131997808754742) (lf 4362575917) (lf 4362575917)) (node (lf 9224362949183415074970) (lf 1130512369127571492) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326223) (lf 7674584206371291693076) (lf 3326223) (lf 3326223))) (node (node (lf 51129505521677) (lf 125351036928024) (lf 51129505521677) (lf 51129505521677)) (node (lf 56630151028807) (lf 1008916274136809536) (lf 56630151028807) (lf 56630151028807)) (node (lf 15504007331) (lf 1130517869235929162) (lf 15504007331) (lf 15504007331)) (node (lf 3342661) (lf 909828290133966874) (lf 3342661) (lf 3342661))) (node (node (lf 15235080355) (lf 85766202408988) (lf 15235080355) (lf 15235080355)) (node (lf 100344827939107644646129676) (lf 981896876067078220) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 893029) (lf 108863462883336) (lf 893029) (lf 893029)) (node (lf 3482023) (lf 1071953479478394918) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 936849888703545382) (lf 286725)) (node (lf 6778363941) (lf 1008892084880883740) (lf 6778363941) (lf 6778363941)) (node (lf 114912724082829) (lf 9150593979034708475980) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315497005) (lf 130853695766536) (lf 7315497005) (lf 7315497005))) (node (node (lf 80999653353768227677749252) (lf 900814492802809900) (lf 936857586492899398) (lf 80999653353768227677749252)) (node (lf 12819243183) (lf 954857684640202796) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 138000521592844) (lf 14698569923) (lf 14698569923)) (node (lf 1693419988264583256) (lf 7231844329804901122060) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1220629) (lf 119853881704459) (lf 1220629) (lf 1220629)) (node (lf 12819284126) (lf 8486457137089800208438) (lf 12819284126) (lf 12819284126)) (node (lf 6241869853) (lf 138000521805862) (lf 6241869853) (lf 6241869853)) (node (lf 3326229) (lf 8191102047635353419796) (lf 3326229) (lf 3326229))) (node (node (lf 85837127663781805736280076) (lf 112155286831128) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12027736546106338197510) (lf 954875276826345536) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 107598678076771388835266596) (lf 1130534362313244752) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293511) (lf 7453367395972985421850) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335431) (lf 3539325) (lf 127555161374762) (lf 1335431)) (node (lf 127005875298467) (lf 8043681221830785957916) (lf 127005875298467) (lf 127005875298467)) (node (lf 8707854107422429315212) (lf 8486529211176512684116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040902862) (lf 909834881834975240) (lf 16040902862) (lf 16040902862))) (node (node (lf 647185) (lf 123154631229498) (lf 111063425810506) (lf 647185)) (node (lf 1499315) (lf 9150503889449974857772) (lf 1499315) (lf 1499315)) (node (lf 120960574849172) (lf 1130493676490096662) (lf 120960574849172) (lf 120960574849172)) (node (lf 761917) (lf 882802293383659532) (lf 761917) (lf 761917))) (node (node (lf 10256524826167014998022) (lf 1117019160485757030) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 13356277955) (lf 109955995140154) (lf 13356277955) (lf 13356277955)) (node (lf 14832738461) (lf 1130514568553513002) (lf 14832738461) (lf 14832738461)) (node (lf 3440925) (lf 891794095985967124) (lf 3440925) (lf 3440925))) (node (node (lf 2214846491) (lf 954875276826345496) (lf 2214846491) (lf 2214846491)) (node (lf 48933166948361) (lf 119853881704512) (lf 48933166948361) (lf 48933166948361)) (node (lf 65427854647335) (lf 747678904554258440) (lf 65427854647335) (lf 65427854647335)) (node (lf 3424597) (lf 96767761383456) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630618117) (lf 109960223064088) (lf 111063426531402) (lf 4630618117)) (node (lf 90068884532267569981440010) (lf 954848890023739420) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040730831) (lf 8486529217773582450784) (lf 16040730831) (lf 16040730831)) (node (lf 974899) (lf 130857453862920) (lf 974899) (lf 974899))) (node (node (lf 1695879) (lf 125353386082368) (lf 1044946177512521798) (lf 1695879)) (node (lf 1396180759362289686) (lf 9150620983040286703660) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 53332287332377) (lf 1130496975293464602) (lf 53332287332377) (lf 53332287332377)) (node (lf 3187075) (lf 8781559983183671934988) (lf 3187075) (lf 3187075))) (node (node (lf 48930482233353) (lf 819749693805658136) (lf 48930482233353) (lf 48930482233353)) (node (lf 55531042086981) (lf 1008918473160097850) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332689952801) (lf 16846225584) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162411) (lf 891809493309505558) (lf 3162411) (lf 3162411))) (node (node (lf 8191210140627843104918) (lf 119853881704472) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 99739700883462732043010058) (lf 918844282260521032) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9076870068535266394278) (lf 127553415331848) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277151) (lf 1044949473497317408) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4899020805) (lf 774704900767711243) (lf 122057602613336) (lf 4899020805)) (node (lf 130303739125901) (lf 1116978477548781596) (lf 130303739125901) (lf 130303739125901)) (node (lf 1008921229322191048) (lf 16845766664) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 991349) (lf 1044916486805815308) (lf 991349) (lf 991349))) (node (node (lf 14027071633) (lf 1117002667811340360) (lf 14027071633) (lf 14027071633)) (node (lf 16711622839) (lf 1116992771199598646) (lf 16711622839) (lf 16711622839)) (node (lf 12765570287955625000986) (lf 1130511269347491872) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3326217) (lf 7453178241490100633620) (lf 3326217) (lf 3326217))) (node (node (lf 711654513434574986) (lf 1008906378532012056) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125908377247941) (lf 1035951066443415610) (lf 125908377247941) (lf 125908377247941)) (node (lf 1153045214564843680) (lf 15570813045) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3350935) (lf 720660608680460314) (lf 3350935) (lf 3350935))) (node (node (lf 123156108132496) (lf 8486276978811053899804) (lf 123156108132496) (lf 123156108132496)) (node (lf 59928820162635) (lf 1035937872572366920) (lf 59928820162635) (lf 59928820162635)) (node (lf 61030076604459) (lf 104464745021448) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359083) (lf 891802892078989348) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 286731) (lf 3449251) (lf 1071957877524906022) (lf 286731)) (node (lf 15369281699) (lf 1116978477548388380) (lf 15369281699) (lf 15369281699)) (node (lf 130305886871693) (lf 1035940071595622476) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307430383788) (lf 114361557975048) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 95118293082253) (lf 94565113888779) (lf 936859785516154954) (lf 95118293082253)) (node (lf 16040452267) (lf 1035922479140831276) (lf 16040452267) (lf 16040452267)) (node (lf 48933972254741) (lf 1130514566540247052) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303956300009) (lf 720652912099065868) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10182981044251920580612) (lf 1117012563684425818) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 21475369020) (lf 8486484158687564480566) (lf 21475369020) (lf 21475369020)) (node (lf 6241820749) (lf 1130511269750145062) (lf 6241820749) (lf 6241820749)) (node (lf 3277079) (lf 127555161194516) (lf 3277079) (lf 3277079))) (node (node (lf 88521223397517) (lf 125351036977176) (lf 88521223397517) (lf 88521223397517)) (node (lf 15503777987) (lf 1035940071326974016) (lf 15503777987) (lf 15503777987)) (node (lf 125909316706469) (lf 666609712007053320) (lf 125909316706469) (lf 125909316706469)) (node (lf 3195211) (lf 792723705108398112) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597579) (lf 3441023) (lf 127556100898858) (lf 1597579)) (node (lf 1035927981061849222) (lf 9150485866255372320796) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465223) (lf 9150621005030519259220) (lf 5436465223) (lf 5436465223)) (node (lf 131407076245678) (lf 127556502716424) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 647215) (lf 136347495383051) (lf 130854635290712) (lf 647215)) (node (lf 12282388627) (lf 954857686116761644) (lf 12282388627) (lf 12282388627)) (node (lf 16577716423) (lf 138001058545686) (lf 16577716423) (lf 16577716423)) (node (lf 2056413) (lf 882806691430170636) (lf 2056413) (lf 2056413))) (node (node (lf 12282159251) (lf 774704900767711256) (lf 12282159251) (lf 12282159251)) (node (lf 13624729795) (lf 123151745286202) (lf 13624729795) (lf 13624729795)) (node (lf 6510338079) (lf 1130534359763107882) (lf 6510338079) (lf 6510338079)) (node (lf 3178785) (lf 828747003898052630) (lf 3178785) (lf 3178785))) (node (node (lf 6375596059) (lf 1035940071326973976) (lf 6375596059) (lf 6375596059)) (node (lf 128106595147973) (lf 123152416636992) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108608643271) (lf 891794094777597960) (lf 128108608643271) (lf 128108608643271)) (node (lf 3211609) (lf 127555698163744) (lf 3211609) (lf 3211609)))) (node (node (node (lf 11074117765) (lf 119856096296984) (lf 15570813104) (lf 11074117765)) (node (lf 94569476931722) (lf 8486484144393913319452) (lf 94569476931722) (lf 94569476931722)) (node (lf 14966972615) (lf 1117015860944126048) (lf 14966972615) (lf 14966972615)) (node (lf 13651122103079349665842) (lf 6051198665889813790732) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 7600842271574581133446) (lf 7114063883) (lf 999907975236354118) (lf 7600842271574581133446)) (node (lf 135802505339063) (lf 981884780365168694) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526963769417) (lf 1130511268944838682) (lf 66526963769417) (lf 66526963769417)) (node (lf 3252619) (lf 6051207677487115059220) (lf 3252619) (lf 3252619))) (node (node (lf 32437673631771) (lf 954857684640038936) (lf 32437673631771) (lf 32437673631771)) (node (lf 97926681115941660810297348) (lf 981901273039798330) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12986944728738600517664) (lf 138001998348358) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3375405) (lf 101165136805910) (lf 3375405) (lf 3375405))) (node (node (lf 53328528777241) (lf 1117015860944044056) (lf 53328528777241) (lf 53328528777241)) (node (lf 113813212455107) (lf 8412670170690432434248) (lf 113813212455107) (lf 113813212455107)) (node (lf 9076870067985174806694) (lf 104463939616776) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490145) (lf 828753601907441700) (lf 3490145) (lf 3490145)))) (node (node (node (lf 79791760533807327459983364) (lf 954848888546885643) (lf 108864403341382) (lf 79791760533807327459983364)) (node (lf 130303739076749) (lf 8264961094718503436332) (lf 130303739076749) (lf 130303739076749)) (node (lf 1008921229322158224) (lf 138001997414408) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121147495) (lf 7453160222693544607756) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812111379) (lf 1008918476045942860) (lf 1812111379) (lf 1812111379)) (node (lf 1414163272303001642) (lf 8265042165009354391606) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 122610245066955) (lf 137999447425056) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260685) (lf 855771900062990356) (lf 3260685) (lf 3260685))) (node (node (lf 981871590588432522) (lf 1116992771199516696) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8412670172896167502018) (lf 1117018059967332410) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7181475939) (lf 1130517868833275972) (lf 7181475939) (lf 7181475939)) (node (lf 3473729) (lf 855777398023864346) (lf 3473729) (lf 3473729))) (node (node (lf 2886000675) (lf 7527091322972686172188) (lf 2886000675) (lf 2886000675)) (node (lf 42336231399437) (lf 8412670172889455689804) (lf 42336231399437) (lf 42336231399437)) (node (lf 13355929156955920744490) (lf 91265370996744) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3506539) (lf 1071984265669754916) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 548899) (lf 3187075) (lf 891803991590617126) (lf 548899)) (node (lf 15369281669) (lf 981870486714056732) (lf 15369281669) (lf 15369281669)) (node (lf 121510062301325) (lf 8412697198885266473044) (lf 121510062301325) (lf 121510062301325)) (node (lf 909415) (lf 108864402407432) (lf 909415) (lf 909415))) (node (node (lf 112711552966797) (lf 100059450884107) (lf 15570763864) (lf 112711552966797)) (node (lf 8781505959783715651750) (lf 8265042159511796252716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102762974726246480931749908) (lf 1130488178797658132) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140754200477928) (lf 747674509863337996) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 14295408787) (lf 1117015861950873696) (lf 14295408787) (lf 14295408787)) (node (lf 175926223011872) (lf 8486511180285328752694) (lf 175926223011872) (lf 175926223011872)) (node (lf 14832853205) (lf 137999850078246) (lf 14832853205) (lf 14832853205)) (node (lf 3490073) (lf 936853186030469140) (lf 3490073) (lf 3490073))) (node (node (lf 121506840682637) (lf 918844280247222296) (lf 121506840682637) (lf 121506840682637)) (node (lf 44535120453701) (lf 1008922871206674496) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307497435301) (lf 96766418583560) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391821) (lf 792724804620042272) (lf 3391821) (lf 3391821)))) (node (node (node (lf 7158066364012550996100) (lf 85770966892568) (lf 107764488994884) (lf 7158066364012550996100)) (node (lf 19864535076) (lf 8412634117704157593628) (lf 19864535076) (lf 19864535076)) (node (lf 6375989323) (lf 1008926170412744794) (lf 6375989323) (lf 6375989323)) (node (lf 24696963152) (lf 127556636950536) (lf 24696963152) (lf 24696963152))) (node (node (lf 1302673) (lf 109960491499584) (lf 891820484265033796) (lf 1302673)) (node (lf 12416491669) (lf 8486484153190006341676) (lf 12416491669) (lf 12416491669)) (node (lf 135254830104774) (lf 1130514567211335702) (lf 135254830104774) (lf 135254830104774)) (node (lf 140754267504860) (lf 936853185493598220) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 13745439023113) (lf 900805692213133336) (lf 13745439023113) (lf 13745439023113)) (node (lf 15235375299) (lf 136347495432250) (lf 15235375299) (lf 15235375299)) (node (lf 15101321375) (lf 16845881520) (lf 15101321375) (lf 15101321375)) (node (lf 3326241) (lf 7305631311597431685142) (lf 3326241) (lf 3326241))) (node (node (lf 12819112095) (lf 1008922871206674456) (lf 12819112095) (lf 12819112095)) (node (lf 127556839325892) (lf 1117018059967332416) (lf 127556839325892) (lf 127556839325892)) (node (lf 135805324288199) (lf 720658405899026440) (lf 135805324288199) (lf 135805324288199)) (node (lf 3359067) (lf 936853186835775520) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221798021) (lf 125353386082328) (lf 107763951403076) (lf 13221798021)) (node (lf 11068532865973856059428) (lf 8486511165991677591580) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1712209) (lf 137998776573974) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 828743704692031500) (lf 2023603) (lf 2023603))) (node (node (lf 5435957261) (lf 136348770959424) (lf 127556905533514) (lf 5435957261)) (node (lf 105015642841255) (lf 900819985864589366) (lf 105015642841255) (lf 105015642841255)) (node (lf 12691792317210304249880) (lf 1130534358689366042) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3482023) (lf 855766402504769556) (lf 3482023) (lf 3482023))) (node (node (lf 50031738724379) (lf 94565113888792) (lf 50031738724379) (lf 50031738724379)) (node (lf 117111747289283) (lf 116555346772026) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025113761) (lf 138004682702958) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522861) (lf 127556100734998) (lf 3522861) (lf 3522861))) (node (node (lf 87046200935750735069642768) (lf 126450951569432) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8043708269824413548682) (lf 8486484168583169130568) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136904835899593) (lf 101165807435784) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391845) (lf 909823892758544420) (lf 3391845) (lf 3391845)))) (node (node (node (lf 352267) (lf 1026906483658555403) (lf 122058542874718) (lf 352267)) (node (lf 1062944631225090188) (lf 918828887084318764) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5704933395) (lf 138004682096648) (lf 5704933395) (lf 5704933395)) (node (lf 7986798647) (lf 828747003226963980) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013707411) (lf 1117004867103031372) (lf 12013707411) (lf 12013707411)) (node (lf 4362575931) (lf 7822338321638029361206) (lf 4362575931) (lf 4362575931)) (node (lf 9224371956933029675210) (lf 138000521789476) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211535) (lf 720657310145576980) (lf 3211535) (lf 3211535))) (node (node (lf 51129505521691) (lf 116553870163992) (lf 51129505521691) (lf 51129505521691)) (node (lf 8412670172895966150788) (lf 918844280247222336) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789635) (lf 1130525565549002822) (lf 15369789635) (lf 15369789635)) (node (lf 3178821) (lf 104465417060378) (lf 3178821) (lf 3178821))) (node (node (lf 15235063971) (lf 8412535038512355262492) (lf 15235063971) (lf 15235063971)) (node (lf 51132727140365) (lf 8265123241897275113548) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315742821) (lf 12349472776) (lf 7315742821) (lf 7315742821)) (node (lf 3408241) (lf 891809494383247398) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 127554489614374) (lf 1204357)) (node (lf 3691372583) (lf 85769021030428) (lf 3691372583) (lf 3691372583)) (node (lf 8707854109071898132676) (lf 8412724220483030745172) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449960551) (lf 122058542137352) (lf 7449960551) (lf 7449960551))) (node (node (lf 7527046286980976582794) (lf 109960491499578) (lf 936856487383924804) (lf 7527046286980976582794)) (node (lf 97318457409680) (lf 8265060173910305767468) (lf 97318457409680) (lf 97318457409680)) (node (lf 120960574963908) (lf 1130514567077117972) (lf 120960574963908) (lf 120960574963908)) (node (lf 140754200363192) (lf 7453250294686092181516) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 14295408773) (lf 1117018060974129252) (lf 14295408773) (lf 14295408773)) (node (lf 5033746499) (lf 1026920777712959542) (lf 5033746499) (lf 5033746499)) (node (lf 15101305037) (lf 138001058709546) (lf 15101305037) (lf 15101305037)) (node (lf 3244315) (lf 7674728321559367811092) (lf 3244315) (lf 3244315))) (node (node (lf 990879889489084556) (lf 1026930672914726936) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 44535120453641) (lf 1117009263874179136) (lf 44535120453641) (lf 44535120453641)) (node (lf 1062975421309026468) (lf 127552744161288) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3211601) (lf 1044926383752790048) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2483101701) (lf 94567328481304) (lf 12349472856) (lf 2483101701)) (node (lf 58827831877675) (lf 8043735265026314502172) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 9150612001129799385178) (lf 7449862223) (lf 7449862223)) (node (lf 958547) (lf 127557308121096) (lf 958547) (lf 958547))) (node (node (lf 1433739) (lf 119852807749639) (lf 1044949475913236548) (lf 1433739)) (node (lf 11946721428) (lf 9150593961442522431532) (lf 11946721428) (lf 11946721428)) (node (lf 135254830006422) (lf 1130534358420930582) (lf 135254830006422) (lf 135254830006422)) (node (lf 25636552798) (lf 7453367388276404027404) (lf 25636552798) (lf 25636552798))) (node (node (lf 48929945346057) (lf 1026906483658555416) (lf 48929945346057) (lf 48929945346057)) (node (lf 55531042021443) (lf 109958276907066) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332690051161) (lf 114361021407312) (lf 53332690051161) (lf 53332690051161)) (node (lf 3309863) (lf 1044925283570057238) (lf 3309863) (lf 3309863))) (node (node (lf 14966579355) (lf 1117009263874179096) (lf 14966579355) (lf 14966579355)) (node (lf 50033081294923) (lf 7822338331533634011208) (lf 50033081294923) (lf 50033081294923)) (node (lf 135805726941383) (lf 104463671148552) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490139) (lf 882793493800976416) (lf 3490139) (lf 3490139)))) (node (node (node (lf 581639) (lf 9329000472) (lf 127556637818950) (lf 581639)) (node (lf 97318390292621) (lf 1026906484061798428) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553310987325458780586000) (lf 137998775795720) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859795) (lf 7453151215494289850380) (lf 1859795) (lf 1859795))) (node (node (lf 10805715085) (lf 1008916277022687304) (lf 127557308186704) (lf 10805715085)) (node (lf 9076653869361651925158) (lf 1008906378532094006) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 138000521756704) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 6272586620770541846548) (lf 3178761) (lf 3178761))) (node (node (lf 85232590831888008332066826) (lf 900819985864507416) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125907840344261) (lf 1035947767908483130) (lf 125907840344261) (lf 125907840344261)) (node (lf 1153045214564942032) (lf 114361960931408) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3359035) (lf 855771900465643546) (lf 3359035) (lf 3359035))) (node (node (lf 88521290514576) (lf 7527046286976412385308) (lf 88521290514576) (lf 88521290514576)) (node (lf 981897982089117834) (lf 1008916274808094792) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1117020816129425608) (lf 127554086502408) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3539301) (lf 127555698196516) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1400971) (lf 819749693805658123) (lf 909834889216999492) (lf 1400971)) (node (lf 7449468971) (lf 94565114003500) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 1130493675819008012) (lf 14295916691) (lf 14295916691)) (node (lf 2023655) (lf 7453178237092054122508) (lf 2023655) (lf 2023655))) (node (node (lf 14161207443) (lf 1117009264881107028) (lf 14161207443) (lf 14161207443)) (node (lf 4362575901) (lf 918834386655871030) (lf 4362575901) (lf 4362575901)) (node (lf 1810525) (lf 1130514568150859812) (lf 1810525) (lf 1810525)) (node (lf 3178773) (lf 8191093040436098662420) (lf 3178773) (lf 3178773))) (node (node (lf 33537050976269) (lf 126450682773528) (lf 33537050976269) (lf 33537050976269)) (node (lf 12027628456416746422278) (lf 1026930672914726976) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1035953273856082082) (lf 138002265997386) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3162439) (lf 999900282681540634) (lf 3162439) (lf 3162439))) (node (node (lf 12013887651) (lf 900805692213379100) (lf 12013887651) (lf 12013887651)) (node (lf 100344827939109294114897932) (lf 9150566957436944203852) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 893005) (lf 111062486171656) (lf 893005) (lf 893005)) (node (lf 3539313) (lf 104465954029606) (lf 3539313) (lf 3539313)))))))
set_option maxRecDepth 524288 in
private def p35515 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x205c37452198c2a2dc28a0c4412281485e21c843d1ae51b4e3c480b10da61bf2367c6cf242b1be40585213900e1e0a908c5a52415450603d86a12281483e0c981dea41b197432882e30609482e18f8386a41316941c0520780620942902c6a1087210f4901cd3d22ae34ea900c5e7063e138c1e651b180fa46c28ffd1571aed46d607580f12396331a3c8c791236a34ca8fec0810882033a8dad1e923720a4403186af0d420b2c8ea830d045602f406581c5037a00d40f8819f07be337c6648c8719ee34746a18d3d02ea138c12a89e28f230a44031879103e246d469951f9a3f202c28fdc8070e1947e637d914b024947de1488308a3eb02c437c86cf0e1a04b28f9c1ad035e32f28f8c5e7196d47be03a8077198d47ae66481ad1959478603d8193235935c640b87088f231e4414880630cba35c411551d380b6474a8e7c0b1235f46bc36f51b5859608aa3c8c6ad052201ec6ab82731a361a840108035239e02dc06581a5038a027404c83df07c205c468e8031239601dc8da8cc91a8634f4078843f09c6179c1e5879102bd1c863f98720a39f0a4418682cb1a6546d614891b5061a0b2c16d8caea36b07046564d7185960ae267dc0b70611319667d8c65073633f26abc1f904a1346e1838c771aad012e0f68077082a101c6b88d8300960c7400c4c7785960c12183c3071a06346c11a8c768d8f0b0c18243078d8e0c1c1348d488d97063c8ec46c78d8e02f48f746c799260c1c8f491df19e60354143807323d634bc8f091ef018607140e081bd1b1632fc66b81750d8e04ec63b46c781e2016c8d591b5239e02c413e8d1b04560b0c09287090e161b1c365872f0e3a075c296815ea3df0c1c8ee91e8a3c30c1c8f482870612324c18391e923be33cc01891cb19ae05d48f58d2f0d5a09dc0f88d1b04fa017401a80d5236a01cc35080cb038a07041ef8d8b197e360c8d580f109c647828f6c8190e3947ae649830723d2477c67980d5236a0a1c03982530d4209741288d03006200d402291cb19ae05d404386e90d8e1c6c18480cb038a07041ef8d8b197e360c07884e302bd47a6356827504f201fc14691e783e609428f2c8170efd478e217805f035e02c437c86cf0f060dfa8f0c15f01621c7440c86f6a3bf06dc8eec28706111e4639087f30f21476e39781d6a39f03c402d91cea3b31a848ebc07d02d53286650817500f6324a8eac1b70611474e07891d18162473e37c91cd8d9e1c3409351cb837a466a8e4c0f30265471e38787f30e79471638488170dbd0c1e1838309016e0a646a451c38e62470640c8700a37301fc8dc5141880e0f6a39fc08122811b46368873ea37f455c26051bd903e1fa28ddc2cd026546c635091b0a3730a3412651b7859a0c128dac1a50d42069c0d48cd7197e46ce03e91b181f605ba8d7c8170de932860b8817302ea328464991ad809a02628d5c6a1087610dc8d4cd7b22ae360a8d3c0b701720c328d2c0630522468e0f8822aa343018c14881f10459467e41887fb8c661b5e36b87faa1ef19b435e90f70d0d4676357865b06c2127a8cdc6a1233301f40b750f98cda43e28cbc65b0ca20e4c22784ba860f0a1c6a44305860e0324182519581960c228c9c35d0ebb148c24f46db8db61d720fdc1fb03fa199236cc5d50d2d1a2e24987a90d161b6440951918ed20c428c7c15703091b7640486dd1052463633686be8dab203436a876d061d462e15382baa31319f4173869aa30f191435f51858f9e1b648c1c771062146060fa8036a2ff1b743b4517d8ed21b744149178a2f707cc0278218a2eb11e48ba51798cea1afa8bbc4790a4a45d608e84a0a2e71da43acc82b0eb145c60e2830aa2df1e9440f87cca2db1b543b6516b8a321ada3d3c80f0f4d1ede3db882b0e451c5e36c8716a2d320ac3db51678daa1d6c16351658cca458e01880330afd074e0e98316a2c30a2c125515f8d861a5a238c6bb0c6220a441587f488cf119c05d8470a2bb166435a849ea2b719d41625159803e00cc1b85127865e449a8abc08108920cbc1ef51558b5e199234fc6c30d3d454e05b80bb0a7545461ce8e36a29f019433f8392800300240028001085e0e741bf8127229b1e148a5c7f30e1d45261c985b78b5e16dc3325147837214ea8a2c0c1018e00da8a1c6a90fb2203c41041f583ea07dc33244b98cfe12e403284490725450622583dea27f19ec34b513d88a6033a89dc51f084944e6329865f097544de33c869ca26b03cc09041e98a3e10a20f1c1e9016e078a899c60d0d6d44c62ab912f888a11ba896c0e5054144ae22f877f102e1e72894c2890c59449e040844907ad12fe25f8655097144962ae855b0d6d448e2aa85530d6d448625d84b90cfe447a88cc0810652446288fc44300ca0eb41938392a23b06e42ab911b888a14ea88cc40108820f5a88bc6a9061e207440f876aa22b085c1078036a227149c35b51118a0a0f0c2fc84e50d521edc887c82b10354436147824ca21717e41e185eca213199c3448585220f202c3ebc81f0fad441635487530ffa208a881c65b2203183428f86b6a1ff198c08c82baa1fb140427350fb8cce19b42e7861121f31a2435e90f7901243d64158828a1e7040c0b450f188fa11fc01b50ef8c0218e2876c2a521d70bdc177423383f20a2c11950e9844208da343c6670d0d439e22c845d180d) (ReplayFast.packedGroup 6 0x4a5c695814d0e86032c06480c3017a1a841158d89006a18841ef8d8b0bce36026c6c21f037a363468652318d4248c26c6c0cb019236348d5c43f0c5646aa6c6d297255206f46c6877f0f061e1440b88070fe61ba437c870f1a42496c13f8d6b0c4235a2956c5e7255936366c682c3037a032c06480c3017a1a84115803524cd363694b82c3029a1d0c06480c300b236342f382311a5a168c2dc920b1a49363616180c90186016411885a3241635e46bd85b91b1935e62e086211af14ade1cd8380a563168c1164621819603242da862e843f4aa40d992ab043e036466f421fa556087c0a68743036606fc0d280cb0192016411a8cdf19ee18843f992b0a56b10fc8d552b399d6455c67452b18e1e069402c813b02554abe05b82a0a55b18ac679421f829a1d0c0d981bf037a069406580c9017a01643508ce51aca08d410f822101b234dc67c8cef1a4201dc3158d6b087e179c0588d5d0df2455c1ef88071ab60c643c18386a55702dc06482a0a55346c40de8cb0a54f1a8421b843b196e455c65a525b837a06cc672813b034a016492d8c9d01da049a92dc1bd0366339406c81bf1aca069406580bd00b21a8492d80f5191205b40398171016210dc218843b24823572310c27d03de01dc37d873d0162088c2d186210c5e46ac6c552a5a3f61c7a3a6c7c90e9933de67b8d1d23cf01fc8f34cef83e633ba3c4c7670f114a8e13d92a181c20a8294fc07b04be093294ec2890c55486e90d80b0a5371bdc05852998e02042a94bc07f25114a569478316a527038414c4cef80fe09741274cbb99de32ea93ac05901a6021c03791f78dc61bb28d1c0f10249353603191a2993306f48ee4c59837a0b923a1cd4d18b21d0c8fb8c98a4db08dc9408810a3ef46c403e865d0ca21ab40d986cb24da0b94944827501ca4a4264dc66724e905ae03e86af0d420a1414c80b701c205ac8cd80f503451d0e8fb8c59236201f46a686a10cba1d0c64c81c9036605ac0c682bb05ce27645de8ac9101a1db440787411935203617e83168e87199c8fb8c59236201f46a686a1193207240d9816b031a49d4408880d0ffa203c3a1876d2526326c4c0899305f20c4264dc65d0ca208dc10d82e523be326c09b8caca52729fc548927985ee0c428b6d16d0e8149ae17b830ea3ef081462c807d0d42197464c81b302d6063415f4d5785060942665c82d0ec3207c3b04c9998b246c46a6865d0ca2326417082e3037a47da64ccc591a9a32644c0899305ee0c3c35089c713021abc355876b0ee6207c3ba8761106a0bc432386bf0a5614b42b189cc993346c403e86a10cba19443568c99028204ec64a926b199632b264cd1b100fa1a8432e86510d5a337c65281371932491c665d25b01ea0b940b78285016e355c14c8c61856e09da62ccc5918c1325e3d187670de5316662c8c971a9a333466582cb198a08d493c46f18e9a1f243785291850a0a82946ccc3243f03841348298998301ec0708269243d31666658c61251a330c62c8d4d05ce33044c0899313b20bdc1879275251f49c43b64cc1820e1abc09b8141194633040da8cc901ca077c0d0826905454a36083865d2517081415f528983f20a2c1285287850a08aa942c68925071aa4405881f10394a063fe8742a35f02c48d7806e99df33bc652814718bd33be09f813d18c532ee65d8cef027631ca93cc2b7198549de1449256a4d318ac65f468b8cce11d426685030d15468e14291a29a9b49a46a682b7060a4a026a6cd4d060a49bc64e9277130149d633686889a9b49d493c83051a9a49bc15b8c9d24ee264a93cd2750cba49e415f52818cba0afc328865b24de333467c812301ea466c06180c9037e31ac11a8d691a1a13042dc8230a4f30c14468899324f2333293fc82d0f73207c3dc527d876211aa93cc6a101ea491c0b6926f031a339409d8c6aa4d319749348d4ca4eb0bdc93c82a505e21d943ba8835060a49bc091927522f149ee328865b097549e61828ccd00fa49bc09186a112da49d46b281bf02de03d464e9277826e31aa93ac6510cb614ac25d5191a4b21d7e3af882b232149ce8c390fca4e3203c406526f999a46c4658526da3be47a2935cca3248e32523d2c81f0f4949a615d92471995499e1ef8d5ca4cb0944690517f861e45fc3af52639aba10e46b5526180fa093c12680310192466a92fc1b30d9546c60dd91b0a4b701f4350925aa4bb01f4350803b007a322464e925b81ea06440b65259854a0bc28f0c0df23c1495e223862a8e031c0440c86e0a4ab331c2f38cd2a4a7196c32884c0a4a3114c315524f888e033a8dac05b1a5646d40d8812ca46310ec21b9230a49b0704925c2cd0619492614a862aa48f03d48e551ad816e02f48d651bb80c207048dd5229a452328c0d38ca4a48b069466d81a70352331c8d88caa8e8f205c3a352438d42349c8ab8d24a4831a841ed922b07c248fe01d8088a47b07bc2d28222a477201c39d523981e247d291bc7330dc7201c3715235860a0b0c8fa523380b6049a918cd1322ae34428fac05b23e948be415875ea45b032c186522b8d4202048ab83db191a101c6ba5229835206b466052279a2616946b946eb90321baa912c6a1198a334c2d2915719a1443e32786a9221e2002911c6bf10531aa48878828a44343d43ea521f809e026290ec1a702ea02c4044921b8dea)) (q (ReplayFast.packedGroup 6 0xc6401a805907364ac41c0521d8e7a10f490bcd1b1ad51c2609d8708a41b31dc65752098dc61e82310c0671a6e1e443108d46a39b1b4c1c24d6f88721a846b7843f239947fe1ac859ea39b10f40dc8c8a9a23455c6c04d0f80ce4a5c690816b23de032c05e80590d4200fc0f6801904860c642f392669a0304ec8d14cf5a42e35ec21a8d8299cf48346b24cc38dea02c2654d1411ab9019e06580c90c56019a10fd1571ab5019e10f81c100ce328e6b582811a19019e10f81c11ad6087c0e0923100ce3592645d1ff1b0105de0f982351a01019e10f81c102ee019c68680c918af08d467b406782ee05ac0338cc882ef10fc62b816b034a032c05e80590d4205dc3a18cc5191647bc66392550162179c8ab83df0df2489466883190652201c6678783256d322e0b58cef046a330a0bbc21f036a0704672843f18ae069402c80750162019c37a88170dd2087c0e08075019202f4690824d253e094c6888c8880cf10fc62b81a500b201d405886f9100e1e0c37b88190f1e1d2438e86f5102e1ba410f81b50382032c05e86a102ee455c1ed83df07c20c64651832908ae45046548c8b00ce32340ba9240991701d46878c81008205d4044406780ea01642d2838100ce0e6c90e8c8a9953016466c8ce919ce32962d292b6994702f406586a1043e07040da843f034a016403a80b10dee206438e87490f1e05dc1ef831922ae1be44038783194633646768ce9073e4822651c21f036a02f435080cb038210fc0d2805900ea02c437b88190e3a1d243c7817707b60f848ab86f5102e1e746b08d5b0a8e0e7c22f417780ea10fc0d286a119ca343467a8c5b1aba138c2f38b6104860f2c1e682eb05da1ae40bb4c57843e06d40e0877781b2339210fc21f019202f46548777195609440f98235194d1dde10f80cb019249a410f8ca904fa48c465e92a7239a05ac651807518ae069406480590d421ddc65b84e30bce2d8435c82eb05da32c48ea8ca501b202c437b88190e3a1d243c7824307960f340bbc607002a0c8c192910f02ee057a3bbd1cd02d6328c03a81a5019602f402c86a122ae0f6c1ef8cb507c200cc011831906521694659804107360e043bf87810f06205c40c88070eee1b2437c834b003202c424580ef01b2034c64a8ca518f6064c0905231843e0714906c1c31961473606480bd03d607bc1288caa9adf1a8421c843d2565087e10f8d6ea37f179c690421f8192087c8ea80b701920a8466f51ab837207146724d6f816e03241508d369adb04742524c6584a6090239ec0cb019218aa384c0f100ea1cf40ae421f843e0b0c1828c650e5e1c2401d803f191233e46608d368e1305ac66680f1027603640d2805900de1b7c40b8709024d33d606480bd03d607bc932472f872a33d46b0872f1ab20e9c6b14cf58752358a397c16b199a03c403a813b01b2069406580b700b2049c38488170dd21cbc67a81d70a7a11a41f08415247e322267ac0b7017a05cc0ba8c9d1912013420a809a98cb05ac1618305199a03c409d80d9034a01640b88c6503ae47343994c658d5e07240b5819f05860c1466680f10276069402c81270e12205c36f8c651ac60e5429e80cb016e152c6b083a708d210546ac4c658d5e07240b5819f05860c1409181c70a5604ec06c805900de00fc6b78d368e7b473438f421f827603640b581a5016e032402c8c650e7a331403a91a30e121c3c40b87f30dd21bec10f80b1235633d401f8d0705324a8c1298d6d190146ae0b58cc500ea036405b80c91a0e330414c8c8104a6344601d8d6c843f48c410f473d82d602dc064873d0542332239ec1a50276036402c807523461c3c3f986fb0e7a4aac11a8d109adb05d40434d11834a032c0648cf703de09f40588223240a168c3178d4898cb07240b586af033e34446b680750d5e07240b5819f00b204ec0d28d6d234608d438688070e3e03c40b88c6502be138c6b78d43038a34da6b7c0c9243e34040e28cf89adb05ac06482351add319609d81a500b231943f9870f025531960e4813b01b2048c3728d6d18c935be9468cc89adb1bec35781c902d6067c06c81a50196032405e80590d4201048d5915707b6450420680971ada35bc126842f1a4609f405851ab807e03248d54c658d5e05ac0cf819d01920164037823518ca46ae67f921f1a79319606580c9017a1a848ab83db081a319490f82b7241a34da688c6af039205ac0cf8171027603640d280cb017a01643508cc500ea03c48d187090e1a205c40386df0e3e057c8d58d1322ae0f6c8a0840d1a223454687839f008201ba8d5c4e3043f34640e28d0c82d706f410f8d0d037e46c406580c9252e496c6c491ab02d5362635086510cb601dc03c91bf1a4d05ae94b81bd1a424aa40d981bd02d604ec672416b837a49749568d89255206f40d280cb0192030c05e80590d4205ac0b68031006603ac1ef81250e1e1fcc37d8785016209fc1168d5d1ad6168c2e0920b1ab54ab606992ac82d706f469b81bd034a032c064805902d64ab495c80b104fe18ac6b552b99b124aa40d2805925721be2956c14d0e8606cc06580c901b2036c6768c7d22824ab4675416b82e206cc95d825302d54aee0698d892552069402c80870dda4ae6403870d0255496e0df81bd1ac9362e06580c9086a10e46bb8d8b1b1b17043174d899b1a06fc161821f1a32) (q (ReplayFast.packedGroup 6 0x93412880cf03e61b1a632c029019d1dde9268d5482ef09440bb8d188e5f113431546fd9aba0a549268d508d8f038c13c43c580fe0a3c12880350d4211341ef416b851e18aa0aec07501b60e7c8f1404b809606e40da927a82a735946b08c8909c632a2033cd2b190634a427191411a4d012e02580d900ce054c63b8ce082a71ddc025c06702d6032c06486a102a6012c66891571b1a48fa025c15302d6019c94b91ef034a032c0648059009605740da81b70372056c66780b10dee206438e87490f1e356c6c686fd0d42356c8ab8d211ad632c4078816105f60bb462d8d651aba179c91883cb002e0c8c19285130d724904121415d8096054c0b58067252e47bc0d280cb0192016435083c5038a070c0ad873d0d8e05748ab86fd0e3a206437b926301611bf60af80f119611b1e39e83c5038a054c06586a10d8e1bf4384d15724c51bf66bd8ce919ea10cc0ba922a8d8f05c4363873d0192032c0338153078a07140ad81c3009605ac94b91ef034a016435080b10dea1bdc40b88190dbe1e3c6b58d5b22ae32c46728d5d0e5e04ec918800900dd1b1e39e80c90196019c0a983c5038a056c0e1929718ca32d21e2c067252e0f1439e80c90196054c0ad8d1b04fe188663b8d1e878b1cf40338153199e012c0b5929723de069402c80b1078a31dc0e08d1b02d6019c94b91ef034a016405886f710321e3c02586a10c421b1c8ab86fd002a03c49188cb68dfb33840b58067252e47bc0d2805901621be4403870d24b51b1e0a98d4e8c43019c94b8d1e878b1bdc40c878f0e3a47bc0d286a1078a057c00a8d211ab635ac8ab92311ab90f1605b80bd0d4205c46908d6b1ab633948ab817302ea357464e8c890bce01341e583e101350efe37e80b08097054c02581b70372329a120ccbd09c632da025c15300ce032c06486a10d8e07140ad804b02ba455c6c6926282bb07140a98d5a82b7090413f8d5b1b1a35aa025c04b0d8e070c0e2815302d6019c94b91ef034a032c06480590d4202c437b88190e3a1d246ad91571b1a0efc0ad815d002603c412391f1197d056e36386f9100e1c340e2852b034a056c6738ce4877f07140338241a52e3482025c6c703861c2439e804b1ade33ca025c067252e054c63280af02aa055c0b8862102d647bc0d280cb016e01640b98175009610cc21c922b196e327c6478cc1235a33fc12981ed04821d2c403870d024d012e0ba80af02aa055c6598ca1192610b41e283bf04a609a46c38b4b048a340c025874b100e1b32632d243087234ba384c6c7038a019c94b8709251a1b1c0b58067252e47bc0d2805901621bdc37c8819100e1d2438691ab02aa055c0b881c30c4205ac033929723de06940b98175024e325463d8cc118c932d60b58067252e47bc0d2805901621be4403870d02a603240618d2519b632ac09d91a3058608c42dc8d2c8e13054c03380cb019235e431746c782a605ac033929723de069402c8709199e343c0e38d111a3609fc05886f9100e1c3465a8cbd0d8e33c265ac067252e054c384816b1a1e071c6888d1b04fe333c8f781a50d42138c65a915719d6348c65b4cb582a605ac033929723de06946748cb51a4704ec8e94d1180ce05ac0e38c7702a6032c0648d8d1a9d343e0a981c1194d333e06580c90d4218ac95a8d771b163442659c6a12351329e3508d5b1aca455c2718d5c8e13490c2718d2a82a705ac033929723de069402c873d243a054c66b8cc7194e09fc05841538e7a019c94b86a1199e054c3848b61196607146908d6b24d2179c6ae4cb38d42333c0a9870916c2480439e816b038e185468d4709999e054c90081a500b2343c65981c523561c246584cb3999e480490e873d02d6019c94b91ef034a01640e38d1b196602c413f8d2301e232aa659cccf1965343e6679201243a1cf40aa8d0f038a348c9324ccfa4020dec667415382a6480490e873d02d6019c94b91ef034a0164912920d01624a8c929520da40205ac033929723de069437b88190e3a057c078920d19614896900921d0e7a05ac033929723de069402c815b244a02c469192a3838a4a36690827f1ad5348e033929702d6069406580bd00b21a840e38d1b04fe336c6558d2b09c6049c693870f07be1fcc18c83290f0a0dfc1cd8d22a44b069437c88070e1a32cc29581c52356339e0938ce699671be4403870d2402019c0b581a500b2071c63b8ce119661b1e09d86c7234532ce900921d00ce032c06480c3017a1a8465e84e3196e0f7c91283291965480690e873d02d6019c94b91ef034a016409181c119ce34846b5827f01621bdc40c878f24d248046ae526982d6019c94b91ef243a069402c873d1ad6348413f80b10196032406180bd0d42499e1ef9225065235620a9c37b0ca2196c0a99267036a06e426052679a1e071468781c124a70dec92952659a1e07040338c77243a05ac94b91ef034a016405886f9100e1c34670925b824e32ba687c171243a1cf4310816b00ce4a5c8f781a500b234846b58ce504fe05cc0ba80b1193a322437b8cc1235a206467c82530d921d246874ccf8372494a653d21d0e7a019c0b580cb0192030c05e86a1247e0f7c9128329199d31966558c7b194e46b40f68c64824f016409d8126a4ab02dc064829ca483181c887523f80ce4a5c0b5874324aa335a918c5e70799489637c88070f06) (ReplayFast.packedGroup 6 0x169439d8d0d04fe477c05881a719b1091602c815300ce1a84025853b0a7a0dec94e9217073e05541ea843d0ca219642e78075048a486239dc37b0d42489c2d2808107be341401a8d5687ab10f41bd86a10dea1be440b88070f3a1e0c22f837f070a0f8418c83d5244d05561cf837b02a64a7490b843d0ca219642e7807500b20c7c1bf8783100e1be40aa824582b202c413d8281197d055630b921882a7012c0668067089e339c02580cd00ce11140a983091ac1054e033845302a6327c0aa41778df2201c3c1839f00b21cea0a9c067089605540a98d5d18ee35420a9c17700ce114c90b815304fe02ec06680750bce091430b8b70848b168c1208781053a20641298749048905de033844b019a012c0bb842b00ea019c229921702a609fc02c815901621be44038783073e1cee18f837e82ab019c0a9844b019a012c0aa817700ce114c328844f0cb2173c90b80cd0096179c5b885a5197905560338453242e054c13f844b0856033403a804b00b2056405886f9100e1e0c39d8cbf03de16941208223196a35720a9c06708a6054c0aa92970f2234820aac06708a6054c90b844b089e10ac32c86510b9e05540ac86d3994a48620aac1550c430a04683415382a64a5c3108d2082a7019c22992170896113c222842b00ea016432c86510b9e32046788b4902a61b3c6908d0523be0a0467492450da5054e644815323be069c63e4b498d5e1ab404183e9084a2d2c30f8b48990310ac0668075009605640ab8d13199e054c36783091a41054e0338453242e112c2158c8302a63202689c06708a6485c225842b1a4e344c0a9c28102a5333e01d831f07d2022437688070f06333a679c063050a033a387c37b0d421964328929d0b9e345488e8ceb19e633642f3870e9a2b35f46c385e7194134463508cdf223a350266dc6a11a22447466d86cf18f9344664886cf1a5132861bd86590ca2328468a4d0f874a117a681c0810d420f7c194802907b61ab41428c65019e03840f44d018526363267fc2850c5533f61d08d7e99e3489c90c47e98fd2207c41686ba999f01641cf837e82ab34f403a805901621be44038783063e05541bf83a11a2d055618f805901621be44038783199d054e03f807500b202c4033804b050633bc367824d04a2094c01381eb02a632340aa8d72991b1abc35086ab089e14ec06780e918ff03942b441558dee206436486f5102e1ba403a805919fa323401f815482a701d402c80b10dee206436486f5102e1ba463f803f046a344c640831f02a531fe37b88190d921bd440b86e900ea016467f8c7f063e00ec0a9c153010d33a602c9210999f16941c34ca7852618aa650c5cf0e1f16945b846cf85064a7a033c0671aca019c1e0cd4302bb012c8ee41559926021c1e0815382aa0062033c15d00961c3c367806701b2034c06d8153052231ec3c8406782ba1b3c0338c9f8f2234da033c15d256a01d40d780670e1e1b3c90b827f00b202c437c88070f061bd440b879d00960a146328ce91ac231dc6a94c9581760a82367c70f0d9e325406980db02a60a1c6504c9582ba1c3c367921701021a8406683df06520c6413d9157256a06bc03a805901621be44038783192a0a1c69d8c9f194b16946834c9582ba485c02c8ca71a1a32946ac46cf8e1e012c36780d901a6036c0a98ca118f731948ef8cec8d9f019c0ae921704fe1a843879157256a06bc03a805901621bd437c8817100e1e746678d3b0e761e0c04086a10d9e31ec88c844107be0c6430b8c94999f057495a8075035e019c90b827f00b202c437c88070e761e0c37a88170f3a1a843879157009631946678ce98d42455c02586cf19cf0c246ad4ccf98f635d265fc04b197b0c246864cb585860c32632c0810d42319263dc27f0096016468a8d6103de169418682c30445319622080e918ca0f7a367c059073e0204350852d06fe117c18c83e107b9019e350870f22ae012c328865b00ce4a5c6908291061a0b6c26040678d9e019c14682831a6d019e367815d242e1c3c025806718f632a61848ca298f71a840408251006a0f741f081f3049a094c32891570cb2173c95a81af00ea016405886f5102e1ba46498c7b012e185430b921902ae298a367c70f02ba4ad40d7807500b234bc6828d21050232d403386cf195132d669082871a3932a6386804b061a0b0c8da8cab249a347a650cc8722823502033c0810096034406980db00ce094401380cf0882350494f8c90992700ec0454c7b990208d463f470f89c61c3c6ae82871a791dde06c8c7b19d51c3e271804b02ef0c246ae415d82ba05dc387872e82ef0574387925702ba05dc387c2891a8505de0bb862a848310b402c831f073e0e020bbc15d1b0a03042288d771aca05dc69582410eee47ca120c04b061a0e7c0ae8d81063e10b402c8c930586360421680db00ea01643c18785100e1fcc37c870f016209f46a18d1923be0b6c6788d010481324e1c086fd8b4618a20bbd28902ed05760ae86fd051209ec06680bf09c606bc03a86a11926455c1ed914108020f7c18c8c870c4e168c69d8c9f80b210ec3678c94990f034c6434c9580b21e0c1c0839b1a71324e1448d3c82bb1bf4144827b019a02fc27186a11a7a455c1ef83191a82057469d46fd8c56138c328865b08a2113437e84c098f7477c69e46c780fe094401386ad00fe)))) (q (q (ReplayFast.packedGroup 6 0x56e1f2815300960a1418682db029e4a5c033807500b2056c68d871d078211142258d291afa09fc12242ed87ca054c0258285061a0b6c0a7929700ce01d402c8cb91956319413f8cb7048b02c419186fd0ded056e1bd86510cb60bb20a7c153050a018c033807500961a841ed815b035a32048ef80e50da632c406784b100f602044528d5b191235740a78cce82b7056c0a9804b050a0c3416d82c318ee477c1ed9297064a09120adc3db02a60a14031806700961a841f2815b194e485c6b28d5b22ae3234175c77f1ab9056e03a805907b6054c14283e502b602c437b88190f1e4a5c03386a107aa316c69092171ab6455c1758d5c87cb0f6c0a98285252e018c033807500b21a841ea928d01621bdc40c878f1a42485c1918d5d0102499a1eac3db19fe054a192c07500b2347c13f80b10df2201c3868caf234604ec6704323863e48c2176c45309810bae2f383d516c20f2c191832505da0bac35c83e507ce443a38ec52b24a51b4e0d78d6487b702ec9488153809647740a942458c56485a10fc66721f1054e03386a102a610ac94e926307b6087a0a9c1531ac2019c03a8059048a35943698445034e4a7465183db0162356c37c84b1100e32c43868ca0848b054c6b080e918b6343403380750096016435081af048a4a74651921701621bdc40c871d0e921e3c1ed8d5b00ca455c6ae877f019e0a0c69081ef0bce48c45b0824307960054191832505da0bac35c860702be144c887477f8d4201fc8df890887b7485c3c18d0c848b054c6b08d0d00ce1a8432c86510886111c6ad85cf242e09062d2877e82a70f6c686815300ce01d402c8241253a328c90b82450f071a8432c865106f616942e7877f8c2a3102120c06700ea113c229844b1ab6485c6ae85a5063e09041ea87098f021bf640c878e87b710ac2178433085a4a74659417780fe0a0c067416181020f6a0a9c45700ce01d402c86a102a6058437a8d651a1a356c0d791571aba4a74651921701621bdc40c871d0f1e05dc1ea46f58d4210c42168c8a82c3054c033807500b21a8406080cd0856359462d8d5b035e455c2288d5d1946485c05886f50dee205c40c86e90e3a1d243c783d50012005400b8323064a05840af82fb0dfa348417685e704860f2c35c860707ca443a37ec6cf049a322412983e901150f5691883c71a420fa43678c8882ef1a848ab8d5d00ce01d435786ad0632005418e815f1ab208d40b88d6919f20ebc2ca8057198210941b9415380ea0164217839f02a64a746518d65035e02c437c88070f060dec1bf838506320c7c63e92271b05054e1cf842f00ea01646b28d0d035e054c90b8ca30b4a47320a9c0cd085e019c03a8059089a357418f81530dfa09020a9c7810f062064403878f0df20f1c05883e904fa054664486cf1a41019e025806702a2036406d86d323ba34420a8c0670e1205440a9829124a21e420a9cd3702a31c240bb86a100ce012c0a9853b029a1abc142870f02a20c3416d83d501d232ec679807b1086067c0ab883887ab1abc355856882a3054c0a88709050a18ac02586a100ce14ec681926307a91c260bb81510d42019c0a6877f0e1231fc3108d41223a327c2589229240a01d402c80b10df2201c3868d11195a32860788126993f194432d84bd236e353a63fc15d0e131dfc30881510d42356c3848c7e8eff054c90b924902a61cee94e8d3682ef054c0bb8ca7193e054c03386a1009614ec0bb84570d5e1aac142873b02a605440bb8ca7242e10cc1eac15b07a905de22b815100ce012c0a98177242e10cc63f877f0c4234ec2588075029a47ac65680f1246931fe65183d48eff1a8429d86af0d561cee8ef856887ab0544033807500b209166ad84b11962358c07881ad027e47420bbc153253a1cea0a8c15302a20f540bb815102a6019c03a80590efe485c21e82450c421e0c40386f90162069c68846d38d421b4a3bfc15302a21cea369cd61223a33920bbc15102a605dc1eacca7193d05de1cf842f02a21a84033804b02a614ec29e807500b21cec90b86210da60564058817707a91b4e328837b0cb2173c369473b8c560a5469b415186f61a84033804b02a614ec03a80590ca2196c0a88d03050a1cec3878cff242e33d463d827f190202c463f877f1ab932060a681a72452339416d830c98ff0c7c14280630096016435786ab0df2201c3c183870b4608b40168cf301d215a263dd2970ca2196c690877f861a0b6c25e473b82a20a1402586a100ce054c29d8d03252e01d4217862b242e1cec6ae8d2723be0c3413f8ceb05860b6c0d39239196d1cee02c815300ce1a84025853b0a7a0544142839f0c56485c217845700ea1abc355831f06fe1dfc3c18817100e1e7437c845f078618740588159115a31fc679415581c233ca0a8c15300ce01d40258059253a485c21e81550e7609143c188070df202c40d381510e1e33ac672828718f51c3e350911d23be35820a8c153253a485c21e80750096055439d805900ce09143c188070df202c40a88159034e1dfc40b86e9029a1abc35083bd0e1e336c041803b01120f0c6508a0d223a067a122c43d06f601641228319063e31f49138cfd070931f63508b4981020f7a39dc27b1951091621e805906fe0e1c1d085a51a2d05560a9929d242e10f43508067009614ec29e807500b20e7c0aa83d5048a) (ReplayFast.packedGroup 6 0xdd2378c0870de2090a5afc2450d512426196832b0cc92296027826f083a0272421c1af0f1920ae41087cf0a99209e0738468904b03c409646cb83261b2a411c68305bd022e039808a903f01948a444b9897212ea40ec0db1a1d20662958d88902f01e4918480f80be48f2403c43724151ff603992748fe701948cb415b80ca056a093c1a9024d1fb60398c928fcf0ea48a8406f80b201ba2c3c6690b0d0236039808c848701dc121415f80ea057a1c1c05f07050e0602f8380810f01cc04343c980f20f221bfc05f06fd0e1e02f8386870b017c1c2422380ba088a096c05b025904a602d81288257016c095412580b604921e3c079078d0f2e03c83ca811301cc04444958cd6125224cc66b0931125e3358496892719ac249424780ee091a1e6c07907991a2633386888d1b199c34644918cd612422c4c6690b11160e33485828b0b19a42c247e3901e1f8a3adc80f0eb51d0640787408e2b203c38a47d9901e1f623e8c81f10391e5e40f87968ea3207c3a84725903e1c9200cc80700311ec640387b08e07201c381478d902e330a3bac8170f191dce3ba87728ecb1dd43b247578eea1d5a3a2c7750e891cb63ba872c8e331dd438c47cf8fa21f3a3dfc7d10f7d1ea63e887a88f371f443cd478b8fa21e2a395c7d10e551f963fe87ec8fc31ff43f247998ffa1e623edc7fd0fb51b3641586cc8f9320ac3f347b590561f823b3c7670f691e8e3b387a28efb1d9c3be47398f921ce23e3c7f30f8d1ece3f987b28e6b1fcc39a46c990321b223bcc8190ef11aa641386a890432094354481d903a1aa240dc81b0d51201641186a890072084354464f900a193a400c8030c9d1b36400864e80331b3400c46c98d92006241cc063250d1e3e33c86d88f0719ec34d477f80fe45823bbc0e722610f5e04083d6813b01ec04e422b80c608aa1ecc08107b10f7604083dc845f018c117422d80c608b2118c0630461094603f8250849701fc125424d80fe0932127c07f049d13e635084f889f71a8427d44fd8d4213f227bc6a109ed0e4e032839282670184099409b80f6026a04cc07b0131027e03d809e8ea701f4879416980fa05a20b3c07d02cd05b603e816c8e9301fc6ab423380c608ca3a1c04b18e51cee0258c708e3b012c637471b809631b2387c04b18bd1c360258c5c8e0b051c0eb46fb836a1be603091c88def105423546f58ffa1d4a369c41922491b2e06f81de8d8f01840da81328d731834139462f8c1a107a311c53b090213f2310c0e708d50f9e0ae828707cb4abc18443df902e1c6a1edc07d037e05421eac04b18d10f060da80ce864b07c410c4323871a12f2186c04b18e90bb603f910c85d70a3c31742418096318a0b7c04b18cd02c637d80b082bb012c635415b81d2110c067415181d21114067408ba436022a035c2890541019e3f987048097019c040804b0d4205440b7803307be0334120406780ce1d0c0ae806b04820a3414a815a8483012c184806a82a305440aec15d00d701ac69b415b9a7a34742f38d4882a3019c664406b80ce1d0c02580590d420544666926f242e01f40b7925d006603d464e813700d601dc13f85e71aba455c1ef8d5b0856110422582411ac235941cf81b1235d01ae03582831a410546033804b0d5e1a841449277048233346b0807d23b205bc01280f502b6019c9378ccd0d4201f4025816f01ea327409b925d00b210ac22684511aba356c18f815082b7056c067424180ce012c06c80d301b633b464886cb19a9056e07080e5034505461cf806f06fe053e8f286de80d7019c02586a1199a3484034c07d240e05ba033c04b0d42019c0a780d901b601a40a88c8719be35048a0877702b6346c1758d3b08860bb468e85e700d609045ec415b852a47520a8c15d00d334dc033814f02a2056c90b80db00960c341428d6118ca35742f386a100d2271a186c15100ce053c06980db02b635846449217228235742f3830d02a2056c90b8067029e034c06d8d61191245046ae85e70d4201ac5ec83b11ad10c3668692170d42196432885cf1ab6169462043078ffe09163ba8773062d054669b814f01a60542120c3b11a8d056e0ad84470e75056e0a780db1ac1054e8ab85ce829f09040a7806700961a846a0815302b635241758d3b048a110c1768d1d0bce351c1d88bd900da271a176c28d0d8d0bae3c88d071a921a8432c86510d5a0dec2d285cf18822d7c11a82eb047a179c11f8d3d156e450413a42eb9a3a0a3467b4241829e0904217842d048b1a8490142418482053c0ad81530f220c1c69d824500ea053402c8d0705d602c40d791eb0962350a175c6f710321e3c1758d1d051a315a175c6a122ae34f403380750bce48c41e5831d08b234e46a383af17b109060a780670d421964328837b02b6054c3c883070b9e0904683415b82b649240a9424599461884183415b8096033418481539a6e053e033804b0d42054c0318285029e10ac0ad862b256a485c21c824501d2033c3118908848b1a846c28d7d1a0614ea0adc42b0d4210bc219842d0dea32cc29d8d011a0635ca0a7c153050a012c0a7815b1902477c38786d282b7054c142804b0612056c0a78153050a018c033804b048a18ac6b0921701d2319417580ce848b35842218d5a82b7054c142807500960dec1f2830d0586056c94e8d1b05da03c463d827f23e9)) (q (ReplayFast.packedGroup 6 0x19143f485e8a5db14b42fa920d25c94bae1a290f8a5af15d496b52e98d0612da8d4c5fd0c2a15bc8d485e8a5cf0aac08b82bea5cb140429684e4a5c7184c2b985e8a5c3183404b8274a5bf0d541b28036a5bb3794800839b20054b6e7f890050bce403a96cc7d90ff14b5e2e98598a5ab166c33082b8a5a7081c2c452d1810201f428d84faa59f0304059846ea59b198c15d52cb88c615a2964d0f50d794b1e2938424a58b1aa43b29258a58719b494252c180f601fc941c60b25054afe03d807d0a4a04740d043238cfe0c8a752c2551d494af628992858cce4a1295dc80324e21a3295cc47509254ace040807d0a2e4aca95bc02b003a048295ac3c30bdd4ace23d84fca5631ad40cf52af82460b1a956c7e50ec51fee3fd8804a55320143ed8582a54f09d4946c0bf25194a962b78584a51b02cc1505283842609da6accd590bd53b8617c9282912317d430088909d0b3a1477051679e3205e475c4e85a51a3bbc0bc8e849ebf459c4174ee19dc23d7a951c46f0849139e29684e6a53f020403e929d890213f28fbc03b00de47dc3f65291805602f40994e8182f605cc7404d699ad2200a8a4d1490921353e3338d4e9dc33b840bd8e78a51b05cc0ba8e589d1f05e47475289851607e4116528780a20272941c5fb047e206c91782eea4f707fc1008664a4ef07c41164ceb864e33aa93ac3d9169249be28c91d8a4d3038412f809ca4cf19cc35e526581ca498e0db80cea4bb147c20586b6a4b703940dc80cea4a70a0c14e5251888611aa926c5fd23e1492e8838688a48b120c25783330cc9490e1c48036848f018412351758a4245d22c3c56f0b0d490602b8caca47f0bf488b523d8c6648e636b8810a46b1e9c3f55231863e10d41d08d1d9a3a0dfa915ce63027e392269cc4db0ece1b9a123c065097d056601d801787d20222005c4390bce09fc06b83e901121ba43a3877507920f2c00580171a72056412352298f9e208263fc04918fd489e03f828d019d4896148822aa43b123c26b4701874e123c03787010219486e0809198a3a3016c8e8521980ae00da90ac57b24231a0433251ab889246aa907c1bd051a0c0a906c7bf10661ef43f286150bd2482e32186baa40f09b4151c0e101390a6e15180b90535481629380970345480e30b8632a40343d435d51f394060bfc59551f18ada16128f7c7b50fa947ae2a787cf1065478e361851d0d6d476e28e849ea3b3120427c51cd81ea059a466c6150d7922a624f865f0b310de646688a900ea01e403b82f306f21d8a8e4c47b232546fe23d849e8ebf0bdc3af82f2a36b1dac18951af85ee0bca8d6c4530c5946ae1978392a353160c492c7d90fd50de63f2892486df0dbc0118378a34720148cbc6d70c714586071809ca2bb0144206832906e14546330859ea2931ea4410513d88821882898c6c30d6d447629685010a9d443628b847b094134f62fb8d3ca1f31e943eb85830c921242492c9251af317d46bc50f384260afa760c367094917b62fd881b0f9217b26c6c68305c1362e1b08d8988f2128a6c3c8050fca17ba6c2c51d1b0711e425042bd854e0af26c0c80b0d1935fe1b3859e9afb200c6bdd2711935233645482f7119935e630a85ec9aef1f243ca4d7586c245726b9c579006d35be29684e89ad71ea440986869ad31e9c2494d6586be10a26b1c28d0611358640586869abb116c1fdc5ff07f5356e2bc8577006d35062868d409ab31f2440d4d5788ae15326aac47b09ed34ee2818d3a9aa707740ed80ce9aa3047415f4d4fa5061a1a6a3c1f3049534f603c80771a79350e93887ea9a8301d403982ff03a2061a69ec56f0bdd34ee23a84ea9a7301e421c878c9a5f01ec06f80ce9a5b146427e4d2980a2026a692c16116920ca40f4480780b6201c8a6812c9a4705ec0434d218a42068a68fc04107360e0468ec14f00dd346e68c905b074e414a68cc39b0742415a68bcec70b4a3b0268ac1bb01f6059a689c60d084d1d4e27887528acf02ec05c862a8ac3159c35985608e63021c39881d69a2306ec0994d0f8902145429984f69a1b03d40d9818d02cd1bc613e81ef0de1341e072920e9a0b06dc0f34d0381d20a722dfc5bb0b7e1992680c57f0cc90a7e143829e99ff0ccc198866499fb44940f14cfb850e33b267cc90906e133de221839299eb11e424f4cf3850e039414c4cf1854e0ae2676c0e9054133ae1d7839299d301840e080ce99cf155c0f34ce18b2a178a66fc03b074a0fd466dc06f19b347dc0444cd5838604ca667d173061d33360e08287249533261448298878301841e04cc38192077a65fc27f242932f629186b699730a1c1504cb7850e07140a84ca9838a32a265ac12101ee0ae2659c479232532c62a5845e995f0c6c1bf47318dd61cc2656c90906e90b7628786a885b30b7416c866499530a5489e4ca7a46e075a652d1fb2465328e077810a99430fd40444c9f8a46128264ec54b03ad324e6b892329923110c2344c8d817233ea137c26f0d6d06660718199082e026a645d22f1035322601a8372990f07d410c4c818f1a476a63fc48f021931ee14a862c98ef48cc952815e98eb12b440f4c7388a231c6193839298df026c36981e498db1dcc3544c6b836e077a634c5fd0fa1319e19383af06e931962ca837498c745a42724c5f8dda1c0c0854c5d81c6105404e4c57864e) (q (ReplayFast.packedGroup 6 0xe841cc8e0a9e5707442a845a78e1a169a78fc39f21253c161d490869de71734721839d1c7d37ae85d83a721a124461cd83a1218517361d085cc8e1b14ac12345cd873e437a2d3c395018a1c342d38f051e5217341cf839b074237ac4888ef3225a15a2779c395073e0e6c1d08deb1e52012c772c0c7018a02d4795846a9bd73c7c86085532179244678285cd0b4e3ca4488804b072a1adc76c8d1892230e841cf90628b9b1c342d38f051e5201947728deb0b9a0ea448890868b9b01946d7804b072a43241d285cd216d3b6606380b51db13b9678285a70e1a3b942a98f2900960e5406380c5016a01942358ef31a363cae899829c9de702d41ca80c708d6169c3868f051dca154c794841300961ada772cf2900960e5406380b500ca433c1d383a92172432c7798ee49e5303140328f291e56155482e4f2b80ca4cac82c83a920b53ca6062839f07423c8c2aa932b20c53c8e83390dc9e0b01947828f231e4f4cac6fe4f239e463c969958e029e470e749958e009dff1b7464d45cd9e3e173435b85911dfd1736014801b0b993c7e014801b093a3c7628f83709e0b0e5406380b51e0a11aa783ce37073238ba782c5a7048e3c142aa85531dfa031405a8f070d6e183414e8e029e0f15542a98efd1e0e448c03280c5016a183414e8dfc9e0f031405a83990d6e183414e8dfa9e0b104c2d382471dfa448a77fd33b267a176277ec0c501860c240ae4ef38052006c208849d06e13b9635b8ed9882611aa6f6c5032571244615b82351fc917361ba83710c1237b22d3ced90b9a3bcc772839f074224441ca80630b4e4c7480d4ee59de63b642e680631dca37bc2d38911a67624422d3d337122e169c2d2868724022022779ced90b9a4cdc48b8395018e02d447d84c91de63bf4715839708de38f277ec5cd266e245c47d84c906761a3440588090f4a43d48c384949de7173499b891711f6132476c8395018e02d41cf8ef31dfa031c05a806318ca3caa779c39b073e0e5406380b508de42f276dc2b726ad3b6638680651db2115c6f58ee51db53b6638689271db13b962e6933726c53b660328063210e405476c8e329db738d48448ed9856e08d476c4deb80ca018c80b8deb20293b667f383a91fc936be86683a921a11c3638680651b5e3b649aa8f249db301943868daf1e520e544938f27074e3c740328daf00c23b64793813f0aae3bcc014801b1b0a14cc1b88edb082a3b940cd93651cb91c369b083a11e5a4d842e6870d00da2142386c39526c20e6c1d0839f0e193b6e06380c3016a00940b486f71a411c360318d850e1a3c1c7918c65046a3bfa386cd8500c614cc3868f0526b23c7a386c70d00c200a400d85550aae3c8476d8ef726820dc409d8415268a398c0cd8eeb26cb05d441b536390a2135448b5361818a02d41508da8924f0e5498e45cd8a7a173422e8395018e02d4032892708de38ca9afc56f0bee1612493c5cd072a031c05a846f124d4d762ba859a9c83197c32984bc9bdb009400d91130241249e22e9337018e03140318ded1c7a133c9ae89270b4a18b472053578bc617842ba859ea69b15b42c14f2b88de3fa480d45cd9e560e842e6935708ba0e5406380b500c611bc80d82b71fd308d47f44f2ba66e4d3422e8395018e02d40328f2aa6bb133c26188ff267719fc99d4f2b88de432277ec46f21bd173622e8395018e02d477e846f1e5517262e686530b913bf622e8395018e02d40328efd08de3c929adc5231b053bf622e8395266e0e6c98e8f1f0bc6018c78285951df94d666328efd846a3bf29abc45d072a031c05a935700ca11741ca80c7016a0e842379086a6af11bc8494c658052006c6324f63a6ae3d8c0bc8e88a6af05ec0b98e7ca6ab0ea40328f26a6a704ec76d535180ca018479b81371de53b0623c85231d814d3e33686baa69b133c2688860a69713cc29d53498c1a025c2145347863e0f1a8e9c1ad23a54d160618025222605a26e4c5170d6d368e6c98da51b1e05d46d14d93a68a364c0bc8dc8a68b05ec0b98d908a9f14242a7434d808201bc1a687790dc14b4e30292d2a687140491153418052006c2c88374a67f182c35b53238cfa0b9c9914d1f8636347a7fbc06500c63fda99ec67b267537ae0328063073a0ea46f55335846a380a768c0c70186019403093350a7536e66dd81391b51369e03180611b4e36e40a28ed09b4f018c09f81391b4d4cee032806108f212f2833cced20cd4ce63bc834aa0bb33b482e5337848e031c061806500c214ec33d9335890212f2999ce11027a36f2776ceed0276050476a4eed9dda04dc79951c78446471c0965331a2f24cbe187932d8ee620d2995c0c5016a0a82994c51b0d6d4c9e11a8fd0a64b182c109915105714c8e0318061054e0b8a990c2351c7d4c7e2ba85caa63b031c05a846ea6371b943c2839f06fe002403753198a36068a98bc31b07320dfa98ad14507254c4e2288392a623032c05d81e6a61f1034986c32907ad13c62789198a61707ec1154825835a2092984c0df031e0262983c483066e1992982c4f3224d4c0e13e8222a60306448e652ff833e348407a9198a5fb1f943de52fb80c608b401680cea5f3202c3eb85828f6f1edc0c352f788f24bd63418664a5e711f41b952f1868a4bbe2b785828acb14842b252ed890213dc8d584c08fd317d429692ed0c92) (ReplayFast.packedGroup 6 0x42ee2b78d86a0bf17f4629505b8a424bfa398c0d50e613d9e0248f668b5319cc2d44ea581b64c6a718cea51fa51c1606c8704900f06c440345878bee161a6f5c4571c61366e17d8d9a8d9301743644911922237aa3f4c6150fd13fde2fb92f09bb717d49064ca181ae32826b7c0e924a1348e14392649a23010c6914cdf8a0235ba66bc0d719bd20660918818902f10e440b480f84fe203a3fec03b0ff9334e02b8dda878f10b41e34927837e249a668c1bf070d331e02190ca998b149c9a447ed81f63442328c0d30fd90f1603a86a100f2334c8ab8cd100ee331c94b8cc5078a335c32c86511fed416635091d7037a0572278c1bf09e1414e3618782833301340cc4fd7881e099c7eb809d0042008c12580cd07b1406e32484ea9faf02e405d824b006a0f626ffcfd7046a37fa7fbc5a50b9e0de22a6c45b0a993fa603a807908e611ec27589029f8b49c43444fc183e208aa7ded10504b13ed697486fa9f273e4c9714fa588f6476a7cec75104b13e4e8de8f898fee18ca7c2c2070c0a47c27bcc28504613d9e247810e9ec703cc00f803306ea4d6c1b94f5b83e208ba7acc63924721a327a3c66305c53cde36f806e87070c6c1c1409f81c6027a175c44d05d53ca60e2853a9e4707bc9814f1da3e60bdc17d8a149d1f140c7474587868e161a779c5f50bfe17f46054ee58c022aba747c5110a1e28ca49cd1671f0524de49c893709922512428c8511d1e3d9a76cc51d094139c64da8507127138c61cf8f469b5f185c30a8be68fcf1a042ba85c48b9b173471f87e71c8517362e68dae9bd34b6431944f1820613c26edc25d0b2a07cc10c4dc388f613e26e0c1bf2399022e06b84330115366e283918e9b2715f401b43c7863a0f8c1e34d198b664c4a3bfc1f90efd319608184f52331249e225934a906f03cc16481328c5319fc2e246278c4e0334314470f8c2e1af4417875b0fc60b1432585aa8def0a14116462d8c06160a2d3c66f0ada4be4344437d818e02d403083950b4e249c1be862d07420e7c7ad846f06fa249c2d3839500c218b41d0839b1eb20e7c7ad86f71ce2041c3878f3902f6050469088368e1f0e5431683a100c20e7c7ad839b1eb23b6438791248c5b018408383951b8a0e741cc8dc31b823b64316824700c21c3c89149178b2a23ee15382be9097148c25244918a0611d42484753820e36122aac6d50d19154e9148550870f13cc0b4437d872a0e1c493837d073e0e841cd8553217a3c74062870d1e5215a489690628aa70e1c1be89270e1a1d4c2a9855500960e54425838706fa1c343a9839500963b64891485182f605cc741484b9dca34623a9c927073e0e840628f22870f0e5406380b508de169c1be8927073e0e6c1d08107072a3bcc85e838700c2019425f80c701861d4a1c3c063203631947f4437d924e169c0838f25073a0e641be8e29070e18b61ca80c7018601940308029003612fc31683710ea7443429d4387924e3c941cc839d06fa38a42d38139072a3c741c388610d8615a4062912d1c010e1e79285a70272041c2648f7886fb169c7928139124e0e1c1be462da6b64cdc47d84c30992245a1c3c06500c212fc2ab875286fb04e41cc80ed020e0e540328061097e3bf43a985551b0a14cc3168ddb035248cc385871323f61bac3c4873306fa0e1a316c02900361bdc76c862d268a0dc23a9c851266e133c430462d820e364c0cd8836870f0e641ca80c7018a018c6f4838710b616943168e30870f031c05a85a3070e11ac004831f07c2432c71384071b350df60308065097e0e641ca80c300c600a400d80a706fa216c99d867f109612f426184c90cbe075c43085cb02e205cc2e8875306ea3742793c60922251bde06380b50ded3af6200846a99f706c4919492799f63c9c1ca80651e6e249c82d83a920b23b647b1492799f63c9c03289271d793de66c2884a924f249c2ab82469ec7031c05a846f00ca1c748924f47a1760e948664f37818a44b275ecebd07520e9c85a4ebda16e0e948644e89a24a11ba67dcf270b4e01940318ebd1f3a3e9467d8f3704d208d47c94cfb80ca00f474480d31e8e33ec376808704a63cde06280b5053133ee7a3806500c23cdc07680631f3a041c9a8803d072a1c0c11a810d1f26122c7da8fc518ca33ec7de83a51f813d1e03280c3004a05c40b38f629d7b01940308ebd1ef24cac7c281a91e8d3e1603290591e4e169c0a080d9007a0e541d2845d03ae1ccc3818f8500ca0184829905f1e8e3194076848b02193de62d381711f123de27eac51908493e26061802502cd3de60b9806526563de275ec395018e02d475e846e9f0b01947fb82351fa93af679385a71d7a3e140a08107072a031c05a883708d6031405a8065240a105414e8d1a9d7b3c9c2d38141020e348441b80650b4e3c9c7c2817b072a3e2476c8ebd074e3b0a7c4c0650e3a448c1234f8582e605c406180b5004a006c04d8415080e3e1468781689f0b01947c283a71f11432e0bd90ca8d9301dc0f786c8a19703540444f2780ca3c9a47dc8fb099e23fa78ec0290036147478e50c18b3242e632f84a4a127148c23c84a4a10f031c062862ca0fb164c2f150678aea166282ec6d70ee618cc352830e9df708d477d5017847e43b22d4c6170b51405630b92669ad719b46b54fe78cc6195c2604fe59fca38341d3907c9fcb))))) (q (q (q (ReplayFast.packedGroup 6 0x1494250547f8a0a3012a3ec67f0cca364e2bd8d92a8f74f5c01b5479806a0862883c5f7040e441a9d9c56f0bee4eca36ec66d0db951de23c84a506761622a3ac2fd266151ce02b8c86a7374e6c1875471890615ec9e5546f8c2a4a92a32c4810cc9515e2419214992f325c22f4d879b0e1242952c60528c91fae3f59456a20f1a1c88392a4a8db0ba415d50e98fbe1d148744c6398c61f52964d2c90fe951861739460a75318549d447c781621f1c298546b85ce51a62ea9136a8c717dca3154678fb249321d5c06d07564b4aa32c20728c737a495251eba3d61afa35dc6150d764884952520ba41617aaa30c11d0575517e0298324a8bb185431953b185fa4ec2a2dc1371e912b062fa8ac0a8b314249e05267a4ce515e2b785eaa8ab450c97754538a12140460b543fa87e18e2183c3070c711c6638c87d2a8a343bca27d43f061d51362b986770c26512e11085aaa7371dac3a88256a6c311349b047dd892e361c977478b8e2a1db21d5c7dd0f160eaa550caa127354e263349388a893361c2c45447897612f4227853a87f311641fc544585264c2aa21c52b1dfd51062688bd4a87f1b5c3b753598a0611d415f859f020e4d62a1ec0cb08d150ee2419114a873032c23654378c0250d630b93b68673120c1c48338a74b0bf40ea93a50d5150ce33d82e70d3950c62258160a85f120c332536388820582270c4e126c550b61de833b083d50ae8e08780a8530b9c8c554278232085c15f47bb8f761e9c2485415a82a01440d054258c2a4db2a11c3650b39508622583d8a83f20443f085aaa83b15d431454178cfe505aa0dc38d077150662ba859c8c530e34314463587d218d2a0bc38d0b954ec60ea8316982b4ec460a5415833a068406f809ca82718543185411804200d41b84c15982a142c2808bea982b2fb42828c14a42315d49084bbf977e142c5e644e788ea139aa07d3f70fa1502ea059404a81b131426484cd13393b962fa8ee4a817131c2658be08e1f19d43874d6b9ad61252a04c6fb224130e628485031871501e2848503174150164e789a5098626fa951c07b010202cc06092a2908f0df442350e5a1be3f242a390e4a807140460e54018ae6184c2f54d6d8a4a11e46b653ff8af2080a9fec1e7033d4fee0ce81a101be079a9bfd37f084d043608691c303ad4fe619483d88fd30f0c3f453e18bea4f829fbc5f50c022ae29f4c5f527d14fd69fa85f90bf62a9a9facac90c0e304a9f9c5d10d394fc699786bca7df15e42ba9314a76f48f464d44e1993635f440490f509c24eda96bc60925ad4fb60a684eaa7d718542f486430d794fa63008ac8a7cf14242808c1aa7cb14342858a3aa7c70ca41ee53e18bfe180455253df88f24d22560c6010bfa2b029eec04d01314f6e09984c0a7b3142c2808bfca7af1a042be8664a7ab197c32a82270b9d4f4e0838188a7a301541b95363a6c64b8a9e7cbb10a1a28829e6c50b14ad4aee33392baa79719fc3324a8d8bee2a328c1c72b230515262a48a3d0a16296a2a4c5130a1a301a29fc5490a7e45f68be8310a78f4f1c285850d146d4f269e48b8b0a2628629e4c50b0a1a284a9e3cc010a2629529e2c05700a612929e1c61f1f254f065548501155529069e085010a0e29029e0cc150a1a28fa9b9d373096d492e2fb924b25dd4efe30287d0a77314449dc53bd868e0d145e353bb8a06142461b53b98a06142452553b78c3e19cc35d53b588ea452287cc34721f14ece1039108a763140c287850917ed2a362fd8a8ca75f19ec33247a98f521f729d6c50f10094eae28489f49ae716842cd836b1ae54ea6997936ca74f1a0417153a58ee620329d1c48125d1452633591488f571eac38c814aa74319fc1c684b6a73f19bc344539d8c224db2550c5f715414e6e9cd86050c062a929cdcac10c0e302a550c5fb0bf22a829ccc473092528c69cc939b1462142c520539b8a1a144c5f653998a1e14242888a34a72f2e1c2898a14a72b07445af539381c6026a3d4c7a909314e4619b857ea71f11041ec538d8c06169a9c5c32f08920f62122c24510694e262b785f7270f450c2c24fb59f6a12fa9c2c44108dd4dae05c80bb26d54e0e0e881cd13914e0633f85cea6ff2d242208428a31f463c50d494383a2250a9bec03316911fae3f587d925dd239e1be88e691670df4459537b806200cc12880cd16914de606480cb26d54dde0a6819ea6eb0d7c66252fd80524bf29b9c65f0b894dc62418036a6df4a54343536d8cea1af297ec0c71691406e33f84b69b0f1ea43ee463f9b0e18f431f85ef25fa13aa6c3c81b1b0e45a480d536b84a200d45a45369a69635ee6bd882ea6cf197c32984b6a5af0d7c96b536581ce11ba9b1c66d1f8a1faa9b0d30716914d6619d8496a0cf17448335355a37a4d463fb8630a69719cc30b86baa69319ec25b53458c2e2ee29a0c61718594b9623a92e4a6771214332531d989e14b4622531b8bee2eaa989c1090d154c0e06481e68dbb1b7434345f18ae6187c2f852ff88c6157a97cd0f520294bc61af859ea573185487b52678fca20c435e526586d648a610a859ea2cf19d48b3520d8366033a2a9c1d10aa548062fe86a8a3e719b488451f185060a828c7c1cf131d461e6a18d78a17719a485d516784421c3a892c1b303c9437630a821ea19f332c35e50bb8bee42ea865c7c91af1) (ReplayFast.packedGroup 6 0x11aaadac03b00dd56ce05b80cb08d54fe622093f8ab5b007cad655b1837e059aad7c07700ea39caad6c03306e556ae3be86f2ab53295c4a081d51439569e3618568a237070c88d4c9d81ba3272ad2c5750ba2166a0fcc1f9051608aaad1d583046203fc0648132a7f74fec0da819c87ef0fdc12d505d8c2e4054418905d106932c61448c95225116761ce8cb089fb566427e84f90b3a0ca4a1055a18d8644faacfc67b0d39567628881090931566e08e918aab33197c27c84fd066e50823d5c7ab0931565e22583d6ab2b0bfc18855938cc6195c25d5591823a44323e1c53102be47b43e152d988b20d0c31892d90c59518615394608fc31f84418558f890a12f2ac6d01524424932ac5c2fb0fa145ae350916aa6ab4d542f4558980ae4d4a7afc6751ebe45e2ac3c1b302cd1e4e306829a8e9b1d343c95585832205a2ac1c1fb045d550e01e80ef02e603640af954300dd56060d88f38aaff10ec98b557d885e4c5aabdc435063e0dfaabcc0ef034e057a66dc3a707de336aabbc54503561c12abac0fb19a11c0601e87009b87145c6e155738da2088aab8c67b11a555be28587d0aadb41ec2d2906e8a9b142c2a6556b873642fa8a1d1430c5948e691c8688aad304dc09a8ddeaacf185c80a95658bfa467a9dbc601276d54ee337868925f2202297fc51f25fd3a962178ea4aa2f04d4ab254a18a36545a689c0971a25523628f948ca77317dca504a41a7722902932c60d24c94bbe2fb92ee9aff18246bf4d6f876235ba688c0d51a2154c628a9530a96b146ca5a51f98c1654ea8dfc517237d329609c8ca498df038c637442380b647e2210c4230d6a1082ab2c1a91e7134761d2804100dd049e09d8ea5073e452c0938015000a3472ab1c07523a54efe33493beaac319a43e8555f8a0a200a8acc05522b20482aaec05506e1556e1028588a52b4a5434455598512496aaabc5f50bfe304a789cf131c2204dc7a755558a5a45e29fec07d00f64ff2aa9c07b0102109aaa8c07d010213f2aa7c9111c855536097954b897a53fc25d5549825e0b8aa72d4db29c9551e1678664aa8b15dc1ad8598a76b140c28788ec91bf140c9da484991be133c269884891bf215426a88deaa8747b437055378a3654daaa0c1c506112efe5df85090a1e2f02a9fc6810b9551061b69440aa7b358c0db81bd033d54ee2bc820d0b354c0e05c9302aa7306cc8cc5537a53e52f401b54ef9ffe08d4704408b808e022aa17c683285d3fae7f58e43046a407a972c21729dd1eee3dd92e4aa6b0a9c90a4bed89a62fb2a99c2d50cc9095e11f8256aa6314cc8ec552f86b611f4252552da1ea18ec35f4b45968a2d6c2828b46968b14042858b44aa57191c35f533b8cfe4ceaa94c1b7191a079aa93d527184a142c5fa55278a12143c6034e319c6240929fec0b3017a4ff29a9c08126a5549635094db25e9548e5438509151554862848550aa3f14ac8ec551d8a12142c5c3551b816602fc14c551981ca079aa8bc11302ca0682a5ac16529694bd624092f4aa2b08fc177543d816e50f2a89c0570b310a7e646829e9943011c650551183e6093aa87c1bd2331491e0cf81a3248e05729a9c329006d37161ee85770652167a6d9cdc51dee4d4c6d9550d8442308279cc0ed24653716a858dc502823ce2a85c135026e3772a84c28d04a1541e2f38242a39700c48e5815c866b0cd41eb53c38bf24f0aa82d4f928775394a1d550385fa0c3aa80c2b707a953fe2278392a9fb0e9411d54fb85ee4962a7cc2a725e953de17c9258a9eb0f4c20f54bd8a3612240b294bd284213f2a5ec51b297a13e41ec8165228953ce0b184f8a98f531c78c54efa22a537ca7754f18d02536c33254ef82260aeaa76c7c90bd553ae07681a923a153a61939314a9cf0c9ca6f54e58d064ceaa71c59b0cc215dc2bc82bf29c3044c01b54df85520aac01b544186b65102a6dc2ad29b531760288c5ca9bb032c1c954db855e00daa6cc44508d1535e149822c979b535c4cc84d31799535e26684c51339510608e94d2a81741cc2a58fa8a80b502ca0294411849535617b86bf19960bcaa69d2e7057e0aa401b4ae595ca187c57154d18d0612141578664a99f14948788037022a1282a66c2c1057e0a9c17454cb842609e2a64c097258d531e7aa81371c394c9e7f993271bed53160cb86b6a9871d6c41754c18a4244c2a5fc0f701f219926b2c5271ac9344e2938d12a97b146c27b54bb854a08848ad54b981fa12f2a59c459296534fe69f91a2811f354c067808f20b552de22c83faa96b122427c54b38bfe468aa58c5ff0a1e445a9a7c5ff250935ee6bd934ea95f006c014806506ee0ed2238c61508e152b6336924a9afb19b4334924b091a35f21e7d13b1a4a0f3c39f4a95952a1324266894c952b2a5426a894ea95752ac26484cd134552ae5e984d5137952a620286b6a94f0d14a2a4cd5897a335425b54a5978e14145ec54a3847a0ef42f754a18ade17a2a4fc2fd25095276281850f15f1526e281850f17f9526634085c6a20f19b488345a78676169aa43c347290d4d463eb9350a92f0bf49d454958c2a518aa49c61527e1524617482b8a91f4cb435e42458d4e09149b646d98cf21b0c36c548d8d864b2aa45c82920295226a4485030a0a2fd2a44cc1d0a1e2ffaa43c345179152161a292d2a907119423080cea903)) (q (ReplayFast.packedGroup 6 0x395c080805b1c96001c72e8ccd1c92009472a83db1cc2040cb268e4c8207395c8968e5482030094015964701a2594406784451cc1003e018800f1ca239641489645001e394472c8291199a39240d8964901d604048fa80772819040601881290b4608b2007c1011caa001c72e81031cd21694b1f8ccd1c9206c4b2480eb0252003c8fa41039caa333472481b12c9203acb2382892cc2040c8fa82c306063962081c03100ee596a02dce55020639a46668e4900ea001c72e9649004a00acb2382892cc2016c06780e501d2363c7268e61027610bc8e9405b820639a46668e49035a01d40038e5d00b65924215844d088e0efc72f8e610f120c7cb2e837e82073954b1f8e592cb2001c72e843d020639442d28ccd1c9206b403a964901d60b0c8fa8129800e39746668e4901d60094015964701a259440678e61088a110473288071cbd040e0188e59052250141154007800e04061618e2a800f3334724964901d6001c215844f0892110c7328e5f1cc206c403c965123e9001e72a80071cc200cc0818393004a00acb23810101d2056c927963c800f00cc08183930b463334b2496511cc6363c094922b07523954388914b08461b443728e5100de001c11144238062591c08082850b81040e6c7810322961b942118e55014e0402211cccd1cce0ec41d7922b2ca63982081c103015a040472a4129999a3924075922b0251040e6668e4901d604949158d8e820358fc6668e492c9203ac01980250056591c63c80cf01a203946c78e4d027606a40928423229601d400186e51c9601bc0808103072a207c73345c1acaa39a42e0822cacc70a2472a4e57ac7e3952666ce591cae333472a5661804a00acb2380d12ca2033c2238e60acb7094472945c38b7a170c3325649acb609ec018822b2c92596ab2fc12d229a55eab2ec39f1b1d596e728827d1ca609ec0188250a7ab0ab49ea93d6acab10cc21e84391cc2397472f808102b554ceb2a806e870310f42d2838081ff0abc07f95328a63137c2985659ac8e0c2a927c289249d595e06c814700dd541e13f9506acab0ea473156539a3a396ab28c0db1b1d593e1cb8caeac9b049c6c7501985ee4062b25c7130f120e12b24ce5705963962b23c0b701920a8472a540da81a3962b22c2c304555036a068e52ac8710b4b20c31d0791471e21787a124264c5a007c00d001e471ab1fc2871cb158f673480b9086610f421f84391cc239747328e5f071a455c299912ea433242490c563b887a0e12a06c1f9280b0b2c72b520f8586394c9078e4aa17b13cc8ab4e2b860a396268cc26918b92f361d78d18936f26dc715839f217926de1cb839b1c79133ea028bcd281a135426789b6ac730ae48c5963780a604827d6c4cd09a6307a799cfad1bae04fc7994ecd827e05140a38eccac6b04c4b19c683097553ce28d94f2ac63015c1bb51f781a647da2a9c2ff0aa558be00a837e9fbf3f7c80682351c25209e2ad8826ac5b14ec94f80ceac5708b417255b985fe0bdc4ff44ed873e0e5c7174409881213b4adc5629804200d41ba562788f24f2ab12c6f504b14ed622d8550920b18244824eeb810201ec03f807d010a3a7c73983c302ae22b2428c8511dd5241629183672aa523be1b08cf491db2414477850111d92416282850b120923e63b9927891d74ed447c850511d5588e35993fcac431834889561f8cae19842e254ed84ae08fca76874eac3b180491f561b9f5204ec7a65619817e02f418456178a1a0bec9ca5615a42655ea951c60925460d7caa945538a1a154ab09c17503ad35ce3048d72ac2318549db560fa35633dc212560d8c12166285cc52306ce42e46bf55b18bf2144c3e84d2d8066121c69695b109ed582e5cb850d14295826524850914b5581e286850914855816b0285070a06280ab02ca050a222d3a8d4c429084a0cec1de91a8a8ff142c2898a06a7b34f64a3f8c36a453182c1b69228ac0709dc070809aa91f523c93c5601868e4bbaaffc5fd0c6557f68f287ac829f053cabd55fb880e038c220846aabf314f423655f7885e44ae895957aabeb105469455f38ada4aa2af8c0db1a3951562fb9454a52b19c494a55ef9842134c4dd55ed898a13344e555eb8d020b92a25c677289557a607a8cd0abcf0bdc88b54b9a9723352af2c4592345578e02a94ccabc3081c9af55df9b8213da12bc2f904ad0b5e33285cf03f60b5a644c02119110b5e14882d70455577615482b8abb70a6caecc60b04264d72aebc60b0b35575622c8638aba70e9482b55d18a460d9c24f54e5a9ca00daaacc4532ab1573e2408334ab9b146427b4ffb9c0a3fec11a8fda9b931a846e4410d81da06a408655cb809e4582631c50308ea15bc1a3862d0786318aae4cd850a3a571e02a849eab8b18542f5517f8c121682876c0f501f213e2863c52509490a3e1478250905317d486387e50bd24fac31e8828a18f20c4402863b0d7940668bf90ec9ec3157c07385629de319ac28887d09d0f406486385a521b539ee73d817902e63a1a73dce7b02f63d82775ce631dd605d477b4ee39dc605d47785239a47218e2999c03f00dd3d3e999814702763d3a7a4d5c5028e04ec7a455c5ab8a36ea9fcc40127f1571609e8e02ab8700bc1b94045807601146f055c181e248caadfc0f102bd56f693d8250ab77112c279930cab73112c98655b781d2) (q (ReplayFast.packedGroup 6 0x50ea6bec5f71af9138633384e0994b03b465251d38876474a933c5f724cd514617e94508d7717dc35d53eb8bea4faaa5ec01f2979584e3008f58aa1704e4a8555c185ee0bc2a7ac51929e94bd635092f4a597147c9654d5d8a163572a2cc53d28b11fae2fb87eaa7df15dc9f744e78a06139a9ebc2ad27ad037e06f8d28a3030eb464850b780a6460285ac0d52c253d1e0d695c0883f147c2b486b1083d3af60288329081a0dca71ac4411d7938ce0de92269c5313cc39f4e258caa3d1a4dbce25136e0e841ce83991c51389671a8e25074e0e8c7194e25a16a0ea47124e359c6a42dab3ac51d2ce71b0c2af528b823604546c949438a3e1824231835f083d237e148823090434a2c2c444e589ca073c0ea8a1e89cb250c4c943ed9042237c3df83ed09c957b693c928f2bd94ed628593b4ace320dc3c147ab82121eaa147c1f3051d35ee3088d7aa19307448644f4f8bfe3d3a2a7c1d5098e153ab37c22704050c1e2ff8306a32f45e48cb8830acdb185cab2934aa47b48f434453738cfe0e349b9566b839a49e287cc50f21f1395e3358e56acd30e3433f8479096d599e30092c2accb46fc9fc8d54acc7185ca25c56d2895598618086011005056e223815aacbb0bfc88b540985fe200a996d40923b543268bc932d2b2938d671a90c8acb7185430b8c54ac37586c70456598a3218241e98359084d53ce2fb8605152114e629c94f2a20b0c040428513220a096a5e7c6690cd62f3ab2ac57d04a1594e10994cca6a317f430a935125dd59469648630ac9b11ec29995311a1e0ca4b24cd150971376e2828ddaa817502c83a54098abe50242b153cb8aea4f2a8b9c4bd01e633528adc617202a1f842d5410185c20b8c14881009feb2a0cb228a6905363fd410d8a75054a49ac8b9915a9feb0c147fa8df9046a3f4ab23c305206959161738cf0a5f3195c34d47d5a5f21f52b1fc56d109520de23c8d83093e01541b98033065a0c9c25b84bd038646ec099883702ba4bdaa82c2a72a0958f60fd94d6ac131dac18755ef8ff21f8ca2555ab808e0d2cad5808891f34aec34686dd102a150447c55ed89a61a32aefc3bf0b8d1b068cf86c0ab0b143c911555b856e0b8a093c42f024d550e0d481d6a94f0504aa152e98bee529a921c35f22fd27f6b1992e9025e490a4edc9fd13ba0bdc4ed49fd85fa0be44fe553586020bec54054e780ca539aa99c02100620482661c0b9198553b60188035282235cc1ba54c98232044c6c9548380aa32b2910d22125dd029e26b87ad0f624794399837f015a029c0eb482b887615141bf95fd09ad1e063c086e106fe029c0374111891e04421f6c3e307da20aaa3dc3a72aee48dcb2b51c3828632748e18c7ea89f03bc380542380a6013c0d0540d847e334a3eec3470fb94dc607c9370a80b17ac95682eea80716642bb937ea8030a9ca9a947aa727577c94e53219ab6084c666526d8426534a0b4c0f502d1498e0269392a49f03d4915c1b302d1483e06f91f5809a026a6c7c2130d6a363c8a8d151057d44a6a6f903d82ba1992810cbff0c0e2aea183c459060d407601a824e9f2f37dc81e83a5206d3e3e7c78dd5046a3e5a7f7c031003e08627edc6010c2e37a47c24f4f88b618c2799d0211fde08d47234f13a642407276ac1cd25293ab693686889cd3537c15f484b868e18b21b4c3691095399e2ba85d3284510a635984289ccb0844731c119057d398615382b91b1a084409780369cbf073418887730a261aa26b4c6450a2235a272ec38d263d396ea278632940b0bfc17b8a049caf144472b4e598a22289a72bc1091ad13956220840702c1394eaf695ee815f02bc75641e988c607a26dec1bf233136ae7898dab1daa05146de4dab827e04e46d54e51934e26ac26289b29c9f195433182e09c6b26dc1d28e349c9b15dc67f83270d5a167a725c60d08d5376e1e18ddb09d10c0e03183029c933d3c7994e2b88f257426c7c35b06da1274a694d1d8556044c8794cd38bea5002666c60b0b3d31de0788c7698f30cec1de8d12987308fc15282f905dd2f3615f833b2ab5201e108811f057d1706b0485110a1a3092211cc39280630921edc60d29910efe330865305bd095630086130ae653b20adc29524c5040e07a9584815f409c12a8fda800f101c8b08023271d00160028d8f000e394413e82351caa394c6778e4e800f396400280af02b5001672a8005000e397408180bb0172591cb2a8e691cce16cc8944007885e10f421d8e611cd2001c73240059cb20014728815ba80a3334724810301a202e46c782311caa399c07480e50b72398472681271cb9001672c8ccd1c92040c0688d8f00b208d472a8e671c9e03a40728e611c9a04ec0d4815b0f1a1b7c1df800523a1056e6668e490206039472681a91b1e04ec03b8075241e056a1dfc10301a254cc6c7430383e248620adc10301d239846668e4901a2363c03b800d1ca60494669914b1cb61b9468e4129888204a20a8c2b12431040e0818e5482530ecc75e4103ac7e0a82080c1fb0459016e1938bcc804b11ac28f846e801f03a49274007800e4cac72a4007800e591c72a828902a1001e003802d003a00bc0408e5f1cce10d472e85b307624c52003d6470056009401980071cba016c725800f085610f421d8435085e39a47328e5f1cc213cc1eb89272cc6520a007c00f1cca) (ReplayFast.packedGroup 6 0x1840318029056e36cc89680611c06516c786402980c63c94995802880c70314132870d225a00a40628265225a01846dd80c504ca44b40318de3018a0994061870d0bce44b405a81df031a05c46e68065058604b61828df880cb03c40d680651bfa0df4096965f0e1637fc8f6815f09be4bf22f3c01b018a01846d3883b225a179a41dc145027e08d4767470d84ca006c18580c500c20adc89685e7028a04fc76945e780c236e2132c01b0616018413282b72d4648f2132d32b0036018c03082479e923e3a063cdd51e6204fc7d340298036018c014813f1fb208d47fc402980c6018479e82351e81009e7ca8ddf046a3e7a00dc0c7018a02d403180290036009c3868857048e0a8441d8ffb040a0864132860d10ba0f64a3190610bce409a41dc8471216175406280b505421c3442b8063210e217430a94631ffa08d470347e785ca198c25e424792161c3442b88471166031405a80630036009c123883b0532086417e82071ff6175442d924d0fae5822123c8470e1a242c77e806500c2091c99e867b097a4cdc3619123220652ba386c30b0e1a4cdc17486831da2091a386c847283e1c34185884700ca2184174965310764edc30886170fce216a386c8470e1a507e2eb95a08e1b0c2c42380c5016a0a8403188610cda0adc3448ffb1012174c87a885b0e1a4d2a9c0c6132ced4da6217837ea647198c252523d80c23b346db81391b49471633785f50c2648f28a1c0971b57183413c4d7b814601ba48fd1c51e8d239e301856d22850c2e473830b121735ec43048ff8356075a473c0611c924c8c473830b1dfa030c05a806500c2079c0ef85211b56041c0c68d7b11fe5ae4a9882470572242c6738559040a140c23a83b50d6e0cec2cb85f3092e512448f4dab80c236aa991c0c3016a018499181df023a36aa991c0611c914b3608e92cd218d239e18588e71af7510c123430ba6460c2a469d19f26d90c2e06280c3061602d41509034919715b4a0f48c78a0e562a459c8b300ca01841238e410a563b446bd9570916722cc0328061048e39042958d7b11a65684361878f0bae232cb3688c69af735ec9b488ca9af701940318d7b2701433617c82fb13d513b62768e3f2ad643326f5c6610cae197433185cb288a587a276cdeb09da38da860c60906ce148c86048a98bae0d8434b86b10d6622a2b6dc525094d0fce1f986309aeb194c32a8d74924b4bbc49293b8adb34a5c1384e8d9d1a05e40ba8ef49d1b00140b98e8ca077179c81d520d80fa4832b6bc75704ad438661f852d18953f2e7e5854b21c15b561ba83710c124d72b62d6c5025539fe0d48fb689df01cc03c8e7e866b13bc2258334ac97592c91948298c2a20a2b21c5e72c855b4e34184bd1c82196c33194a8ada319a43358c2aad9f01dc03980791d3d5b3628e84a6a9cb17fcaf354a9a85e53928e9c07523a5100e20194a8ad97123c024834e89131a8433284878912121c01b55c18cbe5702b64c60d03d104960d4813d02495b1e17f8b5e802f010c0bc8016ad8b10f4b2556c38a2a1b0c240867b0a663d867b084ba883715a40dc855e87f3106c694427d8bfe0d0c1fc424383de09f412156c18bae567ab5fc77f23720b7a3f3c5d30fcd210e03a884298132f145f88345181117a605b80cb08dd0fce1f983e30bd15a76b4e91389f8f5afc7e3854321c95afe2a290e4aa8f536caa35319a632066ab5ed4f520e55aee0cd81a30a36543aa7ad18b06094d1e1a894f4a29b45347a35319a63246ca384d3470e1255eab5cc6570cc6019425e519b8a1e0d1c3d4884a98fb06fc225919b006631f2b5bc6570cc2171ab5ad6b5181a181c56156b58c0a180c55356b3889a4c32b58c5ff10355abe339852d0d7d52ee33485fd2b15333e66794baa8ab19a4a2a50fd8ec21ee4178864d21f950262fe9408ad5b116c31c56ab864e53fab54d1831b35570e00e95c2ad4f174c9ae46dd8a5a1b72a95c7c10f7e1d94419952aac6b14dcb1a56a5899a13545124ed79b5a04fc76b56a39d9a050c6d0c13d1b414a3e188928f19355a861169289050a09c2b4fc12f02095a76a7f8e409ec3158c0da8f60ad335a64399569ba24e0cd425e4e259c9e0a447124c6780ae165463347c780ea138c21b87c6ad3347ec7a3569788f2476a7b0cf6103be158ab4ac5af19d5448623c912123b54e562869394ab8304146c9552baa565702b49cb470a1a2802b48c2a104e15a3e0e89594ad1b075493c568b83a249e277ccef92ad23ceab44c66102011b0630a86c0ac931204b24560bac1614442848a18ad0f17d45f94bed899a2fb2b42c2c9097927264e485f713995a0eacc859ea6374c6c5d7568183aa07345035649ac9213dab3fc5fd0bea274a272c4e5175e29640e689ccacfb28440ea8a28ac931204b2491d8acf734548ec567988ba11645fb50b5834e42d2b3bc6010c65599628b9664a1f3180c87c415b81ce056aaf6c1d52bd9529e0d394a6a8f70104a3d4d2d87a634b2ae2c5f52b89095e2fd825699cf06e467354bd806252f26b2c6091ac94d1e21a9346ac870f8cb21564f885e593a8b5c60d22d545ee131917a999303a4664415580f60552adac0d32b69560609c9580aaf305ccabc52ff8d864bfa6aac5171aa9483e0c9920ea49f063492755af80e656baae4c4792b9146ce0dd91b2abeb038cafa543b854e)))) (q (q (ReplayFast.packedGroup 6 0xbec96256b79e9a04fc7045589aa0a5332a79c6630cae4c2cb5b4b3385d20df253ecb3305fa0bdc53e54e1975614245cc4a0ba9e6282a600c967099a2c0a5f7d4e12b123002505cbef1485279e50589e705f629f2505c30105f2282ab89d38b097d5c4617c8b2eae1f0474966970d85765c2e1b183531f3d5c2633f838d08f245cc6c15705ae0a2bec2878b02ae0f2c642848b08ae0b142c2848af6a7b714e424094b527b55c0e17c894aae03120c66a54b98cc652e2b7fc2b9058204647cf56fd90760afab7dc83b1f3e0aeab7bd6f70a1a144c57d5397a72e14442878a12adf3258c2888930a7574eac581850d13e153ce288850f146d2a36a798a8d176958de15c82bb1fde58da874c2a921d15bde4f7850b13e95bd69f28a589cbb19fc72e5607971a144c50d54dbac0e536c60f53cd8a264f32b79c20f1df55bc6292811d2a5e0314250847f1df95bbe9c9910caddb206c87a91790a8a2d7ab75c60d19795ba61ad82a92a095b9e289850715f15b965268505146d5b8e2838bf8953717d43008a9aadc32c042828af6a75714449d54deb9bd60e3c7cf56df8c16084c2d04fa786b63e9aa2ccdff0ac14f06a2c93c10a062acab06c3592c195b7613b827301c247d2b0fd2892c3d5b5ea5f8120ad0f17fcb43542f806e356ca1756d3890a5532ab2c35b2ac95ae61b3960cad473bec24f565fa5ea15e488a4aa38c0217fc55153a39a1e4e2c9d1562d8bea17fc6074bf197e2300c2878c20a997182ca6555b18aee56c2b0fc22d050a09caaefc0b9019a11b2ab2c57506da5592936d50524d95536341954cab8f56a40e681d11395570634184792ae156e677e85771ff956c62bc9504aadf15dcb4e5163a2c652fa5f8c5090a162fc2599ca8f05f22ccaa9bd16329a129ce301956e93b7276ca9b82fb060229caac5c035004608625f7c51317dd370e6e1844b272556262878c1e8a73120429c539388f6145c9c95337900e4cdaab8c6650d5e1282ab5c3e702dd559677d91e6aab30bfcad8428d851a5952aa3c055057d54e617e8a7aa8bf0aeca2f8cf08af7197c2bd84a12a0b047ca82553785fe276a5adc5030a122d6aa92c83b0345547e32f85bd09815456ae384a0a74714cc9d151058c0e4412a82c117006d53c62888503149953b634082870512577aa71c2272a7d5386285850917dd537e30095e6a9b7581c2888a54a9a727b42898ae8a99f0bfc77854c98906496aa57c0f5024152a677d8846a9332f7c2858bc6a90f116c5e241358c2a3d3a086c135021951f630a8af4a1fb0becaaa852d02ae43f4416546d842200da996c4790a3a4cb2a2dc33b2d2d4cb69968d84a89305348ecc51b23b112e625f84b9071e46aaa22c0970a4e067a9a1c52d2685510e8be91910a5605346e152c582ae141c962520da41a1282a20c6c5222550ee296854ca83f18545f45401829a547a9fdcb3f1b5318546d453ed8c2a55944664de395d613344af4dcd8a4e378a5e5cdcd179628929b8c3050bc60ba483c4bcb8a22141c5e54f559eaa387409d8fb8a6a749ec12752a98cd24aa2847c0571df51ede3db84eaa10311e492d4bc193da14345774a239446144c2868bc0944728a42858a2286171294185847f08fa084410580369c0f56e47038b26a0ff17f4759c5f517c516b62d692f69bff02ec06581de978717fc6ff8bc29d5f3acc83f83e907c63aba83fd07f07ea3ac2759ceb3211e0fbc840485790ae068299ed1610ad14cde1058efaa5e7149408e80c52db63b6402b92f2a65709cc950827697ab2f5459382fd14e94c8e3f693faa41b0474331946ca1d354cc15f4f85840e43a47c2401b80364832990c01b2da5122600d8488890f006c24352fd80365702976c01b295142de00d90b6a5cb006caa3528b80364a2a0adc01b02b538ce00d8e32a4db006c9364d8f8036363a734c01b1cd14b7e00d9320a5ab006ca764e618036398295ec01b26e1364e00d8d92a4b7006ca3e523d803653224fec01b13f944a600d9128a44f006ca0051fd803647f290cc01b2431054600d8150a3e3006cac4400f8036003a8f3c01b29e1356e00d8d5aa337006cb1651858036556288ac01b2a6d440e00d94e2a1e3006c9a95087803650ea830c01b2a49409e00d92e49ffb006ca824fa78036533a7cfc01b29bd3d0600d94409e7b006ca694f318036536a047c01b011d35ce00d8d729e4b006c96f4177803605da786c01b24b53c0600d92269a47006c6914d2f803634ba6a9c01b1aa532a600d8ca8996f006c65b4efd80364452067c01b019d00de00d80369df7006c8784ed385fe3b460e683169d9f0d1c4cb4e5f812a09da72cc2ff1cbd381e17b82fb142137fe30185f7178d358687c8d6097cb13345f24de3812e344c0d083bd27d937362818e588fbf1f7c9af4dbb8fb219242c24db98c1a025c13b4da98dae57fa3efd6d70fbd369e17c95149b03479c13a4925878624925f2d0f91b012f5617c82f71505242e071846a91672f54a438be490c3145cacc485d8fda4bb242dd1850aa1215ea9c81a2908f0d5c3ae483b80360464a70470d81ca47c22f3c22729310df6109860b25a90c2e99182be84cb04746a88663218d031608e8d510cc61282014c029057d030e2668109233502d6337928480cb3c0477d8da880c719b495e4061856e3fea014c6631db1006e00d830b018a) (ReplayFast.packedGroup 6 0x13342d383f1173a3b5452343f18b4e5d9c26984d500c619c41f88689102a1dcc3ac89611da628b24b0d697067614743388689102a1dcc65996e511de26c4ba8938d1da6297a3acc6710d1220543b984e52b2a29621f8c06317062ebc65996e50a3a5a5c5c88bb911de0cec1f845a7aece1334031920d173a1d645ab43f1a71a2ed2031d7672ed60fc44ae80630b4e25a44b089312df20bfc56c496192c613244af8c010d0a27c44b08ad98bea4b0a4b0c5030a1e25944b095310a66118c6b2818f0ac127c64ae82fd2922251a2d3c3f12ed65d9c031896312ba169c49882ff1af9169e1f8976b2ece018c4b1895d0cda15bc2fb924b0d1235f4884833b068e202c17e820512c246f42b8894680c75dac1f8895d0b4e38ac4b085f9241a24c417f80628b4f5dac1f8895d12d2483449882ff0cda17dc92592850676141c85c43f1aed65d9c26a84cd07e2169c56d8c011bc617d44f882ff25865c9429984812742471458345a787e25d9c26984d52ed6169c56c8e2b15ca147447789ed29a62ba417f929495cb38ac4fa8aef2dee2bec17f83610bf25c74942866f162d2b6656b976115bd169e1f8976709a61354bb58ad90b4e5a5c19d8ae5295a2bc2572d6970676199c659866d0d12492c40589f72ab22bf22d3cb1513ea2bbc2d385f705fe13fca2a9285067619bcb8e8b1695b32b5c56f8ae12d2e32ccb72833b06a62b645729459124a2b721f8d767099a1354bb586852ede48346008de307e22c142fa8c9b24e2199c8e28b070cfe4b5c9c98af72abe2c02582c2fd292229aa1f8d76b1936204436b880b237a1f5c3368b050bee15bc925935f040a5dc496183f1276629aa1f8c33b0ae22bdc1f89412aee30bdc56645a7962a2bbc2fb970919ea169c58b576f95ae2b6c6b6866d06760d849258ae0a41b1a14906576d868e24924c4c989098a263276ac2ff1da95da6109836124d952469608213299a5da4a48576b8ce21a2440490f511995da608c9718a41b149408e920ca52b17e496147598ce21a24404875905ee0a94163813d2529516ea2d924aaecf1a14174830520e95d960e78a8aaec715d4b1357618a3a23babafc06d1bed072e0e58314aebb083ca48575ba2861c346dc52cda59a4afc1ad9026aeb32d0c22d8b50aeaf01b46eb575586b63e7a878ccc521e20f6aba9c06d1c115d465318ed313ad4f6e5f9850b184526c69ed89b0ae9f458c090574d8d8a45aaba5ca871736503459557498cae52e2ba1c2f705fa29da594ca8505f22ca2b8cc65729720e247cf55458736384a881d2c10c16166c33091029a5f330c69747398e721e1a881d427220542e68df8964935707344d54d7f9afe241485c489191224f846bf90b9ab6242e29c1d71914654b7e182815ca4db4b9c96f8ccd0cc2201a2d0d2c10c1655148fc85a106da49b28c7d7432706463c5d54cdb81a6336a843c65b210d0da63318368aadf15d4ab754ed850a53b2a8fc6532a3d005e06b8016a5ab00b496a459d81ba1672093c0d9024d35ceb068d7295232a44863d2bf218d50762e9941cae1f4afcb874e5d8ba63972b78d2bf2de1179e2be85e6ae8f17f49a640c58a4a03126bac5d71ae934b628c8d2c99cf039c67354bd806652f2923c6af248d58362bb960c89df01d427756d18cce5b42ba2c2792ce31d2413b56398cf659c23eec6030fb935a631d8d68a9470a9cb1c53558bea4d5266dc04719b51f0e0d787c2a10f197c84354038c12500a088c04902214b5601092d4a89f0514a2752d98c064b622cec42f0b391c060a287009b1f4b046c752dfa5824b7a813d0272dfd15c66dc94a31a250cf619e85710b054c6e27285f72e864e0c8c7931aae87286c49f81d514a932d602a8cb4ae830bf417b8948930b5d0426684c913095d064c484d516f13d067a08a8705f22caa7a0c2fd05ee29e259acb3505fe0bdc4994b35926a0bec4b84a1994320bec5974a91a57e3d0253fca7f15220be459a4a7f85fa0bdc53f49e993d22a441808a1e93d30bf417f89e8ae7b5cf459482fb14255cfeb9f8b3505f6287ab9fc2ff05ee2832b9ec2ff05ee28029edced314754e4e687938b27b5370e9c983d9019647346e1573b80aa0ddab9ccc9b1b5220424d3c3450686269ab9bc67f071a5cd623c8cd4ae671994484849b2ab95cc6b8f91daae5f11e46c295c9022e496ab96d2bf04ca5c2c6a8572b826e3d72b94c6a1253e120492d57279846143452354e7a9ce496ab92d7250a22140c4f957259602141c4f853e7960a142458a53bba7764f9ab80c033071e5c021b4c2a92a0a0da47cf4b5ba7825c949dd823f16b55c969f3823f169e14045a85723a8a6307a9f3d3e718455c8611e8202adeb5bd4528850514755bd6283851317f94f969f296f50a263012b8fc36306a6541477d8ed89b931b146e44dcda37e13fc47684a7893e3734253571d871a19fc23c91731b11373623e950496630cec6e64a09ae3a282417f8b30a7334e64332571d85ee0bec50d5713831a1582b79c7ed2e25431e08e8265218e085cb7953db8a664f6a151c26905455b9628e9708a8b314cc687966528b20f62733c2171ccd5b8eb7285132dc55c6e24085332741300660084c509a6258a522ca450a12144452b4a459842143452257198a0228d2b8bd717148e143c51d57178a22144c5f95715a83a39741499256a58b)) (q (ReplayFast.packedGroup 6 0x204436b8aad0a225e622d5c56d0b555e6695c901514c55e5e80a8a44af2b276c50a960513c143de9a090f6955b4d04b3b90151559454622b915093c3278428885071551154e22d8552aee70144bb949e193c2140c4f157938a122d92bc8cb2f0a122caabc7c50f16a127960e689e4af1b07540e68a5aaf17180c354578981e21f0a42dc1d510b55d9ebb3978903aa296aaf9c6692be55e264ca976714415e1e5f48bc907862f6ab02c6010fa249acb0257859de21daa3fdc2fd0ff55e0e5de82f716e95e060a28df89e6b3cd40a3813d1b7d3cd66ec813f1e695dfe1a99504aefb04ec7ab577b8c2a304abbcc45928a13ece07481769e2b3c5470a81411f655dde5de82ff14cd5d4628a9648a9e35d444a24ef99df253c46da4f1982823c62ba1d7712e853b3e4cc8ecf133d5bfea169490ad47047cb51509da13a5ddcb7f509da13a38541d090a0aeab0db4baa5777874e0e6470b577596de08fc5615385a70a109a968d2d1090e13e2bb9c857013a02dc8cc577185f20bf459b576f932a0bdc4c153af89064ebaba1ca8105ee2a4ab7cd3410a121854b7c539398624e4c5ac53418c2a4d02994c6a126512ca6ba18b28ac07580c139538daede5dc46154a47a71a30742838a48942b291c50a56498a665922bb8c341068a3032bb7c343068a2fd2a97c895047e22c2873d0e72a5d5adeb5b9074aed719a433589b899c7078c6715767839e07345d84ce38cd2463c67157638bfe17f46065751939e07444ca57358d861a6ab95d0a91c3a0e7c85257278a1a2fdab91c6610cc65ba4a905713a9fe564a9c3c669270d5c46ae38990adff38741cd90a4adf3185c62656f7828e3eba7bfc1b11efd39c673885110a0624eab73c35307120edab72d51f217d52e632b83b1297158de67f84bcaa6b5bfc10582112df5322e17c8c8b29ed438e1539636a19b4334a9a8a0ea1ab16542ef4e47a1aa438c7235089a1122c92831c2b52ec5415608b97349337266c296899c9c03418c70083a707524152700ce01074637ea831d0631c055b861599482ad7b3cb4b958e42acc35ca4a87564d8bc60c32b06c6271e6557be26790acaba743cc10986612bad5736142930aaa9f19a47f151558cfe45548b9545380ae514a8a7c327229d3be677c814102763b72488c9112a9d53261d38da2a58b0adc6c450bfa676532401b4e2fa58a38bc1d383a31c7d38be71783a9217d55a654a8ab109962562aacc03306e9548624f86b50b3d423ea90836f2b86322408e80c5211e1282a9cc44308dd54be5e4845b17c15486292852706dd53c6ab48dc69fc7081c8824e119fc6404c11a8e209c1b383470854d3a44e177a844cc5314ce2dd48448c44a66b4cd46f24d03850e340a962d0c31c860e9486f52a780ae0dca844c6692589420e7cf92a69fcb178c8204f1f9fca420a708d0891e3e384299ad003073e401a7fccfc91c8604ec7ae4fd99ff24cd47ec549d80aa5b5aa48c05506e9418eae99062a8f31654a29503ba04640ec82154598c02255aa29d47906e950b601980230241504e35184991dc94e6608382b327314b3e23392cf12d1076606c81d89e0f015402b82c09223244478353db888a158a871c39f21c53c1684a8e13074a4212707c6152ca138367828e0f073a3832782c3a11e094ee615f866309454e867099095073e422a953d5050575420e95390828f53144408483450f523fda9c9c23f15614e36288850314a548b6066922ca6eb01ec0408420a5d319a4974532585720aec0299134a54f38441cd9088996b4c941098cb5058136ee2fe866b0602081cb308dbb1cad1c6622e81cf00da0424a9087190295452633588050fb60d142c1864922913d3eaf78f4ea52b119cb5e52658a3a568423c8d830cf633d41d79172a41b1a8428d933ea3ff356c79892f68a17142c2828513149547269d191c923cf3614b4b8d0f2a6214ccb2693f92e2545fe8bf85130a0a278a8bfc9df0a0e2a72584cb091712141c5094a15942a141c5ca51518fae46f4977942d2771290ea788c170a0e290a884c5070a0a28d252bca570a0e30d285cd2151b26479a80dd1431b720a0cade41f3a2864b8466283db03e647c4a5a937a9313262426984cd172d3b562319374962f14cc6878481162d27beb7389ef0a0a27ca537d49d2dc129ae535850914dd27d64fa850716152966b9385090a222962602d3db0a1e14246024de380fe363e03d92a69afb1f5c3d285830c92125a598c5fd189112466f68491020e2cc26b2c4812b99300603f807b04ed2c8e109860d057e2c8c33091fe9647084c96082bf1cd219849324b1f9bda1244083833b22a1291e2888a46963332ccb269696962f4e2c80d4b098a26141450b4b059e8213143acc75905ee54e257fc51711dd2bde33082ab0552167c1ac836b006d2bc6b9194530a0630ca476d2b311d92ba605c825095cb036c0374ad98a162d0a523c503142d27c610992c1264a0ae41aa83651f3d26c61058e6892db363c960821324da43cca97836d1f3d25a6b068efd1ae500a6b66971f041600a24b0c60926ae45fa3acd7111515169e96082131a3a43cc33082a907e33c946664063aece018c1f8896d09aa13342698af516122c64659851d2d2e5b9457f88ef06762c8c9c68b1e87e3018c1f8867113261a2440a8773061e0fc4031899305ee26021f8c0632ece) (q (ReplayFast.packedGroup 6 0x1c3623c835b2a9a0db41ad91fe892b5bbc88691bf0652370a156c2ad2cdd07fe34091b90efe093c176935303fe4f5422ac4ad2bd50ff69148fa683d7144c1fe403f892a4b043a48939199a440c548868500c60a9c6789427152a00fc2e9868119f20dc432d8e4d016900fe34284950e92018c01f8a95054e33c49608939199a34748818a910c16178479283af0766189c64d880921ea4bd46e280b5041207ac80a8e5284134a24112932a83d71a0c101824903d612acaa082e483d7158422a8d52816b1a0c33284bd059a057201fc49500c60a9c6788749284e4b0449c8ccd0d0a440c5488a95007e174c3408cf906e2057472682cb21f500fe34284950e92018c54a92c112721a3440886d710161e9415382bf020e333419d8a910e8600fc362933f09fe1264b438f59016900fe3a48495258224e403182a725ea1a143a48495258224e468e8ccd22061784792862703d60ebc1ca8063152a0a9c15f810706762a4430582530b02371438684731ad64d047f690d921a6391401f82090e7255ea386c743054e33c433282d304063f64124870d0d9e0a8405b905a952b0a9ca1392c112723474293809722864bc46dc975b248e067c1418ced0542489c1ed80b718c9224657496028e9312544488ccd0af2198434285750ca61964936860b2c3e0afc65a8749152a0b940798121009a59c4a654aa59a2a31648e648918d0a1254a6680550c16224432c86610ca615d4bd48579270e03cc031961f0e920b9454acc8d2a1232e435c48918d0a1254a6692c12bae22442e98a952eaa126c031956b24212a56a668cb521d2456434097b702ba542453cc3e70d71224624a95d70d0a533402a92c10bc24e1c1d78cb521d204840799320892b224454884950aea018c1538cf10d020afc55694190b3e174c3568609152a1a3440587a514f24e64287868d102a1dcc5529611172249ac5a54aad91222a445568d6106be2a56a559611152935860318495054e0afc34085751cce3584b994aad8676224403182a7057e041c24a8a9114f235ac2398d61242129e634688150ee629e455692b9155d2ab69359611173929e65568a789ccf174c58fd71528352ab6b088b56892b1a1424a88911522018c1539427163e4f8455692f50aee597a58fc5270c124bc4aa98938954b4ae455249398cc215dc2bc96fc892b224403182a7057e044ca138a910d0a0a6c49c849525e24bd48158aad955a2c7c86e8a7e963f4b0c86e949a955b326c40888090dae43d455644959ac20cec4488063054e0afc0838cf10d1a202c3d28a9121ee1254239942702260a6c49c866505a63f6249cc58b25f6356a448cb1f0aea018c3408891054e24e473396a69273018c3428b1f0aea224415389db214e3f744b08938a14f276c3338985152a4bd464d880b102a1dccb024fdd80c6224458f94390676276c34086670d1a202c40a87a50ee63f7408397b728261a84bca92ba963f018c4ed88910d0a199c58f902b214e1a0c978865f0cda4b0c34484ff1016202440a90f50ee65e5cbca853328fd2c7e448868528721824978865f0cb2194c346880b0f4a51647728b1f27ee1464a3f86b70a661b12a3fd67b0975516634689db2f324b0aa1cc9db127324e49f092baa14f24e49f092c2a05750e42668ee493d343744f448919afe429c44889db19364b0c40a8773237e40aa857c5e11ff5429e64d88150ee6276c6bf835b11224b0c8158dc3221940ae584950322fd3f7634294cc9ac3057414f816e8187030c26686431ac1399e73386ad2dae0afa7c1d47f2d253ae6a778fdc92734374b8b400b9d7242bc81590a71f0624e400590a8a87317d4a2c4d8f80fe4ff435a8d8ea38b02dca1c519199da13d41ed40b5816a30148e28bf09eb35a1c7ac863323225d6430982f7173502d605a92baa5f702f405980bf01824bec7fd574f92123402b6ecd5b09111d2630595332e9e1d24b6e574faa66532cba78ae995d247d205ac0b51ca55ede3048575293a167abdac0b923e95d3e13982710c160134ba7569180fe01ec05980bf2d214bc630492f10b35577e2fa8a5eabbb2424aee5395abbe33b2606c2ff27290f0e6068c3f0786314a9cdc2fd27354bc697885e09a0307d4680575d85525d72b9dd2bf023a0c2c1b18353272726c401b45eba37a1f44335863d18624e4c2f542a3809e0a8a8c8cc2308b62fca4f8c2f723210df64f885e106f958c66038bf5098e26caaeed73b2c620afa9c3c2132ed217842d052fda5fa294c2828a3ca5fb144c2838bfe9f2b174caec4f3fa56646fcbbf910c9a8f198497e424b8496351c8744de1840e4e1a65ac2e9196908be1178f5b2bb9239e1a388e6900f201c15c820b210504ee7ca8f3f02763782bd9cc4b14c207445db57b1984a0d1c60357af823e4202bb9c8572ee65052bd6d2e72e6d5e9ebd38a2105f62cda3fdc6010ff5417e2fa905ea8cf519c4015545880e0ed2842d08b2a8a4212bbac6090cc23e7c1b5859ea71b29942898c1091674e34459570d88f25c342514ee3aeea314a73dce7b1dc60012bd5cc2b098e312abd4d2c11ab5498e90792630ad15e9e17f82f7141d5e961599732af4700dc95e80f309755e861ad9504af3f013409054a9823e52a4a82579da5ea4e4468749df8c0a277ab51c117023e00dc48496a293cb07544f2579b8c864e1abccc80921ea) (ReplayFast.packedGroup 6 0x217493748cb8cde232c9cf4551839e14342a84cbf80ee32faa85c3a90742428aa77c0ef09c61f0aa69c71b07321d0a1fbc6a707ed4fce33c93f2880714843508d0f0a66100c2af4f658cf23d92a61c675058a530c8bc54c7898e37b2a56c2e720a5526e109803e8b5708d42d550cf8c0a18ca61cd0cf18712a568d38cb88cab198c32a8a9490b3217c9a88858a8ff08541068036a8cf4184099545b81b603647db47e78d061f9aa2cc909216d10a63588428a87312f425f848122a5509ead495c7039e2eb2a09c143028e36b2a03c61521654f96358829b255605dc13b53df80ae0144ba253618a4a4434a4096db08fe5dca0a9d36102a5109603d80810849377e09e813f1bbd4f6e254881ea79b17f4a3353c98cd656129e3c3bd1a1d4eb636b8ecca7330d1c9a85397840a5332766c66b2759375e17b880497c3256411f8982923711e471585232a2a4d6c6598be11236273c0369177022e078c5d8978d1bae377c12094d305d136de1c6867f22e512ce25584b303e936ceae195ad191205426d2c42d07c6207267dcd7123ca10ecb178cfa9b4336cc7668da12a16050c6db4da19d9a36846d24f559e6a3d529c2c26b05354e0e20c8568a6fb385c1ce8e1aa5e75d1413980e119713f0e14d8ced01d24bca64ac0cd19293efe7df8fc30736377276bd4c71dae051409c8dbea64b5464064912ca5f75af409c81451b8d4bce0668e4a84e307e47bc8270a5c71b0c88052d1803e5562964d30707ad4aee9889364a57343cc109866119994a26b3e9285839e07345be526d8cfa5cd28b2c2af22c9491e801843b201548a6a8d807f204a4886a97892c9ac3462c029820f1ac23ff28ffc5db061909d66b191dd04e93d962e886989dd3084c6784e8d889614ea740ce8d1eca3a347408ee8a39b182cba2516f9e6200dc97690590f21358632f86590aee1a0c7988d61006d44763058579041a167a712c1f5168537b66f6911c941738945054deda2de37b2728c6831ca1456e339915a8f230abc3c8519586c2476a4ebc61513ad463633e86c30d3145463a8825aa2931804a45436b86b20dac79850fb8bb60a6c87bc6272cb641aa869c5132bc929ce3348a7289cf14b427381572a5540ae6188509189d1eee66283db06760ef43dd4f7f8cfa5cd495982a7018202f433e878308f214ec34e86ab0d6619949ef969519e93d4691e820b091131e69a88c7926a93cbe6dc914306760a0c6768cc49e3b4e142334e539b5220c2728c2af2a91393e98383dc91cf19a428788e68fab1f54ba34de1993e0dcc2514c09973e14245d84beda44223325f2d2c92ced2e362fe9148933f16046048347133d2d0e93d96028a17142c869902b2e4d1406a03850094772e742848bae8f231214b4f43e580fe01ec13a42d78d020a9ca51932501f24e9c17082290b6a16e42d882d707ca1e4251ac683054e0ae4105918b285a4c9473091a105c50efeb0c85b1077d28661a28343170d284e00e802f06ea554a505c3091c9d28262878b96940756345f84a018766425a280cb950a022e5a4fac615119a383c8a8882c93a74df48cc473d8fda12ea397c72f1efe3cba397c1ad035e3d42007c73d001e1cbc1ed49ad8d0a2fb472849ab8c0a3782273c15709cd134e08b97ae87d727d4286850113e5030e01f80c307d62e3451b82ff193620543b98ed113590fae26989ab007e030c03183eb2dc647249e349ab818600fc50583eb09a7134c061803f0bf2297c64d881513a61dcc76944d3818600fcb038bb50bf20fae50492c28187030cb9e83ea81870fac06189ab08f20bfc17b8b352e7e19b464d924b102643dc3e78a072d02134c88e84951409030e50080c300c60fac15382bf023e11e434189db166a2864b9f84d30d1a202c3eb92ef067633d435a86af2c0649ec448c8912e89030e50089890d1a202c40880c321f21b5c09a8b9694030fac4d59697067652b4b9f49ab93560faa061cb9d143e030c4c949ab966a2f9478e48ed868e125a1f5c3eb11da394c96193c91936202487a928f231a15044d58a3491db394c476806307d64b0c5008507140647244d481cd251d280e8e48b08940319b4a2d8a3a9373199c63648ed87d6394c4dc88ed140126e664d92c3102a4e5c288877324d62d0a476cc9b102a1dcc9358a1287d7280c03182a70c0643ec4dc88ed0a1619b464d86a108f6202c8de93e5221a492c08b811f07d642e497193cca1f7018c50189b90c06326c4058811237a1b5c8e496f521f615bc1f94a039372144c28793971406442664d881522071dcc93550fba95a5bd287bc33b23b53b3e26f91269373180c961499f86862f421a0c9ad13720d044cf49a7934e3b3a6bec1071af9436628d92d0a1a7142c9c149b1804226c2853c2a72e91416e01996d2855b15f4156502b8a0244226bac2132205211e109926c8b43084c2d0447d88fa211a454cd7511513fb60ae82872a813f7617d96a88f6f141c3db47c7835e1f1a47cc2f711f114fe353853e8af715f42bd4fc7ade24bca7d3c52b1f8d1f7628787dc9eb319b44664e678066044c73443f38c2a0fca729c03f1de53936bcd9284887f10fcbc44dc5868e16226e1c33b19e935ae30a8c0e9ac304bc08042098412587a65ac6010bfe2a1262cd3db0ad12246026889095d3187c2724aad819a465254ac22705c91ce632f86592d11)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d6c86e8a65084505961b5800f04a60a6c27e86d521ba185422892a502ca174431382e7208513f60078253053613f451d823f21ba299460444fd86d613fc94f86a1001e094c27e8a3120ba19f43ef85d12c8a50a4ac58fef090242da1b5c00f04a60a6c53586d5001e085427f929f21ba185422892a502ca0dac557c62720d529ae0078253053613f451885c185ce410227ec00f0b82085412986a1053608fc53286c51e4e003c28090dd09f9299633e82a705ce5afc8114a318daa40ac5188c9b0a1220548818b9c94631b548159109175d085610a8a312a4e326c40a877324d6299252cc30f1f8a1db2518c2150d4e296410296452e0a0c3c3b58761146129660078215180a299412bc2570dea1dbc9354a459fa60adc81a4a31842a003c602901714c9282633b861727e1280e11f84898c2a1a8c35382ef280a1d9432184888fbf31342848c2c8dab2d5c2848b688cc32b342848ad08a03081c3ef4489906a23320b2d79316a5003e00781650912202487a95271eb23012244cc9b2a4d059600781650c1a1704244800f02ca198428086a10c1a51042e046618d4e172e36a8c9a8b0b1834a2044fd98561424625448988461a84a20445196b214245b54165801e059410f861514610a3e161806282cb2ac42848abe801f003ca91816514d61a9c187876921ea50945184165801e0a3c35085c109fe19f49fe964528520b9c08c811302ca35842408c8682cb0a9cb94400f851e17040b286070d4e122400794e10cea114428494931851114633a86070d4e524c624400f891217040b284ff253e1a84b1086a30d4e13f4007830f0ed61db43b787d70eb61b5c24386330c7215ac321864b2df2115c162867907b6086c1e984510b8d13f630684ff0d4619d44fa8a3a891317040b284ff253e13f430393e70b82059427f929f09fa1224b8344fd812e5284350867d2c8a0a9c173820b243254d41e98d12891317040b286a30ade121c3eb87f728b9121e2c28583040a3cba10ad51d14122e2a0b2c5cb17de182c0b29705042a419c8b38bf0842b172c5f784fd0d4213fc2e0929f090e12247928215065a4eba244d4bd0b81121e0b297050cea17043538487148a52d2243c5cb17de13f435084ff0b824cfc94f8f25177e119c2438215842a0dc2243c661064e084c24341658b962fbc27f85c1253e0a9c0b244878c16166c34a8e0c842b024410a91cc82cb19f427e848702ca122450196dc89fb44748fc85d72821122610682152db9121e33e8487041a508cacc8488890f19f430586a114b25a0c67c85d723f2121c27e4a598042280e04891cc8b97172c27f929f0b82591452c820514052996532978f168d29962848ad894b319f4b229429054e014c7a84a458a564cc4a8e86a30d4e2e2c9e48b968b975c1433a86a30b9620c436b945d1809172e4668c0488a31a54a9a416b8b8e172c228816a851f4f0428085c1182a181c57886a7277636a43b7830e851315bc35186a724ce191ca02400f851e0a24007428fa2860a3c9704a4185ce0f52518cabd0a122aba34ccefd0e911706b0585c1275619d435393f10c2a29622e0c6990b82437452c469994ca2904a6d867d146213fc1738a450d32410435894ed19da4a848d48a5894cb0b9c52282d728512916522905d2c15290627f8a4114624a8c532836b05ce2b1a1b5c6090cfa1a84833857506d65192563ca450c2e29e684d8cb120812996b0585d120ba29121f3c6790d2d097ea13971084bb299412f825d02dd097e532860b04be0f9c13c425f84be05ba532c21314f1181e5329205288a03d43039621241a543c0ae4607958e181c3558a65240a511407a807d012e2dcca3f83592cb2344c983937924352dce5329205288a03d48a18bbb22860a0c53294450c0e1aac8c895bc8c0f2994902944501ea01f45b98d730d1e181a5ddd2ab23312dce5638a65240a511407a807d012e51fc1ac96591a264de48cc4ac794ca4814a2280f500fa025c6dc92e128fe4aacb2c919894cb084cbad4607812e182c1098b231a3a532c6dc89390b3e04641418359006e33b4150975d258e41849b545538bfe154a185c525023a0c2a2d3cb73177624a42d382050c0e29946218ac7040e31445488939185e19acb0e850f25e23042621cc4318a217f45dd82f7061e1dbc36b965b0c65310e3038a650b4e08145dd82f71252182c6ba8a91127230bc2cf866b0bc20d7ca58460782e2310c9c693590ed6181c5638ed529763142303d3590ed61d446218c1117760bdc303808504b208fc62a5359a4d62eea621cbbb05ee0c3c6218c510ede36a462a4c4398863b545634c438b4e08145dd82f724d6081c3b58c511afe30bc77885fb18a9169eaa685a714ca2eec17b830f0ed61f5c6218ed597760bdc187876b270e30bcaa48ef08b4f2eec17b954d0b4e4d646ba952f270e17846178ed5296352c4608535997760bdc187876b0fae310a2d3d54d17760bdc362830f0ed61f5c3d285a7188731449af8c548b4f24a43058d7504264e1c1be920d0bc224e46178c430b4e0acc9ac554d958e2eec935876b0ea2095c62a44718bea19d42968470a98f073ca6355498bea3152a97c66b270e30ba61cc675187154ae2fa8470aa170364640537d896e12fc24286c68b6b5caca85937c852716d41499276a73f00ec0218db4a4df13ccacb485d8a32) (ReplayFast.packedGroup 6 0x402c08d9001201206641ca84fd02e2056474881911ed2069c64e88612d323d0a0acc0dd09fa00ecada86e10dca1bac39a808902b242d41f087c490c305c46f2877d2016402480384fd03223da40d38c9d0e6a12c475290028efb046c8009009200e066449e81711bca1df44308f988efb03843be8af11e85218627e95770e6a3a94430477da00e402408d90010efa066249ed0072012046c80080550332045489a8f430efb37941ca84fd0efa2186801881d875e40323bec0db0362000467d8f368857045427e94af16a624f208dd009200e13f43be900b0a8610c408d8f991bca57c4a3d86e702e21e8c2ce881c8237038408d900708563d0c27e8f4722961b94af88de4885703840da842a8efb03843be8f990372401c215cde5085607823bec33b03321df47a184b107691df66f290072012152c06e84fd01c257c437286e70e6a1e8caa181710b3a2074219900f00d63fca2f4d14d2c9d167607083e107ea47d4748442b89fa05c40c9842a8237046c7b4442b99ae3a420f2c5e3201906668048115099e10ac34290090332400427e80e1225e401c1d18de52be21b7c37291e51ae21eccb2784db2006152c2588f991e8606e47a381e5031a3da2215c6850f061ac43598de5201640240cc900109fa03846858041074e0f2c7cc842b0a86401c78e85e9009a064c637442b89fa40240cc9001074e26721e5c5451a72595a0ccc199200613f407090091bca0e8421583e10796452c4309007085e167406d8f991476484c3c487a10dce117cada85431d22402c0c9877c94770f840cc900300aa045427e80e12af60dfc802800922ba01bc74886e102361bac7b480891e8e05c44cdd1351e85167621783a10b3a1e8490986e306fe0024b2b486189fa10542008e9116b64012215c19920060e8408a84fd01c25574194900516b655ec7488785241e34a40c887351f3205c47b49577034e402c64e94d9200d0f2e37284fd07423a94ada9007082a3a42128cdaf0c4e403a0ccc055022a342c62b832706e20f840cc8f6910c21d7401880f701e63d0c12885752675094619384fd23560e4ca7f8c73200a0334215900b1e8e138c38586fd0796094496d475da56e01543ae8c5690c3045402a832706e2315c29392a3022a015462b8327204d20ae96d89a2833304540cc475d864e3e7c77e82b88333015462b807d01ea0c9c81380550241046e0c69124822b13f40cc90072012045451d899d0332401c6f2900902363d0c51d84fd01c2152c2a18f99201606e43ae8f691e8e452c37295b51d22064c0f041e78dca1ecc26b411ba01206648038a3b20120664803811503ce400c258900b0a86046a093c4fd1d4a049c8a58f991e8e493c7b4475d831a37020f3d0090332401c070875d0a96150c7cc900b0372079a3aed0090332401c1ce8115023713f44ce4115a01a0e548048199200e122c27e8cb30eba400c415811b022a35b41a98de51d4a452c3d984d70a96150c7cc900b241e06e40c68e911ed22d6c7a390051e8602041ee886128cd20ae0cc900d0eba400c1ca9009200e122c27e80e11bca3a943d984d70a96150c7cc900b0efb06e40f0475d99660e54803848b09fa03841d78de5200246fc6b680412be2449c8fa86e1200a3abc3bc8b8a87c757c41f1831d26721b820ccc4fd01c21d744158bef03323244a6c900b1aaa4b744cd419990562fbc802839520020c7424584fd19ea0664748804707de0d2c3be8c058dce2fc6ada8de497df1d745d7c0e1175d20ae3ae80e110562ebe220846c90572ebc6f283950eba03848c090032012122c802882b20161114236482b863e13f44158b5b1f322efe9078e90977757f426c4baf8eba119a5c5c31d06952dce6f28b5b8742053e0a795b48ebb122c0708b5b1f3240243ae835d080237948028b732a72400a5b9c4fd01c20e8418f882b225e402a3aec4790eb92d6e65992ba95e306d40f3432d87d244aa195cd0b06560cb4a7c4ad9836a077a27ecff309fa3e648ef8ffe956310cc218900f230a402a27ec4fd1bc928c61fa95aa94070fd464b8ca0870f05ec1c34423a94e3da2070cad9016602ec07080b908462bc47cc4531885a4012211cde5007640240708ab10846401c2a59657028e1b8437286e70dd61cd43d190b51ed228c48008a0307c20fa42984a039562108c80380d1016e331c044845f1e0610b45014a319bca402401d8ab12cae1b9c3d186e10dd6108c803854b01c202dc1fa8ca11b4a331c5184387870e3c0a578cf0d1fe51f167b48531ab764012070c423200e402c07085432011038680580e11d2214c47cc80e51fe514c66f281ab0846401c2188ab101a202ec57887a10f8a117c1f083e907ea4014800853126192bc601d8ab10dc62bc25a9c1751ed12bc6b2b900895b33a44070c0e11fe52b1e02c8de49563108c535d00714cb402451dc3a91bc928c67818a03870e40123efc3a51bc91b560768c5e8cc30e9c1d09001201a016c801438782e205d47b480f5070d13f60a3900888a313cc8d9442381d23fca1b5c6690bfa206a0b2c56f012e46a422b8c78801f003c0b2836b2f22525c36a436b82ca003c12984ff0d4e0dac80c830f16b61dac3b09331280253ea1b5c165054a003c5018a3a82cb059400782530cc20c1414d9707047e185481282ed20a1059600782530536059400782532776)) (q (ReplayFast.packedGroup 6 0x13f426b87ad0f6247943d0957b200a0f24299817487933ed42b041758896565c98783e11d22035c22f40099bca05d401d80010012401c1d690530eba126c1e495d103c90f261d6844301c211aa004c0091d2205d4193803b0002098c1f083e9200a449c80683af2c91098e27e9009075256d437387a30dca1cd4069803b000214f422f8431085a402c8028cd101023da47f990b515623e62004d009007613f407093dd23ea57d420683e1200e40142168de501b60ea419587a10f3e1b8c37e933300de3f3c0048cc104c60f24820805b207505d627e80eb01e603d47a18f69035a05d474892330e261e8c6f2832b807657d480380e123ea4024000853d01b60ea4093417581e63d0c07a8f69064e13f40ba83951bca247cada417581e63d0c07a8f69035a03e407b80eb201213f4685923322961b946f295b507520226803900d0886207a01dc089200200ec74881931f3206447b481a7000205c429e84fd1bca010406c81d70e661b8c03780ad874e4022044c03b1d22064c7cc81911ed2069c0b8800101c202b420a80891bca400c29e84fd01b2075c39986e302ea3f3c9998199874240220bacd191fe502b601d8e9103263e640c88f69034e05c4000853d09fa401c06e81d70e661cdc37187a3015a379499a9333024e3f3c1518ff2815b379401d8e9103263e640c88f69034e000429e84fd02e2401c06e81d70e6e1e8c39986e30a42038468580ad26663f3c4529131024e0a8c82083af19c1049e1f0840d0a62117a056c11b200d00ee00081710a7a02b48008de5024e3e6401d90070236056606984fd2b6a0564372900b0e6a23fa01dc1751ed2049c7cc8de5015a4004000900900fa05c427e80e10076022480183a12b6a1b9439a957720163ffc65b8ff281130eb4928403b8076034c68583e10826022489186ef20161cd4abb4175824e020c000852126ed049e6f2803b015a40040b8800109fa06347b481271e861beca988175200e0cac535834d07c20fa41ee900482eb034c02c853d09fa155c88c900b201240145ad87c709c6400c13d884f0886354a093c4fd035a049c2ab900b1e8e1c2c8f695bf09be138c88c9004824f03c40d684fd1926401c6f284fd0dbe56d408dc3a9201102b605680d31bc902b60569008822b110c93e40ad82e204547a180ad1bca011e7b48047000214f427e83a7069a335c66d95b507c2401c80286e508821cd485a8f990aae1bec34195cf2a62449c25b40ad82e206347cc80ad20060e6408d83e107ea0fbc80390051bca51ec80584f326c5046e02384fd0e1102b60c68f99022a3d0c0238171000214f427e80ad07c20224377873503ae06ac21540ad831a3e6403e804702e2000429e84fd01c2046c04486e90dde1dd439a81d7015a06ac8058fff089e4c147198ca9200a4b6cb20411b87de049c80241158002011c0b884fd02361e1437781150112400c1f083ef200a449c26f81271ed206b463b412782e24c140c6900b1f3251ec6f2411b82e2000429e84fd22961cd47a395431ed206347cc411586360e64023853d09fa55f4abf837f200e402c056843d0aae403c7cc873104a633247f9400189fa06641ca800102364004093811502e205d41f084071d22011c384cde5069b56d40698cd882eb00045d78126822b049c00080e1022a101c8fa41159bca3a4400081270882046c8008199072a03840ba83b120060c6c384846d040a06641ca84fd2b6a1b8437580d3023640040238115001e34241f091f701120d341808605046e1d04401470981a613f40708fcf08da0f848fb8207069905d674887091fe603d47b48199072a13f4ada86e10dd6034c08d9001008e0004093844101c211b41f091f70112094c0ba925503c23e62384c11510aa0482093c127201110ae258900a824f40346f29005000206641ca84fd0762400c0939005033200041d89003086a046c80080e108563794020805900f20e5403d870902e2064c0c88f991ed20364b2b947b034e1b7c805878d088a070c3bec27b019d1c260268115226a10ae802811b200200040cc839509fa03847a1877d076240248018de5008210ac0a7957b1d221e143c491f522961b9c1f08f472cae1c247b48f9909be06cc081477da0121df442ac0531fbd1df67a1900503320e5408a84fd1bca10ac25986df1ae23d1ca578f688967379427e95b520823f7c6608e908857046c800804103320e5427e817119b63a440c981911f323da448f9656824f053c748411b833200041d9900c8003045468590072012046c80080550efa402c000854b1f3206e409380f3226a1bec0c681950d060a9c67884b3121247c48a28622824f3d0c80390090002152c7cc877d201606641ca84fd10c2400c6f281271d4a137c8a58f471ed213cc8028709029e0f845df40018efa402c08d9001200e066427e8d0b085621547a18001085e10b48019005075e0204558904090ab03cc37d88550d060a9c67884ab28b100062158861200600040d68d0d1ed1218608d9001103a0662000d009200e06641ca84fd00021f1436f8ae51bc91f168f28d7106fe0054919442ba00e3e643be900b0236400402a900903320e546f287c510c210ac748486181ba13f4070807b27ba47d41f0840d200a10b422f87a10f3e1b8c37e9657266600247e783c904c64b6c6548ffe8f8b37948038f990efa) (q (ReplayFast.packedGroup 6 0x13f46f280d3035e400c1d095b502fe3da40bc944f02d20054095900082ff379427e9009035e400c1d095b50dca1ecc37087790dbe47941de81e72016000478184f302fe4464800848f06364c5c1c184d92d9610f4465417f877a079c80584f31bca40240d790030742112c06980011e06401c00a817102fe0604aba914706423d0a0d7c3bd03ce402c6f29009035e42f47b441af865e034c0008f0302f2513c12881af20010cae85e84ba864313f429e8321201613cc66880330e7d0c862178cfb0f3a1eb422f84db0bfe4b0a143c3bd03cf3794069805e81f70224afd405fa01240140008f031bca00f427e805f200e0ea42a1806f0dbe1b943d981e701f6487480041e7a3ca4014224844d2006403c30b963a81f7402402f90070a8637941d4843109fa0004781803d00de1b9c3d1845f07c21b7c6b895811e861b943d9808100b2038498684df221a079c067827b10863da407d832106de50448f882868643379480490070752000478184fd007a01bc36f91e5086220748019369070a0c848ad41e780023c0c0da81bb08463e6202fd0091bca0384220805f08da0004781803d09fa03841f0840708023a4480083a7069a05c40bd81791f3244947b4405fa01200047818de509fa017c2318401212640041d380f7891e266202fcde501c2079c0948e3520823f7c1d682a320063a4402f80f71ed1079e29e900900023c0c01e84fd20020e9c24781e700dd0a3e0008f03007a13f42208443200a48c48014263882211a428e836e82b3328c7b440159fe629ac14782531bca00540008f0304c603bc7b49007008613f41a683e107d24014194926f201605647cc8cf31ffd0a3e6f284fd14d61ff2131c01500023c0c02184fd04c606bc6f292992b690a1e01f84da84c7402480380011e06010c27e900507d237941d4834c802b401c80087df200e400427e80011e06402465086ed0e06035c2478c7f002a28c2128c08100023c0c02184fd2b6a0d341f0912724de137c0b48f6883cb03842068d2901020ca4a9a928682b30004781817b0a8e05620d7c39501c2299471a900682d30004781817901de1b7c1ef815f035e402c7ff844b02d1075e07091fd1fe60a1c7ff41b1834e000478180ef1e86379406c8ca5289e1c7c800815f0257137c88c405f8a7a017c0958f9882d3348c7f9412b888202047f98d231ffd017e039843b00be000478184fd01c206ac06a817b1902075c13d873323fa47ec0dd8f391e8503de0008f030a7a05e4804804780023c0c077843b09fa1f0c26f9119200255fca158c7e80830f841f4837100a23a4201dd5f124123692004cde52be21b848e08f668003000401d8009200201047a180f3008e401c2ce96971bca098cbcf8e90808f011c0049001201237941d3810302563e62023c0472006110c00490012012000429e84fd0dca1ecc07b81691bca0e9c26d900d007601047a18001008e400c25690531a16207c15a874903c905a60239003001200ec000833123b650b207bc047200602261d8900c8083011c801803b09fa342c020803301ee03e407a8f69011205a48038175123e12ca0bac4430762207a0b4cde5008203d47b48009200213f448f95f0811303e407b8033008e400c00490012012342c1ca83a3011101060049001201201041d38de4808301047b481691bca3e640049001201200ec000853d09fa038408186e50e6a42d4748807b009a4f748fa812108fa0da4403416980823da427e8f4722961b946f2812b8012400401d800109fa038468595f12b6a401c748855d27ba44048fa40419a1a05a480581b12012002480084fd1f323794020810307961b7c6b8828f025505a601d8dc082070104b2b40478002011c0049696808f00ec0238e91009a266c091832b01c200ec0238e9127ba18341bd80092002000427e8d0b097e14cc29b810322463da42f49006808f0dec01d80010a7a13f40ba9007008e3d0c25f85330a6e155c0b48f9906ee3da2023c32b000205d4803846300124024800839909fa011c6f2900501a610d468f85a304a10cae195900501c200ec8fa8e9100124004804839909fa053c6f2432b81c200ec8fa8e9102ea401c1bd80010a7a13f40238f430656491c2ab8f9906ee57a47b44377ad3242d2023c175200e40240049001073200ec00084fd1bca56d436f91e52afe402c2ab81c32aea3e641c380468657038401d91f51d2240240049001073213f46578789180905d6804800920020e6401d80010a7a10bc2ce80d7238e117a004c03b000213f4070805500120fe424e851f0a2a3a44195900306ee05d4802911908125acc803900b0ac2491c80780d7249e44d47b4872f1e86474c07886192c950dde195832da00640241d08de486570004004851f093a0c9c40e955c82eb379401d80e100120fe4748900909fa2d6a004d009007613f4004900302ea401cafa8e9106562dcc802432b82ea4fe480341758012400c804803b09fa03841ce81750f421b8c196900506562fc4748432b881a47d20bac009200605d41e49009073a10bc22b80550076000429e84fd1bca036c195845f1d220f84ada955d06ee1b941dc87b30b2a030c26d43c9807650b2196d009073a58520bad00320120e74217803b000214f40708175065211f48028d291d22035c19641758936122c8019009073a10bc22b80010a7a) (ReplayFast.packedGroup 6 0x19a4af38b5081ef3884bbe8fba81df3084a86870e81c3309486e8c2281b7036c5cb40df801e445a06dc0db1606525c61140db96a20bf4007860101b64b0c61240db84a6003c173829b1a62537a06cc5f50c022af2058c5fb047e0a94a0240a5963e0292056cffb2c7a41aa052c0a5002602c2052caaf0536004c30591f92bae15d4b0f8089807e021eb2d960c80933e9c7e590e48083084c14d403b93b230c40848a66802744fc33d86ab002600ec242958f01e603f433282bf0b1e0eda01dc0132b4219ec89f86b10d5600ec1db836506be0ee4222846d016650e47928d5b095607d42cd403b80260edc1aa913f0d62567c9b384bf0b360b9c9488efc80270e34acf95a105ce0c140098d75002b0a6c827401385ce0c140f1801309ca3eea009c2e7060a189ca03400995ba51345d3400180260124000881d200100068048013072a00047818de5007a0124004900509fa123c1f18089200d004e6f28013200202b4009900100023c0c27e90091b1203da009c015010e401c6f284fd20120ea4009900b0a862672009c087200e379480483a900760054024832700263e640049005000213f407081b90952265c0f09481008100ee6f28087200e036c00490050092403402d900f08720004781803d00263e6427e80e107c240241d4806f0dce1e8c22f8ff30a86402c0dc844f02ee20aa00ac0a5010e40340098f99001200047818d0f1b0a00ec748913b002a16440b8817925a248ac7b4403b8002029429e8087200e00248028049201a016c807843900263e647818d0b083a00ec0b894c5031e15647b494ef201500ee29e8de5023600ea058c03f2cb5029604390070092403402d900f064e002480280011b0a414c0208c6706de00fcbbd408780920384221846b1a160384024844300263e642098e8880cf1dec033810e8093400c6f2819900023c0c01e804902e200248029003063e004c7cc84fd029e1e0474891c1031e0562024c0131f32038456c80488077004c7cc8009200a000478184fd007a036c01d806f20021b9c3d1845f07c20fa406f8e9080933d0c8018009200a000478184fd1bca00f4196957b0f0a1e248a586e71af63ce2023c3a100de1f1436f4013958e004c02390070a8e03740049005086e06ac03c80011e0613f40438c8102e205cc7b48047200e03740049005002610dc0d5807900023c0c27e8d1500923d0a043c27b01c20a847f9405f8832392c8b0404981da4742023c049001240140239001002610dc0d5807900be4022024c0a5008e37940248de52002004c0008f0309fa40242a2848f074e2674b6689988093000478180472002012400984fd072a01bc37287b32012151490e404781de004c0438f4300023c0c0768009200a10dc0d5807909fa011c8e84087810e37940588f6900fa06ec80480d900b200248028013086e06ac03c84fd01c21514147877d2a1502c66f280d900023c0c02c8009200a004c21b81ab00f2138cabc8721016203be13d8ced1fe5029e01e809dacae48dc382408780023c0c0b8817b2bea3a42009c009200a0004781900b2012004c21a84392006403c0438de5007a595c36f8d710962545c7a14087a01219846f2401380263ffa02fcde500b20e9c06c91cf0205004e804900b001240140008f0301c2071402f84451e023fc400990010092123c18e8de500b20e9c06c81030dbe1b8437187750ef20d2c1f78e9100f632a48078cbf102e069c0d484df1ed246cc7a140139bca402c0e280e100be11147808ff120120024802807900023c0c27e80d900260e843309003201e12c413f94eb1e85004e06c80011e0600f4805805f2012595c37086eb00263a440bd808704a6340c7f940138dc2470436f874700023c0c01e81c501c211147808ff10012401427e807b18ba57d4654825302e2403ca8380130215017e804900b001240140008f0309fa0384803805f01ba152c748807b1952403c6f2803d00760ea4b2b90010dbe1b9c02887470f463fcc093809d24d20a8c1298ff11f9e07b4a83405f80023c0c0bd8014808f03646f240098012402c0538f69021a3a4480483bd01c2379402f90071fe6110420380fb0546400c1d080ef02e257e402340ef80023c0c27e95f5018640042478bbb2afd0026000810d1d2204ac20690011e06029c7b480ef080e401c0008f03201213f4004412b8256008ca10412b8256400419a844b00023c0c0538f6901de0434748900909fa0384685809b02e231fc37f83df02d23e640cb8161297a566426f815f035a3d0c7ff82d90d8d05a60008f032012029c7b480ef034e470c0b49006825704340f28e90814f04ac80584f3037e029c0b891d6814f029c8039009021a3a44095900b089613cc987900100023c0c27e817f1e8603b463f86ff23ca55f485e900282ff04ac228900a82570ef4053900700bf379406d805e814f043474880e10882101c05381710255029e070810d1d22101c22080a70257026c01183d8814f0434748812b2016101c2209009031e3e641ec854500023c0c27e831906520cbc8009003091e0e64053412b89e63952086d00900023c0c041804302563e6406a817b050e0054805817f1ed213cc88c9001091e06047a1810d0a7a249a0c0d5751a42249a0bfc12b1f320a1c80580011e0605ec00a900902d306c40e181d68257402404080011e06)))) (q (q (ReplayFast.packedGroup 6 0x326c4c1442f8c061f5c28783471afa2082216c47b23261252211c20b04f11056a4a89808823268c20a894d0c2a10441f4895e8823185420a894d082259dc3fb87d72bc20b6421189a10ba20a6c2e04423882a2534b3b87f7237a50344b944158bea104421182d90c2a1052211c4230bea10442e889a10c2618cc3fc87e3289a257c215c2132c89108e2fa8411084626843098a790c661fe43f1944d05ce257a211c5f50822108c30895d905b21056a318633040a1fd487a96450829108e30a85f50822426c31987f521ea0b9c20ad42512bd104686e89a481c30b9c070440d89a2132c06d44098d8611e476c91db0a3a457c34d97a50b1658e2014d2bf023a00a49b04401ae5a5c3c6b6811d05622f321fccd610aea3ff21fac47903ea5a8a0f3c1b303cd0fce3048af687d319d45f243e78212531a138cf5b04e10f8e28788ec87bf00ac73343dd8a4a5cea1e5c2fd04b10f262be94e2876f00b44d84397837a486a1c3d05f21110e162888dba870717d41f9438186c21c321bfc4832c6d0dee268871886ef0a9cb8c437185ee510a1b4c5ff2d590d964d6963084b3180412c43559f5a5eaa1a6c2a729710d2e67a84ce866b0ad4b9143318bea383a197c4cb0f510cb61ca95688643015ca3c42159b9a085218cc4c710960d1c6c34317a18e2a449668595056e0c1e6c186b3227d0b665bf8b3b1d660bdc5f182d78c2a396a151c63b27e105663d287b902b10a262b685fd0c2e20b441788310fae1f8c36b97470b520e5c31842878bf24ad2132c6770c2e2f9209bcf4b1c0a04dc787422faa060bf47ce876a842f18348a1979f04f105f61b788b32cb64312095cc952b6d037e597812b01be2d940be828716d505f60958685045d037e095822f04ca29ec300875902fa085c06f426581be182ca4d821316d6175c6ba91f92ba6490c44842179152036c0f6c66b222d05f606f800f2de232cc7c1412b82562dac64d880b102a1d443b981ed16ca00fca4d820514f61d6440686012586096c007817d2de2281a0f6c12b16d6326c40886d72bfe18545b4412b81be0b9c0959645040a51a45b2958d16cd04ae00980df81be2dac0f6800f025600fc1098a7b0eb2599a06fc0df1672085c53d826516ce25ec036823b0e8a1ffc9c08b6884cb2ce44bd806d0256174410b829b1c0909462e895d8842f2cbc06f812b167225ec036823b0e8a4a043ff876f1da6281c3038b470bfe575206fc205025600fc5978b6b2c8a037c82e8b6683db09445b58b3904ca085c5b3866f0d0e2044940812b007e08140f6823a842f0a241288b6b04ca04ac453803f040a1a344089281054e085c1078efb2422012c11d428984a208ba132c26516d60946095897b22ee2cbc503968105fe0942132cb3909aa25ea095cb6502560994143c0df050d04ae59c897b00da2cbc5b28b6b09aa1a34405881302561c5c144833b06862d1c8498107023a5a040a5428996d619b49258b68825725ec26a8b6501b6003c09592ea84cb2cbc59c82e704ca566c4bd81e32d025d5a132c2e716722d9406d834512f601b470582e70cfa0a9c1ea8f071959037e5b4861505122d9459782a316d215bc2fb94630c6608143fb87d7237a037c2c182ff0676281c2b88265168e580406d42a38eb20a2406f8b6485131744aec8a7b165e2b44a4b8b68845f018c5b540df95a22cbc06f8b6b0ce2296206fc0df045e0a22147c3051c110a264bd9137060a1754ba98b3881bf2cbc2fe866901bd0a1eab38b66845f25ec5979177140e078cb4082ff04a208bc5b2427fa5ce3352128c8a91c562ce41838b46845f45dc5978a070bfa19a418296c719ca3e8c7dd84ff1f060a6c34a913283db01b44bd40d781ae280a0f3c18f1a5d004e2eb801283cb17441f341e18d52468c3b98457062e0724ad341d7a89647bc9a641bb8c3e51343f0936c83632fa45e49787278506be0d796a5126d06be4a28a2f099629220d6d5130b3506a674c82351b3d0666494861f1259065e2bb859e83030d9c1ae85de82ff25a41ba41658c2a149c306816482f30aac77e977482d31174a954161847e1224770405f81c6017a0afc23f0511053eb0c922882572b042fa85ff0bfa302c2fa85fd185204ac0a786a30d1a202c3d287b902b217d42fe8c3d10161e9429386a302be041c249849908e60cecaa88cc51a2611041e995350a720adc8a18fb31b71057e90281c9102a1dcc2fa85fd0d4a0c4c5da415988ea12420a7c4cd2cfd04ae2fe85f52cfe30a435184cd029e1a3440587a509261914095414f8bfa053a095c4cd0255053e08495de825717d42fe86a514be2ed40e6936e824f0e042d295730f0d046e67f84b681f7147c89840e181c20a9c67882111482462c07d820b25da4af408d945724b639840978e5105225504a8f411b9dd219f42ee869c81c351a4070959e81f7363c95b40ef99e20844105918b054e0b5c6c7923d25d9038677485dd1dd20e548c486b319e20844520867d0d0a082c8c582a701b6189c9a095372132528c9fe92ed257a5bec9c8873913fa0c6467f9091038614ac846843506fe1e143d984d901c207547d8818d2622188a070cb9b2cda2e6206dcb9701b62aac07780e105ce3ba460f800f01f5043e2fe810daac25822081c22f000103be58180e101b62aac0818c1f0c16084cad280ee8207003c5cb80fb8bfa) (ReplayFast.packedGroup 6 0x23c035956b054e485497b85b10202148c2928517041a14740c085b105760b440f1951f22a653642768ef9082108360fa8053056e06c48414101854e55ac97b85b100d611e408084a509a60adc0d8d61920f10406ab5806b08f2023c9e282a7242a0dcc306913301ba378c26940dd87023614362406ba2ee01ac06e8cb3054e11e406181b1093e545419d8cf104820834b48810084831a0c35688912c0609240ae9541059a12ea106c3811966023c153868325ee15ac313965b0bb608349d181e30b363f32106d7631c9e4bf486d97a725520f0a0d8c06b01ba32cc34184790d6a1abc2a340dd9966023c153868308f2360c1578d892b82520435a86af06c6090460090810b3901ae15382bf011e0e04153868308f20374356860d25ee083403581fb036217642bf802312125a5c233860d2d42535c27692071b5e41aa0d8c0dd054e1ab4b4884d280d708340d882770b92159c0358ffa84ef023c1c085e28363023c15380dd0d5a4bdc34183810c1a08342ec86b5023a189c06190f7154a169cb2d8fc32b32391c0d8420d854e0374356860d0d6a023c341847919fe4f4424f418199fe07ec2e1857e81bb0834600950501ba0a9c0c092f7041a15f4b4e420d854e060406e868306fd060604783812c99040623c92f721724a2c08040dd9802023c1c082a70d0611e40978131041a01541fe92f7121242e41b9803724f607f46dc82770d9657d475e8cf1030246ecb7780dd29fe1584024891b215a15642c58b351382272c4e484e1139915662088a29250a009a06ec3e10b9a10440138feb028e38fc71d8e370a960374afb420d841a0c34185969707021a0c23c85470d8a5baa2a3c55911210ff61ea91bb02b908361c09356811f0a9c87982a7011e4bdc3058213180256c2047c6af11de196412e86a10d56182c15384792b82127c1ad815d0a8e0f5405a82cd05960e44b198fed1e5207141f291e924c6023c1fe8249041a4ffa2a3c47907aa057432c85c087030a9c23c85470b520d6c1b083810d5619643c181e502ba170605a82cd0fe50e062d4860b0a8e0a9c23c92f72796163c60083808b5316a41538d830d06290417396451efe0fd22d4c547054e1a0c23c86b50d661abc2918525093a4bdc484859d27ae1e3c9ef8de08b3b15fc680855980422d0a2a3ccf50d664622157c3531b1109060978485064604043c890592a6e0404120801f006200ac019854722dd09060808033003e00ac018858f22dd04062ac812f0d06563c1d782412b42121419182af020202948ff9164848315640978683090a0c8c157824102030adc0804241825e1a0c24284bb0a560904b228eff0b3504061ea81008483156409786832b1e0ebc2428323014a078c12091648b375d9ca78458b89a2135448d45598066156408b949089af3fe46ef84d68b0712141578e5107aa170a2acc01f090a0abc019802b00621a0cbd1905b24223fb40b745478b16029229cc56d135514c682f95570c0e4fa227ec67f2e0113967998f7920d513760fc8f7904e513661a880330a4e0f4caa2885689af371c0a38f3a8967126426b95ad191212ca1f1c84b0c920f8a24cc47919aa12f407e8498896712cca744499890a00cc00f84991b1101960328f8e89af11e46c484bd2d5612ea04dc0990d72026a25bc595248112ce00f80230957537409944a79cf653244284499aae2162c6f04143881a2f742638bd080cb3f640a1806489231b1c07e933a89171174a43448981e65a74a5f4469891e044426e87670e0d114649a8931199e2502226cd31222d049e14081268897084c15c44498ba2576a21dc2f716bd10de17f8c6d1da50c7e18f892f129607444a9431f93ca5d944ee430ba57e0c2a18ec615189908ee33d82b305ce520c23c91550bb9079e103876b0eda1f5c3a094fd25a506ee03681d5047645b440640f183ce063c6ff4017a12e005c7ae82cd2159005e84b80171e5a03c416590ac81e30adc7f54017858601f47c688250e221b4438586eb01e2020486b807b1d9201fc81990970086005c86f90ad0596407c3648f23063e0c742d190d1223e430a077c1bb01be10c407789330a1a25c40f18b3503a210ec189876b0ede105436b843712f910eea1983051f7510de0dd80df0862175c2e8841112fe117430b8636882b19a463440ef81de25240dd917712e225dc007866b2c3903be21880ef081225f420a85d52ace25fa20ac43101de10244be81bb01be50cc4ad8305215a17f482792ab2a323eec2a2854b232d10262eb8d7481df10240778980881310440dd80df0e86130c8bb897681df06ec21886150bea18cc3fa90f5284a256c8bb82e7085650cc07785dc837710c4361840912e25d044c0918912b60c1433a81bb12fe1b64208815d06624b8c22c8974881310c420486d912fe41744b84409882210244be841512ea0d0c4c094550a1e144c4bb8fc712651056218841507aa0b9c96f4415881225f421886c3220225241038414881325c4208840908621b0c21b8977087225d428f8609087610f499f89490c02078221ec16f04ba0a6a21dc4310a0614444bc89330d42530221cc50f296510de208840908620c5c23c89332ba225d42ff90d2881310c436186690cd625f44bb88a908f2462418295d118b6359c6a58693081110d628e971f094d10c64c18431101243d47ac89808863)) (q (ReplayFast.packedGroup 6 0x160b88073013a0012050d511049e0aa415f409dad9e49740504007a982011c2f98fc704ee183c7e3809d0a421b0c0f281dd2356001c05581a3227a26da003c1a1000e26da0eec17103ba02ac0c641dd8c4e01e403980051d7e3b14763848f268102ae29086c3031e569c62c890a813b02ac1b74029808e1484361809d0052505413981dd18ba063c2b441dd8a4201e403980770346077474f92531d5509ce36195bb06524e3c2af40298db202740148379072a011ca1494c10a4214f40b8807300ee09cc0d080050fda0abc1858ea10efe0bac9c58e971d961694761430b8be601cc03b830b1d3a39b43bf81391d260884420430b80e601dc2478889045e22f2157c07900e63afc7628e6f027211a2050c0a1001a01cc03b8d951d421c0474e427382e20284006807500ee09cc0c7818d1fae3b7c7ba8f710e02372a139c5212b4e4584ae58e630cae0d348af418d8142003403a807904e5027602394c10a421b0c0b880a1001a01d403c846325964bfc3c9809d031a063c20782739f16374c77387011f0d06360d08421217a1364714409d80f201cc205841d1d55011ea6086c3013a09cc02382af2596102c0c684ee84e7027408e8119298201e4039807701560dbc1ba840b083a407474f40ab8b22568204ec11d298217cc139809d0156064413b829b00f201cc7538eab1b2e0e6c9c58ea884ef01cc03b88b5110a236c46c82fd2c4a3b32055c52100ea01cc03b80ab033e39cc0ee92531ce902ae04e852102321b0c055409da9821b0c3c985210a7a05c403c8073055e09dc0c68569080a3b1404e8ebf074e3672157c52103264e0a13bc07500e639d2139c5210d86011c23192cb25fe106c1da818d0d96113c277840307122d22023c6c3231214841ca8119022614f40b880ab008e06342b1809d09e636f2055d20f2679011e0508003015602a403a8073033e13bc7418d910df639ac9c5813f008e39f204ec003015201e40398ec51d1602746ce427190fe19d4a6a426b913a51d444b4249a0b20f12120d2ad1af108ce03c807300ee35746bb8d78841b35e44954203805600cc4038fee8333080c30286850332326c40587d70a4a0474a66820528ed06663368199041a4ecc50f420d993620543b9866d033249ac9d98a0c8407080c17e8989220e094c53f4203801e18149614199840e0c043028e4d23e6003c27f86430d12202c3eb8dc30b11046eb4b8d8522ee012403584790332080c2b086fb0235080e0cc806b01ba38ac0248d852b661be4890419981ba01ac71596970092479c96f835b0c1657246c2917708f214ac891819929fe12bc2ba8e25297e378c01b419980c60c142da8b4117922f6c5178be902ae376a08dcdff0235060651e8b9303a2301a08dc4bf229e12ea06ec04900d64dc2047c6750661021eb758049267e58e2024c06b08f245dc043820b1e7e012401580bd0266080c05980bd03be00ac09982e91c92018c4324049810e082c08d835300d65414b868d830d6601243c782e88093021c105811b06a654141b0808f08f25c2c680867b1e7e0d8c01b973101ba45dc2ed8048820b4bec09f8edc809319ec1dc84af096a04148eb81b31df201244e7953b1395021e08d836306a65a4479e969102360d4ca829177196601ac23c802d0332021c8fa80b70df2060417482038cf64994a234181a2ee10b2043c06b2f5a4b9c8bb811b06c2023c6598479085a0aa4061833b27c606041d780870cf61a5c3588546810f09c4043418184e2030c66a86530cf6080c2d3823d0bb6189cb2d83871d0e1fac1e140dd823601ac23c83ad214e037415c92e719aa19ec17440dd82360eb485383b300d6037415d830705d103761058f3f02360d8419d8cb300d611e46db91732efe018c06e411b80d633d46c4971d0d6a1acc08d82b5041a0f940c082e9108e201c2ed96e6841b01ac6c48cf50d66046c0c0971d2d2e32cc42393950bb60eea0c0c2b70f05046e67a86b3237e5a5c0358479030208343c192e7255604cc08d420d80d633d435a8d8918020ba40ccc11f06ee0ae20c0ccf50d6a35b46598d8900d65c7423c9697237e09cc13c823323ea02dc37c932702370ba433d944681bb19ec0cc88f71246243c492892c811f4b7c035c4790d060a9c03580dd011e1964ab8815d03021a0c8d0811b2ab50606191811b825e0ff2047c06b054e023c06e811b0d0611e40fa974f064604bc90c92b300ae0d4c8a2966902624bdc19d853b1b0a0adc0c08457076628042ab88592dee384a0c0c683283616c4b0c82de82371a0c23c969719ea36248df86af00a607d40c08d010712046c1bf911b0769060623c83232cd248540978131228a14ea06ec0dd00d6023c1c082a70d0611e40c081012e9d060618580dd00d6023c1c082a70d0611e408092f72e9e15acb4b818103c608142ef82411f5d060623c8683054e023c03580dd07020404ba792c48203177c18640dd80d60844080820d01ba394415b806a81bb55ac0c080dd2dd50836ab581810c1a0a9c6f190808303040423c82a72ad64854341806b011e0e041b98181094a045c10682b704d63f92120c59b231e4c6c8f9418188f20a9cab59215020201ac34186b50302045c106d0b7056e02f41f291dd05bd0606ab582a708f2485404783731b11040623c82a72ad64854035808f0202148c95384790d06) (q (ReplayFast.packedGroup 6 0x1d403c8077008e1fc43f787650f7e027403885071a7601a417f85f50c7d01a600386c3000a092403488bc80e3000c03a807703b5011e00386c30006011c038809d80ea01e448385071a7613a447e852b00d64cb2038c07900ee35e2023c07900ee45a40238d790006233c483891d05fe141c1b540478f821d9403a8077008e001c03c80770be201c2043c029000a01e403b8875010e1ef43f28d7910f1021e00386c300060014438824900ea01e469d886f00d3147404340298006001403a807900d221c466f80290f7a21a43f28007000a10ac43b8d3d10f101a6001807500f201a417f88c119be1ef43f288cf000e01e403b8d3d0be22324038c25106f101a6286800300ea01e403980691182337c3e0872d030e073c42240699a8207448c140678cd25e2a006c6692401000e002807900ee000c00688790482019a006c07500f201dc286800d1a821ca439187e5245e35e4008d1af1155003603c889d119e0bec414400380f201dc0068d790fe21fbc3f2872d0eca1e6c0088067000601a2033c00500ea01dc43591af10d900460088007000a092445c92e31189004603c80771af21fc43b28007000a092403a91af01be4b8c450400d800e0014124807500ee21e445588cf122646bc3b187650f3220d480a83790db2238c00692e311e1003603c80730a2652da001c5f500220034001807500f201cc03b82ff0a2607ac76683fb217606240c38459039a019c1a74069800a001c11996c31189001e002887b00d2001c28685110a2624644808b1911e9001e46a800510f60bfc03a807300ee01c444983cb0eaa1cac003407192562354002887b05fe01e403b85f500e2432c40d407191aa01e403b800510f60bfc85d89210bea01d4039866b0c7a24042f787f112da1cb49e94069800a21ec46a807500e6243428382ff000e235403a807900e601dc39487230dea45a41e58d3b112624040c6811b1231001e0c381cd10c50016003874f0f92001403c80770419001e0028007112601a446a4007800a22bc03887630fca001c47a8607124234f44954007800a23540038071245e0bdc08d89010cd6143cb58407191aa01d403b91ae800f001448c88d500ea01dc43181d50ebe22ba002c005000d00a603a807919be49fcaaa4007800e0b9c003802900ea01e40398eb101523df2003c029000e01e40398077060a40a475a904705064a4a034c07300ee0f2a014c00700ea00a4295807100d2220c44e889905f24964665917880d301c4014852b000e01d40398077013a01a4135409d80ea01dc138888080e3027401489270cfa0f14038807500e650a408982e7054e591473b93071dfa45ea04ec029124e01d403b809d05ce3db204ec07500ee0c147b7402980ee027401480a700e63a8c0c89429060a40b204ec00700ea01dc04e888d110622048d787610ed65a3441e409d80f201cc03b809d113a0f2c3a790f50f924fac455409d800e027403a807705f20bcc3b0876b0ec61f9437a8765037202ac0dfc07300ee0f2c46741b980f201dc2a0831102c735e446740ab80f201dc2fd85ef0c7a1aa2054c191285100a6053800724c200a427a867b26a5029e00380a7049a093c066803524e9029e03b8075000e0a6c7b5409d80ea01cc03b88c501be2234034d1af0ec61bd41e5400780d2001c05384ef00e601e403b8e9f1d6a32347194069813a001c053807300f201dc74f80cd09de032c03440a7813a029c06680cb061206e405540a7814e027400381632b5e06fc05492e125560772054c07700e656bc64180a883bb466401980f5225a48141eb41bf8192274a055c0072b5e01cc03b8c83013a02ac64c8305072e4b8433e8e4e8157001c0554163813a058c6b181b98052001c03a80731cf1058e04e9378814f0274003867b014e032c0df81b9038613bca22969a814f02740038e8d0cf601e40398c8f09de466490d84f10062199429d807300f201dc74f80cd08a6113cb2a80a706f102ae03980771d35029e68b822d1d29027605380070156146c0389445034213bcbad83d3013902ae03886a129421834b10816304ea02ac27a83d32a6a1a4480d81f528d902ae03c80731d69029e28d800700ea01cc03b80a71ce654f473c40a7800e01e4039807702c602ac74f8d631d69027615b9534800f01d403c8077014e025c04e800683b723048d788a2831b01d403c8cde81574e2c49384f5269102a68d991270cf63f9c26092c901963192053c8c5122635e43f88765235e037a04ec07500f201cc03b8d5d0f2a48bc1198047915646bc467400780ea01e403b88b911e235e43f88765235e2282002c171015201d403c80770a7a1b0c00280072c4253040238267013a3dcc0c8818f1e123e840559031072a029c6f9409d800e1b0cb108521031a14cc36180070a4209bc0488071013a076c365818f21b200d4734409d8a421b0c2b140478d86001cb108521013a56bcb67938b008e5b3c0c6c6c328624d8c2af409d813a01e4039800729820984755409d800e5304130807500e639d436180072c424e2c014804789ea13cc9a44029a6f24dec8cc4007878a472c003950902b9001e1e291b100f201dc6558d27103231f469540058d8601e40398077000a0f149308c831a4e497c8a08c7d0ac9001636181712982011c0148007014200142078419083a024c0c69309083d) (ReplayFast.packedGroup 6 0x2640658aad14160b9404dc2e70606017497b803f06e90266018802d00420c9c34182a70726089c84082e306ea0b9c02e9087007d017e7a480c6809f00c4010817f2821006e90c805511f500460088035054e00bc011801b02ba0ccc976401b80220ccc011802f006a0a9c00d801d87aa4bb200dc2a7059e55ac67f40118022006c39d871b07461d0a00dc0a9002238bc00d82cb05ce0a9c00e80c9016e032c0db81c5103e158423c8485099e013c15b82a11fb1013eb0c8e01053e0edca3694cc803b004400d91dd1c01006e00880a905ce38bc00b83910bc1005e1c9815d002d004634182a7088633dc071956b00be026400b8011017e08a4af584ad025e4f5c2df8037052e11ac9a98211012a36aa00bc2a70b6e16e422a401181c6110c237801b2d2e02a467b80e3088655ac02f809901ea0b9c15386b10d6a005c06781310a6e58d4af585630caa5b946a9824b215a0cb400894cd009a0642008c205056e004402e92fb020a36d2008c4d5130a0044a554017ad2e00b403f801d00f64a7c00b81910432500c235401b815233dc07184432ad6017c04c80f505ce006c06780172452132426a88492d2e213200dc0a919ee038c221956b00be0a9c05e81312bd6089c2de85c329a2589c97a90bf0952056c15b804f0036071c04d8cfc80370b9c15392f5003657bc690816c82b70a9c7318cfd02da071a07ac44305ce0a9c72583e5019e04c4af582270b7a42fc10881af009a533204cc099017e33b204cc29b00be33dcab580e3054e0264a7c84ad2bd608a415040999f8633dc22182a70afa16f4af5812f026200dc0bb82111cbe04aa02fc0e31972038c2219619015233dcab582a700be02640ad81bd01ea059c03080310afa4bd4a8741679c9609d207ac44301c6056c7199619013202a467b82e7055a00dc07a94cc82b702a4071805f2c3233dc0ad8167056e20ec1568d632a7a149c290943c82cf1e44b5d81a10ab654a20adc0990152038c02f961918d6056c15b8791006e0edc0b3415b81c6110cb0c80a900be06bc4ed8c6b01320b2c67b956b0d060a9c0ad84d32dae16bc7fd40998152038c02f84432c320b3416582e7054e007c04c809b18d605d4123818c835f392c13c418d80ba3fec34c85e282eb02a407182a70886017c1668099013631ac15b821102cf276c0adc2cd05ce36242538da1035e01742aa89348137046473194230336149c4134099803e0084b0c81bd2a1e059c28d84812a4a339cb19405f854e017c0de8099003e013c73181668133017c0de93012c3233dcab582e7054e49448498417080e5334b308031090a01840ba809723ae343c267906880c342fc2ba821880bf58641658cf72ad60a9c030805f0132013415b883b217e0a3404d4099854e0b9cab582cb00c2017cb0c8791006e013ca66405f888633dcab582e70042179c928805f082e3b6c04c86d32a510186b0c8cf702b616ec2d9818d24a242fc20b806101330edc0ce8098831b013c7fd40e381d205bc67b82a7031a038c0978c8d2bd5038e0c680e901ce038c05b8cf701520b9c15381bf056e3234af584ad263236240ba8167094e06bc83441bf831a33dc07482a7191a57ac25681751ff5063607480e3017202cc67b80a905ce0a9c11385b90b7a0b2ca6890bf2c4e4bd40c68e632db2092c8568191815e0cb20c6c2cb01ce038c05b82e7056e46640cd84a7035e42b2054c18d03221a0c67b83d5015258642c182a7044e16f42e180372c4e43fca5141918d0633dc1ea80a92c32160c15393a7095a53d485b82b881530a9c6c680a905bd063678283d5031a06442ee8393018206e61fc964483233c141ea82a70b6e16e425693a6831b3c1415385e308960a6c7cb41899eb613720c3c3672d2d060e46f91a5244a4b54a0c41639eca1ac4ad2415982b2073c0e68ba082b3262c0e889c081fb30ec36c8c3281570b2407e86c6815312b42e140a7abae0fc42f0409d988e088458a4087a95a003c5ca8b4f0026305c03cc6690bfa579a03bd7692de201dc9598905112a21f448788f724423baa03bcd8b08f2045c57f811f1ab60d848ed8cb306ee4674a9092f71dfa0e2419c83b5238a110437c853b097d01d614d8cdc80e7185453340718bfa075a02ec071137e276402e976f132a4ea4035896e80e327644ca80ef0cd601c42fa95e680e30174287851113662514303816513a90176077899512b249ac3b58761237a27645f08da70c96571202cc66b05b9011e17e8538805305643dd87cd1aad004612b80ee800b017402c82388007011c0018005000600a403a80771936202c3b08010808f000c023891d1936202c3a881bf2936223a034c5f50fa1011e001807900ee461c64d402980f201dc014880b237a058a014cc9b0005001664d8d431a79000e014807900ee000c3a787c902c5000e01480050006220c180807300ee0962014c0290006001417f807500e620f40e695950ed61c940c381830a0e1444083888b221a2222002c00510da000c433802980e601dc300822e800f0b9c87140038052000c003807500f2021c02389030a0e01c406d80690e4e1c8c3ad916909d213ac7f4852b0c8a193433d806b09764abc44d40698052011c00180871206141c46282ff00ea01cc034818680e3240c46282ff00ea01e403984750f6e01a60e68852808f001c36180870006))))) (q (q (q (ReplayFast.packedGroup 6 0x44208801b00d6078c94484cf1f91006e00880172c8a0a9caec82d90bfa006c061830d2d221a04b97860d054e0afc8749745009a048407980f9005a1ae47fd828b2b7900b6ba286cf192a4aac0aa92f305c9006e7038b85283e396a00bccf105363fec165904e8023006c1738017002226dc488802d00ae022483e801b002e013c02a8011136e448c25f82cd21390226a6682b726ae3f0c6fd4057802e004448889b700360b9c02b82b726ae3f0c68d4057802e0044488801b05ce178c00b801125720a6c68d402d802e00444888055009e006c1738057005a5334044851f0bc6164c2c695531ff9022600b801100ae02244db402d922226dc15b802d011304ac68d8dfc80af005c0088911136e006c173839b0732022415b802d00ad02261cc839b002e0044488801b05ce178c95c829b1c05015e0958e0280ab005c00894d30e39013e00b801b05ce013c357834b0e85013e00d82e7002e004402782b7136e244422b805703c6022402a859b0bc64ae4b09831e811336242674057802e004400d804f136e0b9c23389110bc6164ca204055802e00447df404f802e00444db801b05ce005c008891108ce00b64b085e28037005c0088f1e802f005c00882a7005a1a0400d8575009e0b9c16682d1263e05742ca9211121200fc02a973309365274303814f107607fc1564055803600b40088681002e013c1688917263d013e2ba8681054e0f54908918b054e242424d949d19e2409c2ca81b0803700b4340801700220a9c00d804f00ae0f5415e805501e6520c24d8665077e42e202bc0570035013e027805785ce178a027c0570d020a9c1ea8909096e16b410193d5013200da00dc02d011200441e48681002e0a9cb26801b05a254fc2e485670b9a111c92b8263017e02dc2bd809b2482013a04dc65f054e00aa044c2e7226d00b601685dd28660a9c04482bf054e00b42ee830d002e026c16a924100d6015c2ee830d0151026e8c58089805a177400b801101120b4400d4089805a177400b808903820b348ee904081130a9c4118017005a17741868011054e0b5415b890929064f4408e85cd082632f4afa86c508c211949f28ffa805b005c016809b01760b4406382b70111031e0168017013602ec16896530536031c2c78ffa818f00b405d82a7057e005c04d830d01fe594c14d82a705aa083c0a8814f20d2570486e94aa81770044016801ba116006c709409b80220b9c8c693a1259e03cca14402d8bc21654b22402ba8e60afa00bc01705ce00b42f0802d0056005c1738011054e1a0404d94cd017657ac11385b1018d02de48480b6818f015415385e32d220574a5f942e81770b9c34082cb0bc62ab42ba92490b9d02dea82948281370a6c04d8011002e00ac01680b7054e354434082e702de2424a41803f029e20ec9ea82ed055902de02a8681053602dcb7f9159024215d421e94be816f015434082a7022e126c05b82e52c3205bc85c40b78d020a9c2d8816f0cc902be18f8199231d00b6015801705ce0044153802d0d020f241868909009e0afc02a96d51aa2541403f807b016602f4a8d81df015e135c41f404f92125764a66948327a254143068c00805b00ac00b80110b9a00b4b0c82cb097e32dc7fd402d80221f9c04d8017054e0b4c05b822d005a00d40fe804f093640f205bc09b00aa004405f82252641026e47d802b8d06005c17382a70056435404d858f016e026c05d9619210d02ee015809b0b1e0a9c1729277017e05747fe40b7861a199204dc2a70056005c17381012482015c04d80a988f2321a04dc2a7020201ac920402b80ae005c17382a70056026cb268cac813700ac00b801100d6015c17382190bc60f2204cc057005a570c10c860d1bc500ae2c780110b2a54fc11485c500560304315402b802e163c00885952a7e0b2c0ae858f1ff9005e15380170d024e9c17096190572089c34083d5054e0c0c01583f925a100ae15395650405005e1538d8d054e005c15c401b8742425a00bc2a723421a0c17140118036026400883270d060a9cab5802b002e586490c9547006d005e0088327054e1a0c04c801b01360e4c015956b05ca0b8400b85bd05ce589c0548151248242b4aec814f09aa132442640a9864e0e4caf196d480571a0c153802b0137033455683912c5500ae193956b29a2007c01582a7072615d4968806b00c24b9a00dc01b025e12b41fe94f88037004404c812f00365a5419383930aea0a9c32f86590b861a0c04d94330aea196432f806b28e65624a8d8ffa813750cc32c82a729224904a66401b8cb20c9c34182a70182006c8a2409980220c9c34182a7004200b401880990cb215f40fe8d5b03ee0e4c65680cd01762ab4035829910460b9c857409980621a0c1538099095a0ff43324099805a0c9c1538099013645dc6ff8cc303c60e4c8ea815d2e5d026e018802d00420c9c341941106ea3bf4b22809b0152085c1db40a9864e00b4018802106ea3bf4a088609009e533487491e1032a583c1c882ad2372005a04dc2a723be039417290e9044a181c14e4099813200841938683054e392465d8da10cca5ccc15b849b21d20dd40548607053502660168021064e1a0c153809b0726089c17182e52ad60264972409b806200b401083270d060a9c556815d05ca026c17040a9806200b401083270d060a9c0b7805f0cca) (ReplayFast.packedGroup 6 0x18049118c8b268614ac0a691d916f5050e189800d8ee6003203ac075028628a417f815b27522f7a0a1c055003601d40ad81670286054491f8a9704a20b640b48bde82cf0154334866b05b20c5c06d40758286006c02a841103aa059c03a816b22ee003c5af8251179d05ae03a815b0822075400d816706221da487a876b284a0154516850d082a094416c407582b610440ea816706221da487a8143284a05ac0f181d5145a143403a96c682d7056c20881d502ce0c443b490f522fa5094296852b167e2f64a2489f082cf059c5ea41699ca650920b3c0550036094416c82f70822075418a93fb0edd056e0ad82f71595056e577841103aa059c0a1815b15d619ac5af415b8822059c0ad801b00aa45dc4f68251005a0b620b3c00f22ee2f020adca6915de10449d8876f0dae51f4b3b41439536006c83f825100a9006e00d82d90bfa053c5ee801b05b22e040a18669181a45dc5154143801e053c5c0801b05b219a42fe911705ee2cf2097c6690c0a48fa00dc055029e238433d81430d561acc00d84791b0633d4a8a835b0912356c097401b829e2bcc5c08bdd0cea238407c800f17a219acb0e8a990312056c10980550c0e0fcc22586950035050e0a78af30cea2f740a18e2b02b7122c1988be68287053c5c08411029e2f44335800f15e6015433d867517ba03e40ea814323d614ac2968bd72652217451585531789053e8b3801720ba2b5a07cc017029e015430582d902b619a430685f302ce185459f8bc715ea0bdcaf393310a1e5264a52852b01f22f4a0b3c6331cb61fd417b90f526da2b2a0adc5f3170603d456b414f80aa0a6c0a7815b040a3fd20a7c14f05b20a6c0b3415b802e056a0b3c017040e056e1828a451e161044bc0904a829f2f54304829b029e005c23385f3060a34d4824815b222e2ddc22d8b7c82b7288c0a8d177001d053e02a829b002e0c1405f86271b5e4142098c01700c5015600b806300a904be332917309565c4a093c0e10a062a22090c51f1426118c212411981b2131477241058a0e1f42080c4470c4103fe98883c081f35994b3a40f5a84a18548cf40e18132031e5cf8c9b1022031ca4d8b991b522e7204cc0c701322e6c04d80f50db2038207ac0170135038e34a8e42818f031c04c8b9b01360a6c067c2e7002e175482040c7950e2e74b088b9e8133185cab38b99013602645cf842b0b462a1c5ce974b237a1fdcb3b40999936204436b80992cee2a1a04cd567013102de2fe9434813702b404d8b9a815b02b40638b99019e036c5ce8adb0cea02dc5bc845d0ade05a430a935108e24d542958a19172a0ef46b240cf818e2e645ce8adb0cea02dc5bc856f0c2a4b645c3851f019e4a9454340cf8bfa18344fa40c7816e2de405f80db08ba2b6c33a8331173902fe2e895a081770ba482040b7815202b60318b9e8153026c5cd85d50db2036c33c8adb071a2cac18282a5015214ac7af94c30246086c7209416815342b49be90b10a8a3eea04dd16715b50266a4d8b9881130d6c0cb407f8c2a306a03dc6670fa1015eb0896f48007000c94d404f80061e3200cc003003101364f095031429005e02682e7002e178c02682e70022013c01f8055970a2d045f482f70bea0b5a027c04f0aea00441028213053605bc7fe889f116e221c12b88e4809f013417385e1002d013602a804d002e0044153868300ae0ae4acd918b023210441ea81f1096e022403f802f00f6020444f88b711d2013c46e92831a260bdc33684cd222a2f0c4758d4e811301541538057057207c41ea918b02260464026801725da56e42d885de80af1a0c02a804d002e462c02b8ee900d633c42ef82110b620f54b6b4057a3160154153804f00ae33c402981f123420f540304057809e462c02a82a71b1a04bc1ea82b900a656e41924055854e1a0c16f96191ca2013400b82b907aa56e42f1404d802e0a9c33e804d05763ba467880530416015417182df01e658641ea803728e2177202ac04d19e20f5400b820b054e0aec0298ee900aa1ac46f185dd0b624bb202ac67d0d35013614d8011009a0b6402b820700aa19f400b82a705863f446fb808905c63d148d08291064a0a4c2d185b90612475402990432072069477696c48113013400882d900ae081c7e8958b1fde015464683d5155a013c33e8017054e0b6c0e08ce90002358c14a902303de022463a9043058640e49ea812724320c6c81b40898bba005a02bc055191a2ab4008804d009e0b6433e82a705862a0c53a8057040a562c935876b0eda1f5c3a0935f046e086c17181c119d2358c13d82952046410c12181ef0e9648ec111880f0b460e4c81c405780223fd202ac04d0cfa0a9ca2f82de809f5864a8d9034809b0a6c02696192069013614d8d330371005e00b80110822013415b804f026e0b34827404f88224aac8ee8f1b1c420514856404da0824aac8ee9078805b17f43348436803710440f19289004d005e00d82a7002e0afc008802d009e013410496a1045a1834bda404f805a0a9c00b82bf00d654ca016c0110036005cb2282a71aa235d416c802d25aa013410d82090c1a36bc313817d218a232c4cf404d9b5e5832016c01b061a0044016865f0ca636bcb0686f7015900b600b82a71cc65a4418692ec80370c341538017057e5a4400d8e63247a4bb4340822702d60ab200dc0172c8a)) (q (ReplayFast.packedGroup 6 0x2782052c17522fa14ac00d808900da00b427f800f013e59cc36184651c3a31ac2b140898112006c042829b01365d7c05280850112006c00b809b05364b7c07d81e3016605640368dd481f75a5c11d8d848167006c0428a4d13c6285c525893b040e06ea052c089010a006c14d809b003601b4702409b9386262c4a8950303ce5142044c01b010a05d4044809b1386262c49d8669061a17f460690d313824b8c4d4409b8112021404d80a52b42078a052c30d002e135c89f86b32b3e1a44183847919ea3d8c82a8837023e1be41ab94e729b9026e00b80b3017a586494881df01ed022600b801b011202cc05e96192522230c439884f03be01b40e68f351bb9022604280890d621ad430696388113005c04280890416026c96f82b7056a1e0c359868f2d45026e0428089013608441058efb0942128c35986af014a1a4c6d940a5a5f20aea04dc21104163beca548c9e8113022416082b9023e0aa4841847d05720aa444882c081134b9c00b86930d2a11e466a92df2dd6026c04493b88137047c159925b1c4a33fc98a4089a5ce322419393df006d021604282130c164b0404d85a12ed225b44238d7f0112005c08f97552f42126c403960305d24b7c349927a81370214109805702ea029404d8f952486175c5238c1d2cb6311433580690bea3e2204dc08504264b0405283f30572005c04d825105d1026e0ba8057010a029404d801b04ba182c0b580fb02a6293c61a837b138905ae00b85e11665054e042825d0c1603ec82e8a1717420dec4c5409b802e026a052c08500ae05d404f81530036005c052816b01373074580809b04a2282460c416b8cd605d43e8882d010a05ac1288177202a2fea0bbc66b087105ae02b817514a6434c5ff4153813e021402b81751f2a02940098c1d0b4e19aca4540a58bea17fc5fe408580ae05d404281531576294c03b8a47183a19ac8a485a725ae174c5ff9105040a02920a9c0130109027e7478beb0a2628fa042c05702a6021497e816b161102160a9801b00ae021455d8ba92ef22ffa042c1530536006c0ba816b151232d450b8b89010a11648698d3f013e32120b5c1530536006c0ba816b061e41743b786d7154657545fd416b8036174405f84672cf241920a9c15302d638ac50a416b80ae054c0b58e2b148d05ae0ba81530c120a6c00b816b02ee061cb9289e1292e282462041779c56003a0b5c5d126ba02fc82082b702ed054e00d805702ea054c5448ba90c0238ac04c866b2292468c5d2845d017e2e820a9c29b002e015c0b5817f02a60ba4698417f8c120a6c0bf8aa920ba0d9c8338ab682ff587482e8d450ba238ac60c416b8cd605ac4f193f72cb905ae33593f7247d054eb0e8aba80af054c0ba805727ee4b0a02bc05702a605fc0c6813125ae05aa0c6c05714860626659813082ff1a8c02b81530cda018c64d8017101605f49d98cb30319015e0a9817f00ae45fa0bfc17f02ea4b0a0bfc15302ea1a8c336934f0c022a720a9c1530bfa06220a9c18902a602dcb9c8c4082a705d496181891936202c3eb8153018608149af96f482a7018c0ba92c309fe062464d880b02fe054cb9c818d82ea29447788c1a82a7005c231860d084a1a0415384350af6464c1ae82270cb6054c3174189a93629345ae8c9b102a1dcc5d1966b138505fe031949b193620543b9817f16ba2934619968b174505fe00b81750bfa4b0c0078cb30a1505f68bf8cb313c105de00790c10a1505ae9fb816b2c2250d46204175940a2cb417d8a1682d7437455c416993be28da0b3c077002d056ea358016829f0e8c00d41338c2a30c207cc61516e902ae04b860d08c60f6c1e78d25192a07ca014c4c7005101d628d860d012e0f4c1a8842680cb45dc5108077176e32cc5c980492a9e2a4a02ac05d0036005c036828e8037015400d905300ca197c2088055003603e400b867b02b65b0c96f91e3179605a433580fb01560adcbd295330b3e0b6403a88910ade3fd45e38fe3145902ae00b80550cf6006c96f80f901f6019433184850906478cad08411057e12dc02a801b02b65b0c5e58169002e0c1403a8ed725221b1c77e8f1505b215bc9de4065802e015418280f9003619ec96f91e32b42104403a856b0cca0aac15882b3214e03ec76b84b1015604cc2b080c91ade4c2c032407582b6381c02a801b2d86053c5e581690cd6059c5938b3d13fe01d40e6907f16bd05a60ad814f00aa2f44512809917a601d40e685f5179e5b1a0b3c15b1c0e05ac00b830500aa006cb61866b02ce11d41528169021228b433a85f5221d05ae02a801b02b65b0c0a78bd716f6289c03a81cd02860b620b4c2a50cd611d433a81690c9e072436d92af1ea905a6152815b0cea2004366872b0ed2366c93c8a1082cf056c00b8ad713da2bb40e681091fb9056e00b801b01f2015496f94c080eb006c05f80548037005c00d40298a5a00a200dc07502ce05a456b815b14222df459390fd16f61204350830500aa006c33c841103c64a246ec82351f3657347d14169860a056c20881e325123e420b3c07502b628445be8e0702ce0b64286820527122e0a0b3c07516fa056c5088ad7116e006c02a80f90ba215d40d68b2721fa2dec35084811bd64f2a0adc07500aa45dc007809900ea2b5c33a8b7d003601540ad825105b24fb45c1415b964e19ac33a8a8317aa) (q (ReplayFast.packedGroup 6 0x3c12884490aea174433c82fd07d2540c308876b0b8e060c69a940e811f004c00c407f8022006402b80bf1616094453686011602003c33593a512c9015e008805720ba2c3a02bc01900ae001c82e807f156e181c2048bfb003611640478c4080ff417405440578006015a008c01905ce005cb608019002e000c00885d500ad0046a198018800700445b08019000659141029494800700440018ace8023006400382f7002201fca3082e70bfa0a6c829800f089901fe001807e8023001c00c80110036027c05882e700f249b400740b1800e0064008801b013e02c4043800f00f1033e17b810c8163001c008801b013e000c3348af914de180caf3401180060e54008807f85ee17f416b8b10800701fc00185fd00320b0c2c080070c1e0c1414d8d37298202c406786151571033e3348207247e4e6c9ec823f168901fe00185fd00fe03d455c407f8cd2006400391770bfa0fa4a3a9503247e01fc295876b001e4bfc3eb9485003502c62fe88d2815b149c36181528007000c2fe86692bce234c30a8b608007001c8bb84ff00060064161800f0d86054c2fe80f517f9000e00386030006143c8bb807f11a5000e00391770c06234c001834700fd000e82e860311a6185462086110006006c00c86790baa457c056862d0fae1fdc1b48c36815b00642ea856b0c51000e301867517da1164aea9651232e1fdc3fc87ff0c3a186c3eb87970e821dcc19e827d07fe001418a83cd0356035437e8002813f04741ee847f29010226268801a810f025c30692ff08c60f3a042c107272d006600c8c9b102a1dcc86e8ba724d62d82041c0d704b5013633a917929ee1af421f82c68033001c00c9177183900660418b130cea00645ff804d187e0d1c5f68c448107020c5b1800700322ffc0268c3f0c0619a41538d5117525224af34083988a006402a9489183a08145b18bff009a30fc30186690b0e1f6c6eb8ba880ab45dc003404d80322ffc003804d04262a4460e94890bfe19ac5b195e7175101360268abb16c6311411f861505f200648108bff00aa52242f585ed1f7a1fdc31a405595762d8c622823f003240840038a91040a4e6c5d4404d988a185455d8b6305f219ac31e8c1d0162059c5894019800e006461f8607009a0d9c6228abb16c63074335861502c2191c5f2404d988a001c00c8c3f0c0e2aec3048527009a15dc2ba937f0b4e020c5b1940d047e1fc43ab83cb175101366228615000e006461f860715762d8c0268c39162501365b18017003230fc304859f040a3114003860715764b5c12a85a68033001c00c8abb16c61404622401982ca3112004c3450035001e02a804d000e027c004878f0d665c22004c175001200640038055009a027c36c8085010e022454480a5a8de2e9a044c00f025e02245594087810e2c3204fc0850012001c04f80a5161e2e9455b80a9a92e3102052c009009a05d47ed861702fa043a04fcab51876099458640078012015404282e7054e19f414d8d33000e3dfcb2291890d660fd46c14019801201540428a4d142e278c00c89f305363f6c0678a4e803300244f18085149a18143348055009a05d4a3a8f85222e14ac52786d92cd2003a004c04d0092027c02a80a9009a1b64052800907c2094c0ba814902b2003c2fe8143015a22fc5d080191315052602a804d01521b64007809f0bfa19a40ba9117142d02a605280a915ba459c5d240a980aa029404f800902ea02a430b810f02924b7c9714149a2ce0faa087c5fd082a3e22059d0f506d502a604f85fd014a19a40048055009a05d45278b0f2662445c606852b25fe295a052c0090c1a01541738de3014a01ac51a40a580aa0b9ca34804c813f01540268085149a027c1738ba328d2015e82e8c3a80130154026808502ea00245268bf900ae027e5868087187641745d140878b46175407e8ba32d1e43243b4852b21ea4e749b9405782b617fc61d806b0c2e021c9d68632801301540ba80570012142c04f9645040a19a408793cd1749027e004850b0cd205d42fe911700ae0024285817506d61ed456e96631749002602b809f0a3a021477980550d8646240ba80a516120022052c0851de60154361918902ea00244f793a92de9027e02a804d0d86462402b866902ea027c2fe9117171202a44738ba4801319a41b587b503c200245d2405780aa013436c850b02ea015c5198b8917ee02260e8814280af013402a86690db205d430187d10fee015c1b48a4b005a270202bc6d9174204d45d340198cd21aa439688030f4e1d6c38a81cf098e04240c2959d1cae052c0a48d6903160d2419f864d08ee194437691fb0032209410e82c480ab015c026808900aa4bf46598a468113015c04285fd187d015602b8085187e05d420a87f70c661854622404d80ae005c02682e900a90136044801b010a01345268ba31386305c0e6806d099604240a5878b2b290136044801b02ea013473889b525d2271a026c0890036013450b80e1065e2e9a026c01b011201b400b804d13e65c9458081cd068a132c3d5404d8112005c00d80a503aa07345258a3f0d860d1426580b309fe3a3c0268153a5be44ca026c9e1009a079c1d540b382ea2e32052c01b011205d4188876b0fae029451f8ff714a102960ba83110ede1b5c8be852b0112005c00d80a5081a4b7c01684ff013e59cc971845721de) (ReplayFast.packedGroup 6 0x740078082803b0d440198527012e01d4689808f066e008c01a82a70039025601a8cb3054e183415f942d012e5d1203dc5f70ade4d7c10282bf0ae250b2022c06300ae04c465982a7000a326c40591bd0fae18342c080450bee15bc977935f067608142b882bf21d25d1404a803701e6029494b950900f5029615382bf01e61834ba286b925e64a84142807b82ba57aca9b402d8a0e19b403d9313005a2e7203dc0a513250116342800500c6326c40587d70262015c0228cb3102a1dccb9f80830d460234778807a811b5cfc1878a1e8107202cb9f841480f726f45ab966b173901161ca82a70c1a0f84129858102e2149c04b95351cca01ec29e846322765b2419d80ab0d4245aca5083d1272600dc15b84231b725d6c9f292ab252e08040cf80d118ca519c9eb85db008a162409d967e808b3c4c0d48045011a1bcc3d1845f0866583203dd56b0b09015e0988cb3000a326c40587d70c1a16046008121040a4d7c42f88ad122a57b4468404f89ee000a002c0571936204436b9677193620543b988110dae4a0402b81990a7a013c1f08131072a01ec06a8685221210c4877861d0c36074c22f81cb000901ee02b819900c601ec00191c901c2326c405868501aa4efc35084810a661f5c2c08131054e53e4969971b2f3a07dc24685db227233c48db90ac80f701ec06a85810312035a03dc057033214f4027405781aa326c40a8773061e020c29e813101aa1604546807b00ae4b0a041c13101aa16040878a8d15164b0c0278cb3016e049cb8d8a8e80f703540cc8a8b19362a14539880a809f01ec0578063017e326c40a877310221b5c40587510fae01ec0b880d502620a9c1ca810d01c210bc4c38a85219e133430d820725a6020cb0940058f3a001402740bf8b024afc06240af8b022b0203dc0af01aa04c403d8cb30186081405f80fd1936202c3eb86670b120cec8df8105000503f62c08aa0817f04c403d8cb30b0202fc3018168817f199c06a8c9b24e2202c3eb807b026232cc06182050b1203f405f407b9936202c3eb807b021e2774af08a1e821f326c40a8773021b035418740af81aa16040cc8a8b015e4a3a06bca8d01ae038203dc0d51936202c2c08ac100f61f5c288810d129e57844de410d81aa326c4058581158201ec28880e1102a1dcc76840fd8676557c7d2800281af140c96140d581aa02dc53e40d581aa3d0434280fd099a276c0318c9b10160a9c2178b290a4e19b43d287d70d4e035c15f8e63020e044c3458493000611cc3509551244d03f621897412e05035e102935f14fd035633681310d4a1a2440587d70802276a05fc33b0b022ca405f8aa101aa172c07088bb23b64b0c062847b161103565948199153e2a1453b88f9251e151477f40bf9652160455080d5150a02fc29e819881ab0c3c2aa848d137102fe2c08aa1068a2a1410f8c9b040e19b4961861b2472202c28880d722a102b63018dc4815312fc1d88560811f0adc42b4029976e023c054802914c1023e0478003015a2dba058c035076d02a682f805d039a023c001850705fe02a4870810c815301740e680a9011e000c5b787531fb902a602e81cd05fe30aca6791b4811f2dbc0478ac3015202c4625408f96de023c53080b118965eccb45876b01aa533c05f8c2a81ab2dbc05886c522d65d8a047c08f176e2dbc058c0d524d5023e5db80298052312c56180a916dd00a662580b1005245dc00796d116de5d8c21d4029a2ee003c047868301fa312c04b82a71cca27541aa802910b6000c22b86a109024bd4a5090f103ee406a086c31116be54b43b4408f96422dbc07e8c4b021a000c28d8481021e14ac27c814d011e27c2087c0b122f9043662580fd0a5a023c8be40fd85ee2dba07ac76b0ed21ee487a9272818b04746b680c529024d84847970b266d038e23a850907d900a629e800f18560f9c0148a6081ab314c3b490f50ed646f49e393ea817f0dc40358b20816307544ea40ad98a60bdc82f8615061e4fc43b5863b00d2231c2818a6122ea30aa054cbb705fa094c29e95030ed61d8405486012c2e1f440a88a6081532edc3208ee321d5029633494088137005c1744099804202548e6408f83aa0172043d43f061d01fe6e884e31c4d01c64db83b50035015e659800e80ab46f43eb856f07064bba00cc6832d0a1992008c01b0b323c1484285770aea33da003c5190007000c00880070036000c4c580571742134400c805503ca4fcc03680e280af000c02a80190d860794008cba50022459c56e4055800e006c0018ba30032015404c834500222b7433a8bed174d004600b800780060064003801102b62e92008c003011e559c5d140078022001c02b8003011e2e8c0b28ba680af0064001808f1746015c5d08b8908b6001c8bb8099068e4d445d340578032000c003801122ee026456e808f17461b640438ba51712185c1a380708023000c544808f014a2e8a001c00300fe015460b80570b46006404d80fd0db200444e1830503aa131c7dc809fa64a412a04dc00722ee000c03f809f0036305c14d809b00da132c701409f8036000c008807f161a19d400c8007013e02b45fc8c3d08b20cc204fc00300fe00445868675186611741988c3c80ff015c00c800704a202fc18b807f0cea023c00d809f156611741988ab8813f023c0038019062e01fc0088057017e)))) (q (q (ReplayFast.packedGroup 6 0x52a00dc39d0035061e1cf801a830b0e8400d4183874a006a0bcc3a7003501b6036801a82db132c00d416988ba006a0b0c3a90035057e261801a82b7137c294415989be14ea0a9c4df23ad04c626f91988237137c0b6400389f2000a086c4fb00050416279800281ff14cc00140fd8a36000a06cc5170005035628a8002818f120400140c5a48a4f6a057d30301fd008601093de815b0bdc667401f803e0f7a03bc8a900ed026e94e853a813314fcb7640978b02269a039c65d29e5015e9f8863b0c8e058200ec10900b900160028057003a2c640018507012e00a4031803302360434039815e803b007402b8b170331025e00280572d2e11e41b3919506b65d440cc401d800a007424a8198803b0014659801b035a007401482892029001600286a30d4e025c2888e5b00e9025e35186a71cb6031a002c0730a22001200ec0571c56060c304809706be118c00e40978bc205ac313809b2135015e019861502b2003c6598017035e061412280ad0a1a015a033d0471eee138c826404d8686006a01dc0db01c2303402a403380760134033860b0066046c6e4403b809a00cc08d8067006603f406a8169012e0414864803a812f45dc0194067806645dc0198153005219a4082804d01fa303408d80d4809b019c0828099026202bc026809680cf026409880af01fa056c17e830f0ede1b5c03380ababaa006a033c067005201dc019406781fa02bc17e830f0ee60264098803300ce1414ac88002813300cc6598097802e0a6c1749646809b00cc03b954f005100ee0b380d6806700ec0ad8033007603f400b815320ba3e540d64033807600cc0d88104806705c4026803b0066000cba68044809b03f406b803b0d4a00cc00180c50a2a01140a98d2d22ce4cc45918213013205e40d6852b21da5ca201dc0fd01b2013408294cf0ed6061c01d8312809b00cc06c866b012e02bc0c480d7015606e428482a501fa0bf40b8830f0ed61db43b487610eb643d4026418981b219ac0c480ab0373579c07e4189812e02bc0198003001e03f417e830f0ed243d480a81ad2e36005a04bc0330006146c06c80fd018a02ac0c481b90a1e04c43068607012e0c3c014876b0fae1d84043848708ae192c7ea82f105de0f4c0a6823d2a6a31840d041b981b203f405581b78cd6579a019c0d90cd603f4281803301aa06dc02e81d5087602aa0dbc03301aa036407e81b1020a139c055413387ce0172019c03302b603f401980af05fa0364281866b0fa21dac93580aa806700cc055403b839a0172019c0d90a0619ac07e8033020a06c4af3403381fa055c01980d729f61d843b5926a80670364099804509be005c231803b0ac2054c29a821300662d244a1403b81fa05c40e4803b1fb904ce07e82f70a0607b2002c005026500a6002802882cf00140b340f9800a03e2032c00500c901de002807680e70014039405d800a01720c0c005030106c60028530835f00142cd403b800a00ea0d6c0050b4d06ae00292288353001487d41a5800a5ec20ccc00525f9065600297a683230014873418d800a4fd20c4c0052f05061e0029776830b00149e74183800a291a0bfc0052e8505f6002977082ef00148664175800a5ad20b5c0052cb505a6002931c82b700149f44159800a15220a9c00520bd054600288d68297001426d4149800a2cda0a1c005176104ee0028bf4826b00145534131800a304a097c0051725049e0028c06824300144794119800a28f2087c00514b5043600289ea820b001453340fd800a2ef206cc0051861035e0028b2481ab001462740c5800a24b2061c00515cd02fe0028abe816f001454940af800a2b22056c005163502ae0028b74814b00145a64095800a2a02047c00515a902160028b5881070014458407b800a29c203ac0051441018e0028a0e80af00144fd4055800a2922022c0052aad00fe002833b068e00a41098f95223a24e40534035800a185456440338c120d640cb402d99661784b5c4005805a001401f80330be618242cb8035007e083c10a92c2806b001401986092936326c40886d7005a1d6453f8135165100ce0198005005a00d427f949b27c24b0c00280452de2001401680352936326c40987cf008a146c3ac8b29160a50ec0014045800a526c4ed403589fe526c0988c9b1016199c65985270a32000c01a89e90fa100d608c86dd01b100ce002949b005a1a14362829b02de1ada016c00529360014016803f040a4f840988033276e1844a0e8c9b10221b5c31c94372c224edc40587510cda303c9a283f7293d00ce098802d000a4f8401f820521ba19b4756943504363974562402d82620014016894306be118c8ab8070805b04c423180050c120d7c00ec1e90a6654c40788560800b326c40a8773101243d4002866d003a49ac4668bb4803b001486e8b6c800b00742c0868501ba001200ec01d005a00d401990dd169500d60168c9b101243d400e866d0066233464d88150ee649ac5c840339936202c3d287d70d0a0f8c04280ac805b007401690dd17e500b60168c9b10221b5c40580e105ee01545ab402d993620543b9830f01c1008eb8d8002803b018c02281311966001402b8095003a326c40587d7237a0a9c1a8807b102a1dcc938860d0046118c9a38003005a0232011c00500c6326c40587d7237a0a9c0988cb3008a0d4403d8057012a) (q (ReplayFast.packedGroup 6 0x396a00cc0e1006a04bc01080191d9a1b5ca2e8032803300dc01a812f016e03840a8802d002e00cc30a80191f2a00a49cc976d08b6008c0234019806618541538e65002e143c0d686270ae600e4014837d0c16084c68e90f312720824666803f014e041c90b801927fe11cc063823d092e48d41434039868e1f5201bc03701c200d4097850f0cd600ec010817d0292016476687d10eca1f9441680330c2a08fc8858d590bda482c32583bd0a56043417a403785fa00d4019861500ae0214052866b0a1e1fea01ac039005a008400b8033006a06b40b58627008a0a6c0d48d49006e0ef47c940458c0e059401440358066005c96b802902ca00cc0bf8501016e00d472d4039805a005c0a4803300724b5c014946f02ca025201cd05d035900de3048943288100b6010802d011e00cc07c919f284900b6010802d0186234c017c615006500b601082f7005a0c3c3b786d728ba035a016c2f7275200ca010c5f500650076098819e8023031c07f84b9009d002e01680110042002c00e85e3053602ea016c01100160372015cfa91c12586c0a086f91e210046005801d05d2008400580111b0a3b040c892948023002c010801d005e18241b3802b05d20042015c02b0b1a0ad401789050016014c15b8213041e0f54030802c805f0474005802b004200bc0058021003a5a5c2338191006d00be2ca82b70312119c0c89094805700ac017403785d2078c0d78faa805f002c02e801d05d20c14b5b402b803a002c17482b90056007494896e8805733d400e84790d6a1274015802f2a42065c2bc92912a0900be01580f3093a1ad400e8053005e16649488d5a805f1abc831802100161782015c00b004255bc24e86b50b3e149428e82b703c606e2010c00b00565d8401081ad00525a5c19d8049196606348bb800502ee57ca010c021003a11e46db402b8042007423c8db700160124659801d035a01dc014856d0c2e3f6c05f81351e9e01ea010cd830d5e11e4a408d891b160124005801d004219fcb9b947325cd00860148669000a0cec659818d035a4d343ed81771009002e017867b003a11e48bb800b023e008401592650092078c96f829b190e560c7c7918f063e3f6c12f402b8042007433d800b20aa11e40158327009a31c2015c021005e33d435985dd227d008600e867b0016415423c8db709fa0e440108cf50d661abc3c1913f0566207a010c01d0cf6002c82a839108f236dc08b811f005e1274182815d29ce01f404080bd252212ec04d915f01f6414a005d177005e19ec00e8d851b060c1c6c4935b03c61ad427f80d90676018c24c95c32b5a3224022838f00b63b3c01b8305023600e4028846700422a84050802b13b6338c00587d10ed60234a2a89f714aa026450d40639b061abc6c48307005e19ec00e847900920ebca39827e808b4d6c6c48307005e19ec00e84b2805f19ec00e88a9008a00bc1838d89093233ac1b6835b0b2a030479e402f808a22a433d801d08f2047c08b905525be4fbc33282a9066a00bc98a404d81961be4aa540459c5622a433d93f303ca17442ba86b10d560c1cbd28598805721446d181611d01007600e802b1152005a015c167003b1a0c03584790056047c022802900d645dc23c86830056047c022817708f201ac34182a70056005c08f8117009a0114659817500c600741c68d93016a33c200ec1ad0cd245dc00288030fb2007467a833b2699018eb0c81aa809b540464340459482321cb2240198d06199400c83271e6100ae341806b08f20a9c6c18d890d5e00aa01dc527008a03f429385210a4a01340318075007603840978065028501d6031804d0a4203f42928527014a037c04280658cd606f4071403b80c6013407e85250a4e13fc032803b0c764cbc35f4065836e04ea01dc4ff2446191401d4063809a148407e85250a4e13fc2968143024e036c33585ff222d013629080470a4e03f4031804d0149018e29080470a4e03f417b812f009b1fa4019404782860bdc06f403ba22200ca00ec1ad034a06b40ca804700760074473804c803b00ec02380630a3a147c09d812f0232007402e81cd1fb9018e023803b0d5e1acc35a8063197a049c09781190a5a5a2c0ab80f480c706b401d804700c601d408796af106a1dcc0d7927880c700ec023815700c6038406d852d01ea5a2a031c133028600740d78fdc809b180c334804d0a3a01540708e5900b9013630183e1032a13fc0ad95f3009a019430180ce8077011c0ca866901b2001c06a80630276180c01d4063800e06b403188e7025d018e06a800701b206b427f80630242049c08c81810a7219cca47968b0c4a1dac3b487710e4a1e9487a87cf0d7e14bc00e818b00ba0d94ace808b0aa1018e47381ac808f06540d6804701b2001c04288e70149011e0d68063008e148c28f80850266037a023c4ff0292011c04a81950b02029447380dd010906962b684ff01fa149c29085250362069406f81bb010906960d88603037e050c0d282f72be506fe33986030cd24d0cb5782f7105a03843eb963e836304ec093812f0a5a06c4b5741bd898e01720d8c8330f9e06c20ddc31900b906e6724805c8363153c02e419981aa03fc063804f2de6000a086c14d0219025e04b834083131a7c02e81891c26425cb7b85570aba005c9964189a12a384c0b0909680df0e54037414b872a) (ReplayFast.packedGroup 6 0xfc82581611bf100962fa8b30802f00040058021008e013401292d1004e1b1c02a803b2c420c8414d804f2dc20c1488982bf014217ccac9852b1dae38c400b4025804e00040108047002201c41c783910b5e4dd402a9621009e1244182807d222600940298093081e3e7c89480c5018e01fc14d904a80a7000429381a108420acc0629274804b0044038804f036603c42108c650655004600580e70042011c3bb804f0022045402940118042011c02b844326ca004401392df00dd0046010829b008e00440138305209605e46fc40118042011c14d816f01ce015c221802526ca1ddc2d7804d009e009c1828491002212ecac9848500e641140948c571cc6561c0334073804e0c14a29904480af00840238777009e014e013937c8043000404c804f00ae014c35881e3264a01cc0c9802080e7009c027805700a64c0c04c80b104564c940f1962301124c44358862b00e6171c73282bf1a8e063c6c0408980a6078c35980888133009c02780570536014c042904e812b011c2d9810100e1024635a932a811f0c3c49a408d8c2e35aa045c0530ac5022637d9322810b469c682401b811202140b0801b1c2d022670d90a3030a42a2042ce1d030e429203fc14f02c201fc716408380aa0002040c0270d8d01f60138305213e0c1485481791c3501ee005803e80f3075426380e0800b0784002407784a2001203ac4490009004e009800480df4b8c002406bace60012034d5a700090196ad0800480c752340024061a982001202ec78f0009016e97f800480b344fc00240578d2e001202ac6950009014e361800480a319ec002404f8cf20012026c5d10009011e2ea800480870adc0004041ac42068c35b8091240d00fe01f8045008242a400082b7008a3f8401380471c3602240af8185046a03bc07089632156428c05690110b7226ea020c03f008201148244041808a009c29e800f0082357c78b8e1b028a03bc02180e112c60bdc88b867520324fc42f289bc8087001470d81450e76009c29e800102be123c021909f0562353485590110d261a542eb85d5264a4e1401695dd1f6e444c12f404981ca02ba01fc03f0081011e0218e1a8083009c18290a8807f00fc0208047008a386a023c001056e009c1828043800a3f8411a9049202242ac2ea8f788083010401f8027008e010c09c813f1b61010e1828f1702961eb43d98d710dca3ce47a380a31f0203c475b804300de386a023c3051c360c140248f1701da3edc0778e7f008e516c01e814d00de1b7c3728d710e6a0494ac081d922f2332ca7d4049827204f477a4041807e01240268045004e3d4c0da86c701d6010478b8e1b029600f43d787b323821b94085806f02e203440ef404d808a009c37d8f528093011401380491ea61be495590488093011470d80450092009c7a987ed008d01260a381451de9011e7db8f1728b63e0401e81a702e6329c0374045804e0c12020c0411ea6009c37d8e1b028a3c5a020c13f1c3500fe0138305007e037c70d806d12ce42a4036898d02f20614855909f2146319c7f08235015a40442dc89ca807f001401383052b42386c8548179030a427c8518c671fc208d482490110b723de201dc41d298900e60b6808901b500de2ff80aa806b17fc2fe8afc8067330c896402980d218ec4664027800a0b9c0004023800a19ec36180d5018e03fc7b040178d82255a000c0050046002c0078001002e004cacf85d52c8a081401480272ed659fc019905d2b1a263a019c991005f579c0774029800a000400b9645040a567c2ea8013004600a418e8c4728c63132014c0050002005cb2282050026008c82e958d1755009e0028001002e567c2ea80130046002c0078027098e0014000801720ea19f4153959f0baa59148d082e30382477481f402781c24174613807916a90006182802700520004011862720f60c7481a8ced225a502a014c0050052175483c4029805e0c147048027001600a48368035006e41cc0c39079006641ba01bc02719da591a01ac0051f8208ac0b1962880530c147048027005100be1828e09004e00bc8368029830600a2017c305005e41bc0058027046241e4019cc671d7100be01383051c12061c014d07319da40d2000c001060a009c2d1823120f2177475c80412069000600280270b4608c400080230f06567c359802922e200bc8d6907b2ada0a041c58ceb076212c40ac919b1c125adc83690731e9a0344af884332ac61b7c7bd8775020a0f1c838402fa55640d2014c305000a168c313959f00261e0c00580270462000401190752ada41dc1c58ceb076241b4839854301b602741a38eb9206a088490f842915f5009e1828027005241d2013c0050046009cacf93030baa41d47d4810301de00b44c889cb12d60bdc2a29330805b088482e895c80572cd48c7825f01664052014c0cd0172008c2378e0902c241ca013c02326060324182802a8047414c0024021856e09e200ec1e3004e1394574825e800b002c0024019803a031a002c023006619ac30a8019000a065403487f7004218ca011c0330c2a038400c805505fe001401080850546579a00cc035005a008400c802302fe0bdc1538e65010a0294041802f035a185c31987f70fae46f4b1f80291a3a182c10997a90066029c104972119a500be00b8f95005200cc07c8de92c01008e00c8021005e))) (q (ReplayFast.packedGroup 6 0xd1c5f68a62800b004428180270cd6005c037851f13ce001499885fd1639005e013801700221a949988034802f00443358503086e297451c8c6314c500560138007001a00040258521002614dc00b801500be14843f686f90339005e003800b004e148400185030002012c03085f30cd6072421d800d002614ac2f986c116e1004e004806b01160ec400b400381fe000a003c0110016001c007c0190bfa009c00e802111a5001e008803f001619ac0038c47175a17f4af380de800f0044007800b0002012c26380131766009c00d801f143a0f9c1c2800700ae2a3a00fc055053600a200dc0110012009c5d984c7001a2e3c1a390f908b61f3403d93b50a9a0ec41d991c5028214ac25f86f91e41004e00784c7004e003c0ea8025010a027a007c00b002200fc02e899113a217f4017400b8002459c00586730c2e17f490187f70ff21f5c3f185ab2499002e008802720ba2b82000c0451bf2009c54a80090022004c02980271ef2002c000853d264a3cd46ec802d0a8a152c4b589d10bfa465a005c0090022000429e803f004e004c02980452522002c01c80491bb215142a58e1f1c36070c07484450df211b414d92050055002e02280010a7a009c0099291001637640248df88003000400793250071003e00480270026014c000801b0062003c00f8a951e69007e004801300a6000400d8031001e36840218027003e091c09e88df1bb100c695580388037006c4e540018062000401c401f8012009c0298da10086091c46f8dbe801f009c022800e8003000401d8033004e2a5496f8061270a007c0408dbe80774aac0138a95000236fc007c6f9001d005600480110536018c01d92ab00a21484030801522c609b409892b08077009c0cc4001801200440918051004e014c1828f5502ba3b5c000837f00720a6c64a92ab196201bc6838e2307b201946cc808d1c320fbc70a4039804e04b2018c0090026052c3d787ad238235c4018403793ae234a016c009004e014c0168de7245a31ec30b8df080630024008805d00a2009c029830501de05740188dbf2b46379c016899112d6274417b85fd010e579c998845709fe14ac03540318012009c182800d0026048c7a38dcf006202a46868046806300240138305001a0144009853701fe13c40a98131097a05c408983af1b5a044470a401b804e459c4b34013808a3872008c01300130034013801b006200444ae867522ce2644026898f00122fb44c94011803603bc17b830f0ede1b5c01b8011007241744d74039801a00442ee801b01de0bdc018866b008a0574013805908a21444b0e8039007601bc4aa8a09128d00ee07782f7004e272c5048966807300c4288801b01de0bdc18787710f9e057c0b48f2a8023006c0068011009a59fc00d80ef05ee00c43359117010e13fc01f845700d100c600d80ef004e00ec01882f7275200f200dc04502ba00340368e1d007237e414d8c9500de04ac70d801b029e3854027807719d5002e00580788073002c01c4015802a0102032c00b2bb90176005976a80b300547934057802a44ca02ac0152c41014e00a805c809f002c1b7403d801626f2018c00b12c500760058b068033002c613401581060032007c00f28263bbc0a28dd8801f387478c8fb8801b002c00a802700621fb40228019007a413c021829b003a09a4032800f264a066c7428b35011e003449f403d80320114708401980320152018c027007a0c1482780198016009c18281f9192a4aac14d8f791a9a20e40aa828502ba013c0088091006243a400c81fa807b002c02b8055003a0a6c1298027152a005402c805319623c6c8098e211c2242cc016803d04d233bc4dd89d101de3aec81786150bfa49ac17b80d32f0a1bc202cc05700aa0a6c1298027152a0054008805904d23aec78d8f571f764e7c688817b0da901660138a951c21015e02a8027152a010c708401d8536009c10980751aea32c4032801c80ab009c182904e80a70054013895d22ce264200ac01500a601540838027026e022402c405580a6005401383051f4605046fc405380aa009c54a8fbb00a6005202ac0652649014e0a08e2080530c148254025860a3ee200ac05500ca002c00a80e1004a131c01383052159000e0638002804b009c1828adf22ce2eb40088f1b209e03dc95586f8802b00a406f800b002a036c335800f20ba0094a7295d92dbe0d7c60140258016036c335800f004a579a014c00b001e009c18281d500a6004c005805705ee49e43b58769082a43d40148c2880af002c566916700ae2d52029c4c703aa009c02c86b31bda014c06380030a56153c3e587d321ea1dcc8bc934b24f22b4a02bc0111f750156013830500da3882029c0111bda3bdc0638db6802b009c18280148007014439e8002808f387c6df95811b5900fe005800e8077002c070402180164d0200bc05126f9000615980008023002c01d8021008e013400b836f0022011470a401180a60084023801102c200fa029c03b0042011c026801706de415c0108047002e01341b7803b251a325469190a0807700840238011009a005c1b780710b72025401d80530306380c6f78e45053644b414182531bea4e2c0f78e392c861d34a834053807600840268047002e004471e806d012d00ee01080470022053c01f4017aad6002c0088021002e009c1828033008e) (q (ReplayFast.packedGroup 2 0x3a000c0110012001c006800b0002012c013800517662b8c33a8003171e01bc02d8a8f0a56081c35d8bb8800700445d98027002a000c009852b18c62ee200ac0111766148406a8a1d08ea04243ee8bb8800b00240088027001619ac0038001009600540118503000a14ac02d962d086e27e452e8a390cea) (ReplayFast.packedGroup 0 0x12014c008800b000600044e885fd004e00dc4b540038022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35515 : (runProg 6 (evenMask 217) (s35515,get4 s35515 0) p35515).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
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
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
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
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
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
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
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
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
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
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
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
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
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
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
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
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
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
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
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
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h24 h28 h31 h52 h56 h63 h64 h68 h76 h84 h90 h93 h94 h96 h107 h108 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s35515 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3833,(R Z7589 u28 28),(R u1 Z3 1)⟩,⟨(R u65 Z856 65),(R Z4968 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1951,Z5732,Z1951,Z1951⟩,⟨(R u62 (R u56 Z2787 56) 62),(R (R Z6834 u24 24) u68 68),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4199 u93 93),(R Z7743 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5233 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6052,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z3059 121),Z6927,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4583,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 Z1520 62),Z5465,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2351 62),Z6392,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3413,(R Z7096 u24 24),Z3413,Z3413⟩⟩,⟨⟨Z670,(R (R (R Z4822 u76 76) u93 93) u117 117),Z670,Z670⟩,⟨Z1788,(R Z5593 u96 96),Z1788,Z1788⟩,⟨Z2560,Z6664,Z2560,Z2560⟩,⟨Z3644,(R Z7365 u31 31),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3876,(R Z7632 u52 52),(R u65 Z22 65)⟩,⟨(R u20 Z926 20),(R Z4989 u96 96),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1972,Z5769,Z1972,Z1972⟩,⟨Z2837,(R (R (R Z6854 u31 31) u52 52) u68 68),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z302 7),(R Z4379 u93 93),(R (R Z7772 u31 31) u108 108),(R u7 Z302 7)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z5262,(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R (R Z2185 u108 108) u122 122),Z6168,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6978 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z488 u76 76),Z4687,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u1 Z1675 1),Z5497,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2390 126),(R Z6460 u31 31),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3446,(R Z7148 u108 108),Z3446,Z3446⟩⟩,⟨⟨(R Z703 u94 94),(R Z4844 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1827,(R Z5625 u96 96),Z1827,Z1827⟩,⟨(R Z2612 u122 122),(R Z6731 u68 68),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3691,Z7428,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3991 u76 76),(R (R (R Z7695 u24 24) u28 28) u52 52),(R u1 Z39 1)⟩,⟨Z1044,Z5014,Z1044,Z1044⟩,⟨(R u71 Z2007 71),(R Z5828 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2937 57),(R Z6877 u68 68),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4439 u96 96),(R Z7812 u108 108),(R u71 Z326 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5299 u117 117),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u107 Z2241 107),Z6236,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z7016,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z557,(R Z4746 u76 76),Z557,Z557⟩,⟨Z1723,(R Z5530 u93 93),Z1723,Z1723⟩,⟨Z2458,(R Z6516 u24 24),Z2458,Z2458⟩,⟨Z3510,(R Z7216 u24 24),Z3510,Z3510⟩⟩,⟨⟨(R u71 Z748 71),(R Z4876 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1876,Z5656,Z1876,Z1876⟩,⟨Z2658,(R Z6756 u68 68),Z2658,Z2658⟩,⟨Z3741,Z7469,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4042 u76 76),(R (R Z7721 u24 24) u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1106,Z5045,Z1106,Z1106⟩,⟨Z2058,(R Z5968 u68 68),Z2058,Z2058⟩,⟨(R u121 Z2962 121),Z6896,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4496,(R Z7846 u52 52),(R u71 Z363 71)⟩,⟨Z1390,(R Z5437 u96 96),Z1390,Z1390⟩,⟨Z2297,(R Z6312 u28 28),Z2297,Z2297⟩,⟨Z3352,(R Z7059 u31 31),Z3352,Z3352⟩⟩,⟨⟨Z625,(R Z4802 u76 76),Z625,Z625⟩,⟨Z1752,(R (R Z5562 u93 93) u117 117),Z1752,Z1752⟩,⟨(R Z2502 u108 108),(R Z6584 u31 31),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3591,Z7299,Z3591,Z3591⟩⟩,⟨⟨(R Z806 u76 76),Z4927,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1924,Z5691,Z1924,Z1924⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z6804 u52 52) u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3784,(R Z7534 u31 31),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3858,(R (R Z7593 u28 28) u108 108),(R u1 Z7 1)⟩,⟨(R Z889 u26 26),(R Z4973 u93 93),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1955,Z5738,Z1955,Z1955⟩,⟨(R u126 Z2815 126),(R (R (R Z6839 u28 28) u31 31) u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z269,Z4215,(R (R Z7750 u28 28) u108 108),Z269⟩,⟨(R u71 Z1165 71),(R Z5239 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),(R Z6068 u31 31),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6939,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z453,(R Z4636 u117 117),Z453,Z453⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R Z5469 u117 117),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨(R u62 Z2360 62),(R Z6409 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3422,Z7112,Z3422,Z3422⟩⟩,⟨⟨Z677,(R (R Z4828 u76 76) u96 96),Z677,Z677⟩,⟨(R u107 Z1793 107),(R Z5600 u96 96),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R Z2586 u52 52),(R Z6704 u52 52),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3651,(R Z7379 u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3880,(R Z7654 u31 31),(R u65 Z27 65)⟩,⟨Z961,Z4995,Z961,Z961⟩,⟨Z1976,(R Z5775 u117 117),Z1976,Z1976⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6858 u68 68),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4403 u93 93),(R (R Z7787 u31 31) u108 108),(R u7 Z308 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5269,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u107 Z2226 107),Z6184,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6985 u24 24),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z517 u43 43),Z4704,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u65 Z1692 65),(R (R Z5510 u93 93) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2396,Z6476,Z2396,Z2396⟩,⟨Z3455,Z7155,Z3455,Z3455⟩⟩,⟨⟨(R u7 Z710 7),(R Z4851 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1836,(R Z5630 u96 96),Z1836,Z1836⟩,⟨(R Z2634 u52 52),(R (R Z6737 u24 24) u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3713,(R (R Z7444 u28 28) u31 31),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4004 u76 76),(R (R Z7700 u24 24) u31 31),(R u1 Z44 1)⟩,⟨Z1050,Z5019,Z1050,Z1050⟩,⟨(R u71 Z2016 71),(R Z5839 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2945 57),Z6884,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4447 u96 96),(R Z7823 u108 108),(R u71 Z330 71)⟩,⟨Z1370,(R Z5308 u117 117),Z1370,Z1370⟩,⟨Z2256,(R Z6252 u24 24),Z2256,Z2256⟩,⟨Z3319,(R (R Z7032 u52 52) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4770 u76 76) u93 93),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1732,(R Z5537 u93 93),Z1732,Z1732⟩,⟨Z2467,(R Z6532 u24 24),Z2467,Z2467⟩,⟨Z3519,(R (R Z7244 u24 24) u108 108),Z3519,Z3519⟩⟩,⟨⟨Z758,(R Z4883 u76 76),Z758,Z758⟩,⟨Z1894,Z5661,Z1894,Z1894⟩,⟨Z2662,(R Z6764 u68 68),Z2662,Z2662⟩,⟨Z3756,(R (R Z7484 u52 52) u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4063,(R (R (R Z7728 u24 24) u52 52) u108 108),(R u20 Z158 20)⟩,⟨Z1114,Z5210,Z1114,Z1114⟩,⟨Z2078,(R (R Z5992 u28 28) u68 68),Z2078,Z2078⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6900,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z370 71),Z4508,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5443,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R Z2319 u61 61),Z6324,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3372,Z7063,Z3372,Z3372⟩⟩,⟨⟨Z647,(R Z4807 u76 76),Z647,Z647⟩,⟨Z1756,(R (R Z5568 u93 93) u117 117),Z1756,Z1756⟩,⟨(R Z2506 u108 108),(R (R Z6596 u31 31) u52 52),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3614,(R Z7322 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z4933 u117 117),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1928,(R Z5703 u117 117),Z1928,Z1928⟩,⟨(R Z2740 u61 61),(R Z6810 u68 68),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3803,(R Z7557 u108 108),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3862,(R Z7600 u31 31),(R u1 Z14 1)⟩,⟨(R u90 Z907 90),(R Z4979 u96 96),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1961,Z5745,Z1961,Z1961⟩,⟨Z2825,(R (R (R Z6844 u28 28) u68 68) u108 108),Z2825,Z2825⟩⟩,⟨⟨Z290,(R Z4240 u117 117),(R Z7758 u28 28),Z290⟩,⟨(R u71 Z1172 71),(R (R Z5243 u96 96) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2157,Z6084,Z2157,Z2157⟩,⟨Z3104,(R Z6961 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R Z466 u26 26),Z4654,(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R Z5484 u117 117),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R u62 Z2367 62),Z6424,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3428,(R (R Z7128 u28 28) u31 31),Z3428,Z3428⟩⟩,⟨⟨Z683,(R (R Z4833 u76 76) u96 96),Z683,Z683⟩,⟨(R u107 Z1808 107),(R (R Z5604 u96 96) u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2598,(R Z6715 u68 68),Z2598,Z2598⟩,⟨Z3666,(R Z7402 u31 31),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3884,(R Z7674 u108 108),(R u65 Z31 65)⟩,⟨(R Z968 u84 84),Z5002,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1986 7),(R Z5784 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),(R Z6862 u68 68),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4416 u93 93),(R (R Z7794 u31 31) u52 52),(R u7 Z317 7)⟩,⟨(R u90 Z1316 90),Z5275,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u107 Z2233 107),(R Z6200 u31 31),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3201 126),(R Z6995 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4736 u76 76),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u65 Z1700 65),(R (R Z5515 u93 93) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2423 u43 43),(R (R Z6493 u24 24) u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3470,(R Z7191 u24 24),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4855 u76 76) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1850,(R Z5636 u96 96),Z1850,Z1850⟩,⟨Z2643,(R Z6743 u68 68),Z2643,Z2643⟩,⟨Z3727,(R Z7452 u28 28),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4022 u76 76),(R (R Z7704 u24 24) u31 31),(R u65 Z68 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5032 u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2022 71),Z5855,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2954 121),Z6888,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z334,(R (R Z4456 u96 96) u117 117),(R (R Z7828 u52 52) u108 108),Z334⟩,⟨Z1375,(R Z5424 u93 93),Z1375,Z1375⟩,⟨Z2260,Z6268,Z2260,Z2260⟩,⟨Z3326,Z7040,Z3326,Z3326⟩⟩,⟨⟨Z603,(R Z4776 u76 76),Z603,Z603⟩,⟨Z1739,(R Z5544 u93 93),Z1739,Z1739⟩,⟨(R Z2480 u64 64),(R Z6548 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3528,(R Z7254 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z774,(R Z4889 u76 76),Z774,Z774⟩,⟨Z1899,Z5667,Z1899,Z1899⟩,⟨Z2694,(R Z6771 u68 68),Z2694,Z2694⟩,⟨Z3763,(R (R Z7512 u24 24) u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z194,Z4091,(R (R Z7735 u28 28) u31 31),Z194⟩,⟨(R Z1123 u94 94),Z5220,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2082 u120 120),(R Z6012 u68 68),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3022 57),(R Z6913 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4539 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1470 u31 31) u61 61),Z5448,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2334,Z6340,Z2334,Z2334⟩,⟨Z3378,Z7074,Z3378,Z3378⟩⟩,⟨⟨Z652,(R (R (R Z4813 u76 76) u93 93) u96 96),Z652,Z652⟩,⟨Z1760,(R (R Z5577 u93 93) u117 117),Z1760,Z1760⟩,⟨(R u57 Z2515 57),Z6628,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3618,Z7335,Z3618,Z3618⟩⟩,⟨⟨(R u65 Z840 65),Z4956,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1935,Z5712,Z1935,Z1935⟩,⟨(R Z2745 u61 61),(R Z6817 u68 68),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3809,(R Z7568 u28 28),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R Z7621 u52 52),(R u1 Z18 1)⟩,⟨(R Z913 u84 84),(R Z4984 u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1966,Z5763,Z1966,Z1966⟩,⟨(R u56 Z2832 56),(R (R Z6850 u31 31) u68 68),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z294,(R Z4319 u96 96),(R (R Z7765 u28 28) u108 108),Z294⟩,⟨(R (R Z1229 u84 84) u96 96),Z5253,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2162,Z6112,Z2162,Z2162⟩,⟨(R Z3119 u122 122),(R Z6969 u52 52),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u90 Z483 90),Z4667,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1659,(R Z5490 u117 117),Z1659,Z1659⟩,⟨(R u126 Z2382 126),Z6440,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3439,(R (R Z7141 u31 31) u108 108),Z3439,Z3439⟩⟩,⟨⟨Z696,(R Z4839 u76 76),Z696,Z696⟩,⟨Z1820,(R Z5611 u96 96),Z1820,Z1820⟩,⟨(R Z2607 u122 122),(R (R Z6722 u31 31) u68 68),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3675,(R Z7413 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z35,(R Z3976 u76 76),(R (R Z7690 u24 24) u28 28),Z35⟩,⟨(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),Z5007,(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52)⟩,⟨(R u7 Z1993 7),Z5821,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u56 (R (R Z2904 u24 24) u52 52) 56) u64 64),(R (R Z6870 u68 68) u108 108),(R (R u56 (R (R Z2904 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2904 u24 24) u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4427 u96 96),Z7800,(R u71 Z321 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5288 u117 117),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R (R u107 Z2237 107) u108 108),Z6216,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨(R u63 Z3228 63),(R (R Z7005 u31 31) u108 108),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z550,(R Z4741 u76 76),Z550,Z550⟩,⟨Z1706,(R Z5525 u93 93),Z1706,Z1706⟩,⟨(R u107 Z2440 107),(R Z6504 u24 24),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3495,(R Z7198 u108 108),Z3495,Z3495⟩⟩,⟨⟨(R u71 Z740 71),(R Z4862 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1869 u68 68) u108 108),(R (R Z5643 u96 96) u117 117),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2649,(R Z6751 u68 68),Z2649,Z2649⟩,⟨Z3735,(R (R Z7457 u31 31) u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4028 u76 76),(R Z7713 u24 24),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1100 u24 24),(R Z5038 u117 117),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u56 Z2042 56),Z5890,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2958 121),(R Z6892 u31 31),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4471,(R Z7839 u108 108),(R u7 Z339 7)⟩,⟨Z1379,(R Z5432 u96 96),Z1379,Z1379⟩,⟨(R Z2266 u43 43),Z6300,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3337,Z7046,Z3337,Z3337⟩⟩,⟨⟨Z615,(R Z4782 u76 76),Z615,Z615⟩,⟨Z1744,(R Z5549 u93 93),Z1744,Z1744⟩,⟨Z2490,(R Z6572 u31 31),Z2490,Z2490⟩,⟨Z3572,(R Z7268 u108 108),Z3572,Z3572⟩⟩,⟨⟨Z783,(R (R Z4899 u76 76) u117 117),Z783,Z783⟩,⟨(R Z1920 u117 117),(R Z5683 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2713 u120 120),(R (R Z6784 u31 31) u68 68),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3778,(R (R Z7518 u24 24) u108 108),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4107 u117 117),(R (R (R Z7739 u28 28) u31 31) u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5225 u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6032,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z3046 121),(R Z6923 u31 31),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4560,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 Z1509 62),Z5456,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2344,(R Z6368 u31 31),Z2344,Z2344⟩,⟨Z3385,(R Z7080 u52 52),Z3385,Z3385⟩⟩,⟨⟨Z657,(R (R Z4818 u76 76) u93 93),Z657,Z657⟩,⟨Z1764,(R Z5588 u96 96),Z1764,Z1764⟩,⟨(R u121 Z2542 121),(R Z6648 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3633,(R Z7346 u24 24),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z849 65),Z4961,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1945,Z5726,Z1945,Z1945⟩,⟨(R u62 Z2780 62),(R (R (R Z6830 u24 24) u31 31) u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3828,(R (R Z7584 u24 24) u108 108),Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3840,(R Z7590 u28 28),(R u1 Z4 1)⟩,⟨Z859,(R Z4969 u93 93),Z859,Z859⟩,⟨Z1952,Z5733,Z1952,Z1952⟩,⟨(R u62 Z2789 62),(R (R (R Z6835 u24 24) u68 68) u108 108),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z247,(R Z4203 u96 96),(R (R Z7744 u28 28) u108 108),Z247⟩,⟨(R u71 Z1158 71),(R Z5235 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6056,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6928 u108 108),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4623,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1600 u93 93) u96 96),Z5466,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R u62 Z2354 62),Z6400,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3415,(R Z7097 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z673,(R (R Z4824 u76 76) u93 93),Z673,Z673⟩,⟨(R Z1789 u43 43),(R (R Z5594 u96 96) u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2581 u52 52),Z6672,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3645,(R (R Z7366 u31 31) u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3877,(R (R Z7633 u24 24) u28 28),(R u65 Z23 65)⟩,⟨Z943,Z4991,Z943,Z943⟩,⟨Z1973,(R Z5770 u117 117),Z1973,Z1973⟩,⟨(R u63 Z2839 63),(R (R Z6855 u31 31) u68 68),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4391 u93 93),(R Z7777 u31 31),(R u7 Z304 7)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z5263,(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6172,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u62 Z3191 62),Z6979,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z493,Z4688,Z493,Z493⟩,⟨(R u1 Z1677 1),(R Z5499 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u126 Z2391 126),Z6464,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3451,Z7149,Z3451,Z3451⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4845 u76 76) u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1829,(R Z5626 u96 96),Z1829,Z1829⟩,⟨Z2613,(R Z6732 u68 68),Z2613,Z2613⟩,⟨Z3696,(R (R Z7435 u24 24) u31 31),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3996 u76 76) u93 93),(R (R Z7696 u24 24) u28 28),(R u1 Z40 1)⟩,⟨Z1046,Z5015,Z1046,Z1046⟩,⟨(R u71 Z2010 71),Z5830,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2939 57),(R (R (R Z6879 u52 52) u68 68) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4440 u96 96),(R (R Z7813 u52 52) u108 108),(R u71 Z327 71)⟩,⟨Z1341,Z5301,Z1341,Z1341⟩,⟨Z2253,Z6240,Z2253,Z2253⟩,⟨(R u126 Z3302 126),(R Z7018 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z559,(R (R Z4747 u76 76) u117 117),Z559,Z559⟩,⟨Z1724,(R Z5532 u93 93),Z1724,Z1724⟩,⟨Z2459,(R Z6524 u24 24),Z2459,Z2459⟩,⟨Z3512,(R Z7217 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z749 71),(R Z4877 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1879,Z5657,Z1879,Z1879⟩,⟨Z2659,(R Z6759 u68 68),Z2659,Z2659⟩,⟨Z3752,(R Z7470 u108 108),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4043 u76 76),(R (R Z7723 u24 24) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,(R Z5047 u117 117),Z1108,Z1108⟩,⟨Z2067,(R Z5972 u68 68),Z2067,Z2067⟩,⟨(R u121 Z2963 121),(R Z6897 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4499 u117 117),(R Z7848 u52 52),(R u71 Z364 71)⟩,⟨Z1391,(R Z5438 u96 96),Z1391,Z1391⟩,⟨Z2310,(R Z6313 u31 31),Z2310,Z2310⟩,⟨Z3353,Z7060,Z3353,Z3353⟩⟩,⟨⟨Z629,(R Z4803 u76 76),Z629,Z629⟩,⟨Z1753,(R Z5564 u93 93),Z1753,Z1753⟩,⟨(R Z2503 u108 108),(R (R Z6588 u31 31) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3594,Z7300,Z3594,Z3594⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z4929,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1925,(R Z5694 u117 117),Z1925,Z1925⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z6807 u24 24) u68 68),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3787,(R (R Z7537 u31 31) u52 52),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3859,(R Z7594 u28 28),(R u1 Z11 1)⟩,⟨(R u90 Z895 90),(R Z4974 u93 93),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1956,(R Z5739 u117 117),Z1956,Z1956⟩,⟨(R u126 Z2816 126),(R (R Z6840 u28 28) u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z270,Z4223,(R (R Z7752 u28 28) u52 52),Z270⟩,⟨(R u71 Z1167 71),(R Z5240 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2136,Z6072,Z2136,Z2136⟩,⟨(R (R Z3094 u28 28) u64 64),Z6940,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z461 u26 26),Z4642,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5481,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u62 Z2362 62),(R Z6412 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3424,(R (R Z7119 u24 24) u31 31),Z3424,Z3424⟩⟩,⟨⟨Z678,(R (R Z4830 u76 76) u96 96),Z678,Z678⟩,⟨(R u107 Z1796 107),(R Z5601 u96 96),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2589,Z6708,Z2589,Z2589⟩,⟨Z3658,(R Z7384 u108 108),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3881,(R (R Z7656 u31 31) u108 108),(R u65 Z28 65)⟩,⟨(R Z964 u84 84),Z4997,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1977,Z5777,Z1977,Z1977⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z6859 u68 68) u108 108),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4407 u93 93) u117 117),(R (R Z7789 u31 31) u52 52),(R u7 Z310 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5270,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u107 Z2228 107),Z6188,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3195 126),(R Z6986 u24 24),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4715 u117 117),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u65 Z1694 65),(R (R Z5511 u93 93) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2401,Z6484,Z2401,Z2401⟩,⟨Z3456,(R Z7165 u52 52),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z714 7),(R Z4852 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1844 u52 52),(R Z5632 u96 96),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2635 u52 52),(R (R Z6738 u28 28) u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3715,(R Z7448 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4010 u76 76),(R (R (R Z7701 u24 24) u31 31) u108 108),(R u1 Z45 1)⟩,⟨(R Z1072 u117 117),Z5029,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2018 71),Z5841,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2946 57),Z6885,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4450 u96 96),Z7824,(R u71 Z331 71)⟩,⟨Z1372,(R Z5419 u93 93),Z1372,Z1372⟩,⟨Z2257,(R Z6256 u28 28),Z2257,Z2257⟩,⟨Z3320,(R Z7033 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4771 u76 76) u96 96),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1734,(R (R Z5538 u93 93) u117 117),Z1734,Z1734⟩,⟨Z2472,(R (R Z6533 u28 28) u31 31),Z2472,Z2472⟩,⟨Z3521,(R (R Z7246 u24 24) u52 52),Z3521,Z3521⟩⟩,⟨⟨Z764,(R Z4884 u76 76),Z764,Z764⟩,⟨Z1895,Z5664,Z1895,Z1895⟩,⟨Z2663,(R Z6767 u68 68),Z2663,Z2663⟩,⟨Z3758,(R Z7486 u52 52),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4067 u93 93),(R (R Z7732 u24 24) u52 52),(R u20 Z160 20)⟩,⟨Z1115,Z5212,Z1115,Z1115⟩,⟨(R Z2079 u120 120),(R (R Z5996 u31 31) u68 68),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6901,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z387,Z4516,Z387,Z387⟩,⟨Z1455,Z5444,Z1455,Z1455⟩,⟨(R Z2320 u61 61),Z6328,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3373,(R Z7064 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R Z649 u93 93),(R Z4808 u76 76),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1757,(R Z5570 u93 93),Z1757,Z1757⟩,⟨Z2507,(R Z6600 u31 31),Z2507,Z2507⟩,⟨Z3615,(R Z7332 u24 24),Z3615,Z3615⟩⟩,⟨⟨Z811,Z4935,Z811,Z811⟩,⟨Z1929,Z5709,Z1929,Z1929⟩,⟨(R Z2741 u61 61),(R Z6811 u68 68),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3805,(R (R Z7562 u52 52) u108 108),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3863,(R (R Z7603 u31 31) u52 52),(R u1 Z15 1)⟩,⟨(R u90 Z908 90),(R Z4980 u96 96),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1962,(R Z5748 u117 117),Z1962,Z1962⟩,⟨(R u56 Z2826 56),(R (R (R Z6846 u28 28) u52 52) u68 68),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z291,Z4247,(R (R Z7759 u28 28) u108 108),Z291⟩,⟨(R u71 Z1174 71),(R Z5245 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2159,Z6100,Z2159,Z2159⟩,⟨Z3106,Z6963,Z3106,Z3106⟩⟩,⟨⟨(R u90 Z472 90),(R Z4659 u117 117),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R (R Z1630 u24 24) u31 31) u64 64),Z5486,(R (R (R Z1630 u24 24) u31 31) u64 64),(R (R (R Z1630 u24 24) u31 31) u64 64)⟩,⟨(R u62 Z2368 62),Z6428,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3430,(R (R Z7133 u28 28) u108 108),Z3430,Z3430⟩⟩,⟨⟨Z689,(R (R (R Z4834 u76 76) u96 96) u117 117),Z689,Z689⟩,⟨Z1814,(R Z5606 u96 96),Z1814,Z1814⟩,⟨Z2599,(R Z6716 u68 68),Z2599,Z2599⟩,⟨Z3668,Z7404,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3885,(R (R Z7683 u52 52) u108 108),(R u65 Z32 65)⟩,⟨Z969,Z5004,Z969,Z969⟩,⟨(R u7 Z1987 7),Z5817,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u56 (R (R Z2900 u24 24) u52 52) 56) u64 64),(R Z6864 u68 68),(R (R u56 (R (R Z2900 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2900 u24 24) u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4422 u96 96),(R (R Z7796 u31 31) u52 52),(R u71 Z318 71)⟩,⟨(R u90 Z1317 90),Z5285,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u107 Z2234 107),Z6204,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3202 126),(R Z6996 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4737 u76 76) u93 93),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1701 65),(R (R Z5516 u93 93) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u107 Z2428 107),(R (R Z6496 u24 24) u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3471,(R Z7192 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z733 71),(R Z4857 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1856,(R Z5638 u96 96),Z1856,Z1856⟩,⟨Z2645,(R (R Z6744 u68 68) u108 108),Z2645,Z2645⟩,⟨Z3729,(R Z7453 u31 31),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4023 u76 76),(R Z7705 u24 24),(R u65 Z69 65)⟩,⟨Z1076,Z5034,Z1076,Z1076⟩,⟨(R u71 Z2023 71),(R Z5858 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2955 121),Z6889,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4462 u96 96),(R Z7829 u108 108),(R u7 Z335 7)⟩,⟨Z1376,(R Z5426 u93 93),Z1376,Z1376⟩,⟨Z2261,Z6272,Z2261,Z2261⟩,⟨Z3328,(R Z7042 u24 24),Z3328,Z3328⟩⟩,⟨⟨Z605,(R Z4777 u76 76),Z605,Z605⟩,⟨Z1740,(R Z5545 u93 93),Z1740,Z1740⟩,⟨Z2482,(R Z6552 u28 28),Z2482,Z2482⟩,⟨Z3531,(R Z7260 u31 31),Z3531,Z3531⟩⟩,⟨⟨Z775,(R (R Z4890 u76 76) u117 117),Z775,Z775⟩,⟨Z1902,(R Z5668 u117 117),Z1902,Z1902⟩,⟨Z2695,(R Z6773 u68 68),Z2695,Z2695⟩,⟨Z3764,(R (R Z7513 u24 24) u31 31),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4092,(R (R Z7736 u28 28) u31 31),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1124 u94 94),(R (R Z5222 u93 93) u96 96),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2083,(R (R Z6016 u68 68) u108 108),Z2083,Z2083⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6920,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z415 65),Z4545,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1471 u31 31) u61 61),Z5449,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2336,Z6348,Z2336,Z2336⟩,⟨Z3380,Z7075,Z3380,Z3380⟩⟩,⟨⟨Z653,(R (R Z4814 u76 76) u93 93),Z653,Z653⟩,⟨Z1761,(R Z5579 u93 93),Z1761,Z1761⟩,⟨(R u57 Z2518 57),Z6632,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3619,Z7337,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z843 65),Z4958,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1936,(R Z5713 u117 117),Z1936,Z1936⟩,⟨Z2772,(R Z6823 u68 68),Z2772,Z2772⟩,⟨Z3823,(R (R Z7578 u24 24) u28 28),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3873,(R Z7623 u108 108),(R u65 Z19 65)⟩,⟨Z917,(R Z4985 u96 96),Z917,Z917⟩,⟨Z1968,(R Z5764 u117 117),Z1968,Z1968⟩,⟨(R u63 (R u56 Z2833 56) 63),(R (R Z6851 u31 31) u68 68),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨Z295,Z4343,(R (R Z7768 u28 28) u52 52),Z295⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R Z5254 u117 117),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨Z2171,(R Z6128 u24 24),Z2171,Z2171⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6973 u31 31),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z484,Z4668,Z484,Z484⟩,⟨(R u1 Z1663 1),Z5492,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2384 126),Z6448,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3441,(R (R Z7143 u31 31) u52 52),Z3441,Z3441⟩⟩,⟨⟨(R Z699 u94 94),(R Z4841 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1822,(R Z5612 u96 96),Z1822,Z1822⟩,⟨(R Z2608 u122 122),(R Z6723 u68 68),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3677,(R Z7414 u31 31),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3982 u76 76),(R (R Z7691 u24 24) u28 28),(R u1 Z36 1)⟩,⟨(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R Z5008 u117 117),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52)⟩,⟨(R u7 Z1995 7),Z5823,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2933 57),(R (R Z6872 u52 52) u68 68),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4428 u96 96),(R Z7801 u52 52),(R u71 Z322 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5290,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6220 u108 108),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7007 u31 31) u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z551,(R Z4743 u76 76),Z551,Z551⟩,⟨Z1712,(R Z5526 u93 93),Z1712,Z1712⟩,⟨(R Z2451 u127 127),(R Z6508 u24 24),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3501,(R Z7200 u52 52),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z742 71),(R Z4863 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z5645 u96 96),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2651,(R (R Z6753 u24 24) u68 68),Z2651,Z2651⟩,⟨Z3737,(R (R Z7459 u31 31) u52 52),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4030 u76 76),(R (R Z7714 u24 24) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1102 u24 24),Z5040,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u56 Z2044 56),(R Z5918 u31 31),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2959 121),Z6893,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4475,(R Z7842 u52 52),(R u7 Z341 7)⟩,⟨Z1384,(R Z5433 u96 96),Z1384,Z1384⟩,⟨(R Z2267 u43 43),Z6304,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3339,(R Z7049 u108 108),Z3339,Z3339⟩⟩,⟨⟨Z618,(R (R Z4799 u76 76) u93 93),Z618,Z618⟩,⟨Z1746,(R Z5559 u93 93),Z1746,Z1746⟩,⟨Z2495,(R Z6576 u31 31),Z2495,Z2495⟩,⟨Z3575,(R Z7283 u108 108),Z3575,Z3575⟩⟩,⟨⟨Z788,(R Z4923 u93 93),Z788,Z788⟩,⟨(R Z1921 u117 117),Z5685,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6785 u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3780,(R (R Z7520 u24 24) u52 52),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4115,(R (R Z7740 u28 28) u31 31),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,(R Z5228 u93 93),Z1129,Z1129⟩,⟨(R u121 Z2115 121),Z6036,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6924,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4562,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 Z1510 62),Z5457,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2345,Z6372,Z2345,Z2345⟩,⟨Z3386,(R Z7084 u24 24),Z3386,Z3386⟩⟩,⟨⟨Z663,(R (R Z4819 u76 76) u93 93),Z663,Z663⟩,⟨Z1765,(R Z5590 u96 96),Z1765,Z1765⟩,⟨(R u121 Z2547 121),Z6652,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3637,(R (R Z7353 u28 28) u31 31),Z3637,Z3637⟩⟩,⟨⟨(R u65 Z851 65),Z4964,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1948,Z5727,Z1948,Z1948⟩,⟨(R u62 Z2781 62),(R (R Z6831 u24 24) u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3829,(R (R Z7586 u24 24) u52 52),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3841,(R Z7591 u28 28),(R u1 Z5 1)⟩,⟨Z864,(R Z4971 u93 93),Z864,Z864⟩,⟨Z1953,(R Z5734 u117 117),Z1953,Z1953⟩,⟨(R u62 Z2790 62),(R (R (R Z6837 u24 24) u52 52) u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z267,Z4207,(R (R Z7746 u28 28) u52 52),Z267⟩,⟨(R u71 Z1161 71),(R Z5236 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6057 u24 24),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3071,(R Z6937 u31 31),Z3071,Z3071⟩⟩,⟨⟨Z436,Z4624,Z436,Z436⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),Z5467,(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R u62 Z2356 62),Z6404,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3417,Z7102,Z3417,Z3417⟩⟩,⟨⟨Z675,(R (R Z4826 u76 76) u96 96),Z675,Z675⟩,⟨(R Z1790 u43 43),(R Z5596 u96 96),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2582 u52 52),Z6680,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3647,Z7370,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3878,(R (R Z7634 u24 24) u31 31),(R u65 Z25 65)⟩,⟨Z954,Z4992,Z954,Z954⟩,⟨Z1974,Z5772,Z1974,Z1974⟩,⟨(R u63 Z2843 63),(R Z6856 u68 68),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4392 u93 93),(R (R Z7778 u31 31) u108 108),(R u7 Z305 7)⟩,⟨(R u57 Z1248 57),(R Z5264 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2187 u122 122),Z6176,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u62 Z3192 62),(R (R Z6983 u24 24) u31 31),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z514,(R Z4695 u117 117),Z514,Z514⟩,⟨(R u1 Z1678 1),(R Z5504 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u126 Z2393 126),Z6468,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3452,Z7153,Z3452,Z3452⟩⟩,⟨⟨Z705,(R Z4847 u76 76),Z705,Z705⟩,⟨Z1831,(R Z5627 u96 96),Z1831,Z1831⟩,⟨Z2632,(R Z6733 u68 68),Z2632,Z2632⟩,⟨Z3708,(R Z7437 u24 24),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3999 u76 76) u96 96),(R (R Z7697 u24 24) u31 31),(R u1 Z41 1)⟩,⟨Z1047,Z5016,Z1047,Z1047⟩,⟨(R u71 Z2012 71),(R Z5833 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2940 57),(R (R Z6880 u68 68) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4443 u96 96),(R Z7817 u52 52),(R u71 Z328 71)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5303 u117 117),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2254,Z6244,Z2254,Z2254⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),(R Z7023 u108 108),(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨Z561,(R Z4749 u76 76),Z561,Z561⟩,⟨Z1726,(R Z5534 u93 93),Z1726,Z1726⟩,⟨Z2461,(R (R Z6525 u24 24) u52 52),Z2461,Z2461⟩,⟨Z3515,(R (R Z7238 u24 24) u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u71 Z751 71),(R Z4878 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1885,Z5658,Z1885,Z1885⟩,⟨Z2660,(R (R Z6760 u68 68) u108 108),Z2660,Z2660⟩,⟨Z3753,(R Z7472 u52 52),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4044 u76 76),(R (R Z7725 u24 24) u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1109,Z5049,Z1109,Z1109⟩,⟨Z2071,(R Z5976 u68 68),Z2071,Z2071⟩,⟨(R (R u121 Z2964 121) u122 122),Z6898,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4500 u117 117),(R (R Z7849 u52 52) u108 108),(R u71 Z368 71)⟩,⟨Z1393,(R (R Z5439 u96 96) u117 117),Z1393,Z1393⟩,⟨(R Z2316 u61 61),(R Z6316 u31 31),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3355,Z7061,Z3355,Z3355⟩⟩,⟨⟨Z632,(R Z4805 u76 76),Z632,Z632⟩,⟨Z1754,(R Z5566 u93 93),Z1754,Z1754⟩,⟨Z2504,(R Z6592 u31 31),Z2504,Z2504⟩,⟨Z3596,Z7302,Z3596,Z3596⟩⟩,⟨⟨(R Z808 u96 96),Z4930,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1926,Z5696,Z1926,Z1926⟩,⟨Z2723,(R (R Z6808 u28 28) u68 68),Z2723,Z2723⟩,⟨Z3789,Z7547,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3860,(R (R Z7595 u28 28) u52 52),(R u1 Z12 1)⟩,⟨Z897,(R (R Z4975 u93 93) u117 117),Z897,Z897⟩,⟨Z1957,Z5741,Z1957,Z1957⟩,⟨(R u126 Z2818 126),(R (R Z6841 u28 28) u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z272,Z4227,(R Z7753 u28 28),Z272⟩,⟨(R u71 Z1169 71),(R Z5241 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2147,Z6076,Z2147,Z2147⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6941,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z462,Z4643,Z462,Z462⟩,⟨(R (R Z1605 u93 93) u127 127),Z5482,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u62 Z2364 62),(R Z6416 u31 31),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3425,(R (R Z7124 u24 24) u108 108),Z3425,Z3425⟩⟩,⟨⟨Z679,(R (R Z4831 u76 76) u96 96),Z679,Z679⟩,⟨(R u107 Z1799 107),(R Z5602 u96 96),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2590,(R Z6712 u52 52),Z2590,Z2590⟩,⟨Z3661,(R (R Z7393 u52 52) u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3882,(R Z7657 u31 31),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),(R Z4998 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1981 7),(R Z5779 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6860 u68 68),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4408 u93 93) u117 117),(R (R (R Z7792 u31 31) u52 52) u108 108),(R u7 Z315 7)⟩,⟨(R u121 Z1276 121),Z5272,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2230 107),(R Z6192 u24 24),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3197 126),(R (R Z6990 u24 24) u52 52),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4716 u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u65 Z1695 65),(R (R Z5513 u93 93) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2404 63),(R Z6488 u52 52),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3458,(R (R Z7168 u52 52) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z716 7),(R Z4853 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1845,(R Z5633 u96 96),Z1845,Z1845⟩,⟨Z2640,(R (R Z6739 u31 31) u68 68),Z2640,Z2640⟩,⟨Z3725,(R (R Z7449 u28 28) u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4012 u76 76),(R (R Z7702 u24 24) u31 31),(R u65 Z66 65)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5030,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2019 71),(R Z5843 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2947 57),Z6886,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4451 u96 96),(R Z7825 u52 52),(R u71 Z332 71)⟩,⟨Z1373,(R Z5421 u93 93),Z1373,Z1373⟩,⟨Z2258,(R Z6260 u31 31),Z2258,Z2258⟩,⟨Z3321,Z7038,Z3321,Z3321⟩⟩,⟨⟨Z599,(R Z4772 u76 76),Z599,Z599⟩,⟨Z1735,(R Z5540 u93 93),Z1735,Z1735⟩,⟨(R Z2475 u64 64),(R (R Z6536 u28 28) u31 31),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3524,(R (R Z7248 u28 28) u31 31),Z3524,Z3524⟩⟩,⟨⟨Z770,(R (R Z4885 u76 76) u117 117),Z770,Z770⟩,⟨Z1897,Z5665,Z1897,Z1897⟩,⟨Z2664,(R (R Z6768 u24 24) u68 68),Z2664,Z2664⟩,⟨Z3759,(R Z7488 u52 52),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4071 u96 96),(R (R Z7733 u28 28) u31 31),(R u20 Z161 20)⟩,⟨Z1118,Z5214,Z1118,Z1118⟩,⟨(R Z2080 u120 120),(R Z6000 u68 68),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6909,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u1 Z389 1),Z4524,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1464,Z5446,Z1464,Z1464⟩,⟨Z2323,Z6332,Z2323,Z2323⟩,⟨Z3375,(R Z7072 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4809 u76 76) u117 117),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1758,(R (R Z5573 u93 93) u117 117),Z1758,Z1758⟩,⟨(R u57 Z2509 57),Z6604,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3616,(R Z7333 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u1 Z817 1),Z4954,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1930,Z5710,Z1930,Z1930⟩,⟨(R Z2743 u61 61),(R Z6813 u68 68),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3806,(R Z7563 u108 108),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3864,Z7613,(R u1 Z16 1)⟩,⟨Z909,(R Z4981 u96 96),Z909,Z909⟩,⟨Z1963,Z5761,Z1963,Z1963⟩,⟨(R u63 (R u56 Z2827 56) 63),(R (R Z6848 u31 31) u68 68),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨Z292,Z4248,(R (R Z7761 u28 28) u52 52),Z292⟩,⟨(R u71 Z1175 71),Z5248,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2160,Z6104,Z2160,Z2160⟩,⟨Z3115,Z6965,Z3115,Z3115⟩⟩,⟨⟨Z473,(R Z4660 u117 117),Z473,Z473⟩,⟨(R (R (R (R Z1631 u24 24) u28 28) u31 31) u64 64),Z5488,(R (R (R (R Z1631 u24 24) u28 28) u31 31) u64 64),(R (R (R (R Z1631 u24 24) u28 28) u31 31) u64 64)⟩,⟨(R u126 Z2377 126),Z6432,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3434,(R Z7137 u31 31),Z3434,Z3434⟩⟩,⟨⟨Z691,(R (R Z4836 u76 76) u96 96),Z691,Z691⟩,⟨Z1818,(R Z5609 u96 96),Z1818,Z1818⟩,⟨Z2602,(R Z6719 u68 68),Z2602,Z2602⟩,⟨Z3671,(R Z7409 u52 52),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3886,(R (R (R Z7688 u24 24) u28 28) u31 31),(R u65 Z33 65)⟩,⟨(R u20 Z973 20),Z5005,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1990 7),Z5818,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u56 (R Z2902 u24 24) 56) u64 64),(R (R Z6865 u68 68) u108 108),(R (R u56 (R Z2902 u24 24) 56) u64 64),(R (R u56 (R Z2902 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4423 u96 96),Z7798,(R u71 Z319 71)⟩,⟨(R u90 Z1322 90),Z5286,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u107 Z2235 107),Z6208,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 Z3207 126),(R Z7003 u31 31),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z547,(R (R Z4738 u76 76) u96 96),Z547,Z547⟩,⟨(R u65 Z1703 65),(R (R (R Z5517 u93 93) u96 96) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u107 Z2432 107),(R (R Z6497 u24 24) u31 31),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3472,(R Z7193 u31 31),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z736 71),(R Z4860 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R Z5639 u96 96) u117 117),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2646,(R (R Z6746 u52 52) u68 68),Z2646,Z2646⟩,⟨Z3732,(R Z7454 u31 31),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4024 u76 76),(R Z7707 u24 24),(R u65 Z70 65)⟩,⟨Z1082,Z5036,Z1082,Z1082⟩,⟨Z2024,(R Z5864 u117 117),Z2024,Z2024⟩,⟨(R u121 Z2956 121),(R Z6890 u24 24),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4463 u96 96),(R Z7832 u52 52),(R u7 Z336 7)⟩,⟨Z1377,(R Z5429 u93 93),Z1377,Z1377⟩,⟨Z2262,Z6276,Z2262,Z2262⟩,⟨Z3333,(R Z7043 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z606,(R Z4779 u76 76),Z606,Z606⟩,⟨Z1741,(R Z5546 u93 93),Z1741,Z1741⟩,⟨Z2488,(R Z6560 u28 28),Z2488,Z2488⟩,⟨Z3533,(R (R Z7261 u31 31) u108 108),Z3533,Z3533⟩⟩,⟨⟨Z777,(R Z4892 u76 76),Z777,Z777⟩,⟨(R Z1918 u117 117),Z5670,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z2700,(R (R Z6782 u24 24) u68 68),Z2700,Z2700⟩,⟨Z3775,(R Z7515 u24 24),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4095,(R (R (R Z7737 u28 28) u31 31) u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1126 u94 94),(R Z5223 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2089 57),(R (R Z6024 u52 52) u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6921 u24 24),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z418 65),Z4547,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1472 u61 61),(R Z5450 u117 117),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2339,Z6352,Z2339,Z2339⟩,⟨Z3382,Z7077,Z3382,Z3382⟩⟩,⟨⟨Z654,(R (R Z4815 u76 76) u93 93),Z654,Z654⟩,⟨Z1762,(R (R Z5582 u93 93) u117 117),Z1762,Z1762⟩,⟨(R u121 Z2535 121),Z6636,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3620,(R Z7339 u108 108),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z845 65),Z4959,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1937,Z5715,Z1937,Z1937⟩,⟨(R u62 (R u56 Z2774 56) 62),(R (R Z6825 u68 68) u108 108),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3826,(R (R Z7579 u24 24) u31 31),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R Z7625 u52 52),(R u65 Z20 65)⟩,⟨(R u20 Z919 20),(R Z4986 u96 96),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1969,Z5766,Z1969,Z1969⟩,⟨(R u63 (R u56 Z2834 56) 63),(R (R (R Z6852 u31 31) u68 68) u108 108),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨Z296,(R (R Z4371 u93 93) u96 96),(R Z7769 u31 31),Z296⟩,⟨(R (R Z1231 u84 84) u120 120),Z5260,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2180,(R Z6136 u31 31),Z2180,Z2180⟩,⟨(R (R Z3121 u108 108) u122 122),Z6974,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4679 u117 117),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u1 Z1666 1),Z5494,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2386 126),(R Z6452 u24 24),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3443,Z7145,Z3443,Z3443⟩⟩,⟨⟨(R Z701 u94 94),(R Z4842 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1823,(R (R Z5613 u96 96) u117 117),Z1823,Z1823⟩,⟨(R Z2610 u122 122),(R Z6725 u68 68),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3689,Z7416,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3983 u76 76),(R (R Z7692 u24 24) u28 28),(R u1 Z37 1)⟩,⟨Z1023,Z5010,Z1023,Z1023⟩,⟨(R u7 Z1996 7),(R Z5824 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2935 57),(R (R Z6874 u68 68) u108 108),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4431 u96 96),(R Z7808 u108 108),(R u71 Z324 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5294 u117 117),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R (R u107 Z2239 107) u108 108),Z6224,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z7009,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z553,(R Z4744 u76 76),Z553,Z553⟩,⟨Z1715,(R Z5527 u93 93),Z1715,Z1715⟩,⟨Z2454,(R Z6512 u24 24),Z2454,Z2454⟩,⟨Z3503,(R Z7204 u24 24),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4864 u76 76) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1871,(R (R Z5648 u96 96) u117 117),Z1871,Z1871⟩,⟨Z2655,(R (R Z6754 u28 28) u68 68),Z2655,Z2655⟩,⟨Z3738,Z7461,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4034 u76 76) u117 117),(R Z7715 u24 24),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,Z5042,Z1103,Z1103⟩,⟨(R u56 Z2047 56),(R Z5960 u68 68),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2960 121),Z6894,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4476,(R Z7843 u108 108),(R u7 Z343 7)⟩,⟨Z1386,(R Z5435 u96 96),Z1386,Z1386⟩,⟨Z2268,(R Z6305 u24 24),Z2268,Z2268⟩,⟨Z3341,(R Z7051 u52 52),Z3341,Z3341⟩⟩,⟨⟨Z620,(R (R Z4800 u76 76) u96 96),Z620,Z620⟩,⟨Z1749,(R Z5560 u93 93),Z1749,Z1749⟩,⟨Z2500,(R Z6580 u31 31),Z2500,Z2500⟩,⟨Z3579,(R (R Z7288 u52 52) u108 108),Z3579,Z3579⟩⟩,⟨⟨Z799,(R Z4924 u96 96),Z799,Z799⟩,⟨(R Z1922 u117 117),Z5688,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z6789 u68 68) u108 108),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3782,(R (R Z7522 u28 28) u31 31),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4116,(R Z7741 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5230 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),Z6044,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3048 121),Z6925,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4575 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u62 Z1515 62),Z5458,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2346,Z6376,Z2346,Z2346⟩,⟨Z3390,Z7090,Z3390,Z3390⟩⟩,⟨⟨Z667,(R (R Z4820 u76 76) u93 93),Z667,Z667⟩,⟨Z1771,(R Z5591 u96 96),Z1771,Z1771⟩,⟨(R u121 Z2548 121),Z6656,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3641,(R Z7356 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4966 u93 93) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1949,(R Z5728 u117 117),Z1949,Z1949⟩,⟨(R u62 (R u56 Z2783 56) 62),(R (R Z6832 u24 24) u68 68),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3830,(R Z7587 u24 24),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R Z7592 u28 28),(R u1 Z6 1)⟩,⟨(R u20 Z877 20),(R Z4972 u93 93),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1954,Z5736,Z1954,Z1954⟩,⟨(R u62 Z2792 62),(R (R Z6838 u24 24) u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z268,Z4208,(R Z7749 u28 28),Z268⟩,⟨(R u71 Z1163 71),(R Z5237 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),(R Z6060 u24 24),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6938,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z440,(R Z4635 u117 117),Z440,Z440⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),Z5468,(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨(R u62 Z2358 62),(R Z6408 u24 24),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3420,Z7104,Z3420,Z3420⟩⟩,⟨⟨Z676,(R (R Z4827 u76 76) u96 96),Z676,Z676⟩,⟨(R Z1791 u43 43),(R Z5598 u96 96),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2585,Z6688,Z2585,Z2585⟩,⟨Z3649,Z7371,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3879,(R (R Z7641 u24 24) u52 52),(R u65 Z26 65)⟩,⟨Z958,Z4994,Z958,Z958⟩,⟨Z1975,Z5774,Z1975,Z1975⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6857 u68 68),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4396 u93 93),(R (R Z7783 u31 31) u108 108),(R u7 Z306 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5266,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R (R Z2188 u108 108) u122 122),Z6180,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u62 Z3193 62),(R Z6984 u24 24),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z515 u43 43),Z4702,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u65 Z1689 65),(R (R Z5509 u93 93) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2394 126),Z6472,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3454,(R Z7154 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z707 7),(R Z4849 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1833,(R (R Z5628 u96 96) u117 117),Z1833,Z1833⟩,⟨Z2633,(R Z6735 u68 68),Z2633,Z2633⟩,⟨Z3710,(R (R Z7440 u24 24) u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4002 u76 76),(R (R Z7699 u24 24) u31 31),(R u1 Z42 1)⟩,⟨Z1049,(R Z5017 u117 117),Z1049,Z1049⟩,⟨(R u71 Z2013 71),Z5838,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2941 57),(R (R Z6883 u52 52) u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4446 u96 96),(R Z7821 u52 52),(R u71 Z329 71)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5305,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2255,Z6248,Z2255,Z2255⟩,⟨Z3318,Z7026,Z3318,Z3318⟩⟩,⟨⟨Z564,(R Z4769 u76 76),Z564,Z564⟩,⟨Z1729,(R Z5535 u93 93),Z1729,Z1729⟩,⟨Z2463,(R (R Z6528 u24 24) u52 52),Z2463,Z2463⟩,⟨Z3517,(R Z7241 u24 24),Z3517,Z3517⟩⟩,⟨⟨Z754,(R (R Z4879 u76 76) u117 117),Z754,Z754⟩,⟨Z1893,(R Z5659 u117 117),Z1893,Z1893⟩,⟨Z2661,(R (R Z6762 u52 52) u68 68),Z2661,Z2661⟩,⟨Z3754,(R Z7481 u52 52),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4055,(R (R Z7727 u24 24) u108 108),(R u20 Z157 20)⟩,⟨Z1112,(R Z5052 u117 117),Z1112,Z1112⟩,⟨(R Z2077 u120 120),(R (R Z5988 u24 24) u68 68),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6899 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z369 71),Z4506,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u90 Z1424 90),(R Z5441 u96 96),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2318 u61 61),Z6320,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3359,Z7062,Z3359,Z3359⟩⟩,⟨⟨(R Z646 u93 93),(R Z4806 u76 76),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1755,(R Z5567 u93 93),Z1755,Z1755⟩,⟨(R Z2505 u108 108),(R (R Z6593 u31 31) u52 52),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3613,(R Z7303 u108 108),Z3613,Z3613⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z4932,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1927,(R Z5698 u117 117),Z1927,Z1927⟩,⟨Z2735,(R (R Z6809 u31 31) u68 68),Z2735,Z2735⟩,⟨Z3801,(R Z7548 u108 108),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3861,(R Z7596 u28 28),(R u1 Z13 1)⟩,⟨(R u90 Z899 90),(R Z4977 u93 93),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1960,(R Z5743 u117 117),Z1960,Z1960⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z6843 u28 28) u68 68),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z287,(R Z4239 u117 117),(R Z7754 u28 28),Z287⟩,⟨(R u71 Z1171 71),(R Z5242 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2151,Z6080,Z2151,Z2151⟩,⟨Z3102,(R Z6942 u108 108),Z3102,Z3102⟩⟩,⟨⟨(R Z464 u26 26),Z4644,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u31 31) u64 64),Z5483,(R (R (R (R Z1628 u24 24) u28 28) u31 31) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u31 31) u64 64)⟩,⟨(R u62 Z2365 62),Z6420,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3427,(R (R Z7126 u24 24) u52 52),Z3427,Z3427⟩⟩,⟨⟨Z680,(R (R Z4832 u76 76) u96 96),Z680,Z680⟩,⟨(R u107 Z1805 107),(R Z5603 u96 96),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2596,(R Z6713 u68 68),Z2596,Z2596⟩,⟨Z3663,(R Z7400 u24 24),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3883,(R (R Z7658 u31 31) u52 52),(R u65 Z30 65)⟩,⟨(R Z967 u84 84),Z5000,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1984 7),Z5781,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z6861 u52 52) u68 68),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4415 u93 93),(R (R Z7793 u31 31) u108 108),(R u7 Z316 7)⟩,⟨(R u121 Z1277 121),(R Z5273 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2232 107),(R Z6196 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3198 126),(R Z6993 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4734 u76 76),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u65 Z1698 65),(R (R Z5514 u93 93) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 Z2411 63),Z6492,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3469,(R Z7178 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z720 7),(R Z4854 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1847,(R (R Z5634 u96 96) u117 117),Z1847,Z1847⟩,⟨Z2642,(R Z6741 u68 68),Z2642,Z2642⟩,⟨Z3726,(R (R Z7451 u28 28) u52 52),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4020 u76 76),(R (R (R Z7703 u24 24) u31 31) u52 52),(R u65 Z67 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5031,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2021 71),(R Z5848 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6887,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4455 u96 96) u117 117),(R Z7827 u108 108),(R u71 Z333 71)⟩,⟨Z1374,(R Z5423 u93 93),Z1374,Z1374⟩,⟨Z2259,Z6264,Z2259,Z2259⟩,⟨Z3322,Z7039,Z3322,Z3322⟩⟩,⟨⟨Z602,(R Z4774 u76 76),Z602,Z602⟩,⟨Z1736,(R Z5543 u93 93),Z1736,Z1736⟩,⟨(R Z2477 u64 64),(R Z6544 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3527,(R (R Z7253 u28 28) u108 108),Z3527,Z3527⟩⟩,⟨⟨Z771,(R Z4887 u76 76),Z771,Z771⟩,⟨Z1898,Z5666,Z1898,Z1898⟩,⟨Z2665,(R (R Z6770 u31 31) u68 68),Z2665,Z2665⟩,⟨Z3762,(R Z7491 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z163,Z4083,(R (R Z7734 u28 28) u31 31),Z163⟩,⟨Z1121,Z5215,Z1121,Z1121⟩,⟨(R Z2081 u120 120),(R Z6004 u68 68),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3020 57),Z6911,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4528,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1469 u31 31) u61 61),Z5447,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2332,(R Z6336 u108 108),Z2332,Z2332⟩,⟨Z3376,(R Z7073 u31 31),Z3376,Z3376⟩⟩,⟨⟨(R Z651 u93 93),(R Z4811 u76 76),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1759,(R Z5575 u93 93),Z1759,Z1759⟩,⟨(R u57 Z2512 57),Z6612,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3617,(R Z7334 u31 31),Z3617,Z3617⟩⟩,⟨⟨(R u1 Z823 1),Z4955,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1931,Z5711,Z1931,Z1931⟩,⟨(R Z2744 u61 61),(R (R Z6814 u68 68) u108 108),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3808,(R Z7566 u52 52),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3866,(R Z7614 u108 108),(R u1 Z17 1)⟩,⟨(R u90 Z910 90),(R Z4983 u96 96),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1965,Z5762,Z1965,Z1965⟩,⟨(R u63 (R u56 Z2830 56) 63),(R (R Z6849 u31 31) u68 68),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨Z293,(R Z4315 u93 93),(R (R (R Z7764 u28 28) u52 52) u108 108),Z293⟩,⟨Z1177,Z5251,Z1177,Z1177⟩,⟨Z2161,Z6108,Z2161,Z2161⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z6967 u108 108),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u90 Z476 90),Z4666,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R (R Z1632 u24 24) u28 28) u64 64),Z5489,(R (R (R Z1632 u24 24) u28 28) u64 64),(R (R (R Z1632 u24 24) u28 28) u64 64)⟩,⟨(R u126 Z2380 126),(R Z6436 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3437,(R Z7140 u31 31),Z3437,Z3437⟩⟩,⟨⟨Z693,(R Z4838 u76 76),Z693,Z693⟩,⟨Z1819,(R Z5610 u96 96),Z1819,Z1819⟩,⟨Z2605,(R (R Z6720 u24 24) u68 68),Z2605,Z2605⟩,⟨Z3672,(R Z7412 u24 24),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3974 u76 76),(R (R Z7689 u24 24) u28 28),(R u65 Z34 65)⟩,⟨(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),Z5006,(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52)⟩,⟨(R u7 Z1992 7),(R Z5819 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64),(R (R Z6867 u52 52) u68 68),(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4424 u96 96),(R Z7799 u108 108),(R u71 Z320 71)⟩,⟨(R u90 Z1328 90),Z5287,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6212,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7004 u31 31),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z548,(R Z4739 u76 76),Z548,Z548⟩,⟨(R u65 Z1704 65),(R (R Z5519 u93 93) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u107 Z2434 107),(R (R Z6500 u24 24) u31 31),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3475,Z7195,Z3475,Z3475⟩⟩,⟨⟨(R u71 Z739 71),(R Z4861 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z5641 u96 96),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2647,(R Z6749 u68 68),Z2647,Z2647⟩,⟨Z3733,(R Z7456 u31 31),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4026 u76 76),(R (R Z7708 u24 24) u108 108),(R u65 Z71 65)⟩,⟨(R Z1098 u24 24),Z5037,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2030,Z5886,Z2030,Z2030⟩,⟨(R u121 Z2957 121),(R Z6891 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4464 u96 96),(R (R Z7838 u52 52) u108 108),(R u7 Z338 7)⟩,⟨Z1378,(R Z5431 u96 96),Z1378,Z1378⟩,⟨(R Z2264 u43 43),Z6292,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3335,(R Z7044 u31 31),Z3335,Z3335⟩⟩,⟨⟨Z609,(R (R Z4780 u76 76) u117 117),Z609,Z609⟩,⟨Z1743,(R (R Z5547 u93 93) u117 117),Z1743,Z1743⟩,⟨Z2489,(R Z6568 u28 28),Z2489,Z2489⟩,⟨Z3534,(R (R Z7263 u31 31) u52 52),Z3534,Z3534⟩⟩,⟨⟨Z780,(R (R Z4894 u76 76) u117 117),Z780,Z780⟩,⟨Z1919,Z5682,Z1919,Z1919⟩,⟨Z2706,(R (R Z6783 u28 28) u68 68),Z2706,Z2706⟩,⟨Z3776,(R Z7516 u24 24),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4099,(R (R Z7738 u28 28) u31 31),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1127 u94 94),(R Z5224 u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2093 57),(R Z6028 u68 68),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3033 57),(R Z6922 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4548,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u62 Z1504 62),Z5454,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2342,(R Z6360 u24 24),Z2342,Z2342⟩,⟨Z3384,(R Z7078 u108 108),Z3384,Z3384⟩⟩,⟨⟨Z656,(R (R Z4816 u76 76) u93 93),Z656,Z656⟩,⟨Z1763,(R Z5587 u96 96),Z1763,Z1763⟩,⟨(R u121 Z2541 121),Z6644,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3632,(R (R Z7344 u24 24) u31 31),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z847 65),Z4960,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1939,Z5725,Z1939,Z1939⟩,⟨(R u62 Z2777 62),(R (R (R Z6829 u24 24) u28 28) u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3827,(R Z7581 u24 24),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R (R Z7628 u52 52) u108 108),(R u65 Z21 65)⟩,⟨(R u20 Z922 20),(R (R Z4987 u96 96) u117 117),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1971,Z5768,Z1971,Z1971⟩,⟨(R u63 Z2836 63),(R (R Z6853 u31 31) u68 68),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z297,(R Z4376 u93 93),(R Z7771 u31 31),Z297⟩,⟨(R (R Z1232 u96 96) u120 120),Z5261,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R (R Z2183 u108 108) u122 122),Z6148,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R (R Z3123 u108 108) u122 122),Z6976,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u90 Z486 90),Z4686,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u1 Z1672 1),(R Z5495 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2388 126),(R Z6456 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3445,Z7147,Z3445,Z3445⟩⟩,⟨⟨(R Z702 u94 94),(R Z4843 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1825,(R Z5615 u96 96),Z1825,Z1825⟩,⟨(R Z2611 u122 122),(R (R Z6729 u52 52) u68 68),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3690,(R Z7421 u52 52),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3984 u76 76),(R (R (R Z7693 u24 24) u28 28) u108 108),(R u1 Z38 1)⟩,⟨Z1032,Z5013,Z1032,Z1032⟩,⟨(R u7 Z1997 7),Z5826,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2936 57),(R (R Z6876 u52 52) u68 68),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4437 u96 96),(R Z7810 u52 52),(R u71 Z325 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5296,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R (R u107 Z2240 107) u108 108),Z6232,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z7010,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z555,(R Z4745 u76 76),Z555,Z555⟩,⟨Z1720,(R (R Z5528 u93 93) u117 117),Z1720,Z1720⟩,⟨Z2455,(R Z6513 u24 24),Z2455,Z2455⟩,⟨Z3505,(R Z7213 u52 52),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z746 71),(R Z4866 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1873,Z5653,Z1873,Z1873⟩,⟨Z2656,(R (R Z6755 u31 31) u68 68),Z2656,Z2656⟩,⟨Z3739,(R Z7464 u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4036 u76 76) u117 117),(R (R Z7716 u24 24) u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,(R Z5043 u117 117),Z1105,Z1105⟩,⟨Z2052,(R Z5964 u68 68),Z2052,Z2052⟩,⟨(R u121 Z2961 121),Z6895,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4488,(R (R Z7844 u52 52) u108 108),(R u71 Z362 71)⟩,⟨Z1389,(R Z5436 u96 96),Z1389,Z1389⟩,⟨Z2295,(R Z6308 u24 24),Z2295,Z2295⟩,⟨Z3351,Z7056,Z3351,Z3351⟩⟩,⟨⟨Z621,(R Z4801 u76 76),Z621,Z621⟩,⟨Z1750,(R Z5561 u93 93),Z1750,Z1750⟩,⟨(R Z2501 u108 108),(R Z6581 u31 31),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3589,(R Z7298 u31 31),Z3589,Z3589⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z4926,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R Z1923 u117 117),(R Z5689 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z2716 u84 84),(R (R Z6791 u52 52) u68 68),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3783,(R (R Z7529 u28 28) u52 52),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4195,(R Z7742 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5231 u93 93) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),Z6048,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6926,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4582,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 Z1516 62),(R Z5460 u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2348,Z6380,Z2348,Z2348⟩,⟨Z3412,Z7092,Z3412,Z3412⟩⟩,⟨⟨Z669,(R (R Z4821 u76 76) u93 93),Z669,Z669⟩,⟨(R Z1787 u43 43),(R Z5592 u96 96),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2556 u117 117),(R Z6660 u108 108),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3642,(R Z7359 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z854 65),(R Z4967 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1950,Z5730,Z1950,Z1950⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R Z6833 u24 24) u68 68),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3832,(R (R Z7588 u28 28) u31 31),Z3832,Z3832⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35515 ok35515)
