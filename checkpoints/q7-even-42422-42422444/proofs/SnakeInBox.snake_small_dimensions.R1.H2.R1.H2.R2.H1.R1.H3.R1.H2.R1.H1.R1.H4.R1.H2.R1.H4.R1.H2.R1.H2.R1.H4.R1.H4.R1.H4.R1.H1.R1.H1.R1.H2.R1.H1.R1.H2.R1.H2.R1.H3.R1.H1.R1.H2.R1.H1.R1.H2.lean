import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s26037 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008918473160097816) (lf 90117) (lf 90117)) (node (lf 95668988559498) (lf 8412724216084984234060) (lf 95668988559498) (lf 95668988559498)) (node (lf 123709085573321) (lf 6493947545257412608012) (lf 123709085573321) (lf 123709085573321)) (lf 3424537)) (node (node (lf 112711552835717) (lf 900805694495195164) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388627) (lf 138004682096648) (lf 12282388627) (lf 12282388627)) (node (lf 15101305037) (lf 1044942875622146068) (lf 15101305037) (lf 15101305037)) (lf 3490139)) (node (node (lf 84022336846697872777953286) (lf 1008900881645305900) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1597507) (lf 1130514568150859812) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 101165807943712) (lf 16040911015) (lf 16040911015)) (lf 85771235573788)) (node (node (lf 87046201075363972919820304) (lf 1026943867054456890) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 58829979623499) (lf 114354578178056) (lf 58829979623499) (lf 58829979623499)) (node (lf 206716307161204) (lf 1071957878195994672) (lf 206716307161204) (lf 206716307161204)) (lf 981901276328181844))) (node (node (node (lf 1335443) (lf 125351439925272) (lf 1335443) (lf 1335443)) (node (lf 130304007577765) (lf 123159530176596) (lf 130304007577765) (lf 130304007577765)) (node (lf 12544308438262509879364) (lf 828755799320117260) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3260711)) (node (node (lf 1695889) (lf 8265123215508996046876) (lf 1695889) (lf 1695889)) (node (lf 104465954169010) (lf 1130494775867523092) (lf 104465954169010) (lf 104465954169010)) (node (lf 1585320401457348640) (lf 101166210138134) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3539301)) (node (node (lf 8043492070650799079562) (lf 109963377180726) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55531042054213) (lf 138004279935018) (lf 55531042054213) (lf 55531042054213)) (node (lf 13355938164705535475754) (lf 855777398694952996) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 981879286095626284)) (node (node (lf 3422855203) (lf 8412670166292385923136) (lf 3422855203) (lf 3422855203)) (node (lf 51132458688581) (lf 104464610787336) (lf 51132458688581) (lf 51132458688581)) (node (lf 2105565) (lf 127557308973136) (lf 2105565) (lf 2105565)) (lf 15301959780))) (node (node (node (lf 13221601413) (lf 94568469331996) (lf 13221601413) (lf 13221601413)) (node (lf 11879702695) (lf 14630600794) (lf 11879702695) (lf 11879702695)) (node (lf 16711950549) (lf 1044949472155140108) (lf 16711950549) (lf 16711950549)) (lf 3506491)) (node (node (lf 3288604689) (lf 819749694074175532) (lf 3288604689) (lf 3288604689)) (node (lf 4362575931) (lf 138002265882646) (lf 4362575931) (lf 4362575931)) (node (lf 15369789603) (lf 6272613645666841002010) (lf 15369789603) (lf 15369789603)) (lf 3424633)) (node (node (lf 88521223397525) (lf 123157516910646) (lf 88521223397525) (lf 88521223397525)) (node (lf 117111478853765) (lf 16846225592) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449960527) (lf 1044931881713664038) (lf 7449960527) (lf 7449960527)) (lf 1008906381418037302)) (node (node (lf 15369281699) (lf 136352327729216) (lf 15369281699) (lf 15369281699)) (node (lf 130306155323533) (lf 12348801032) (lf 130306155323533) (lf 130306155323533)) (lf 3260675) (lf 85769020735512))) (node (node (node (lf 614411) (lf 1035913683047759900) (lf 614411) (lf 614411)) (node (lf 106114751783085) (lf 16845881461) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510321755) (lf 855771900062990356) (lf 6510321755) (lf 6510321755)) (lf 3195211)) (node (node (lf 12013756563) (lf 105564659515436) (lf 12013756563) (lf 12013756563)) (node (lf 175926223011872) (lf 1130534358689366042) (lf 175926223011872) (lf 175926223011872)) (node (lf 128108474179749) (lf 1044949473094664218) (lf 128108474179749) (lf 128108474179749)) (lf 3441023)) (node (node (lf 2080595991) (lf 13422362682) (lf 2080595991) (lf 2080595991)) (node (lf 1892547) (lf 666609712007053320) (lf 1892547) (lf 1892547)) (node (lf 13651122103079349665842) (lf 909828291207708714) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 1008911876090232843)) (node (node (lf 3288653861) (lf 123158724870216) (lf 3288653861) (lf 3288653861)) (node (lf 14027448523) (lf 6493920523659648335884) (lf 14027448523) (lf 14027448523)) (lf 3260685) (lf 109955995090968)))) (node (node (node (node (lf 155659) (lf 981901273039798296) (lf 155659) (lf 155659)) (node (lf 59926672416811) (lf 125358016593996) (lf 59926672416811) (lf 59926672416811)) (node (lf 123709085524113) (lf 6051252709085342334988) (lf 123709085524113) (lf 123709085524113)) (lf 3277083)) (node (node (lf 7527046280383705464964) (lf 8265060165114212745244) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416491669) (lf 1130494775330652172) (lf 12416491669) (lf 12416491669)) (node (lf 14832738461) (lf 720660604922314774) (lf 14832738461) (lf 14832738461)) (lf 3277151)) (node (node (lf 18143619768341) (lf 126455380754476) (lf 18143619768341) (lf 18143619768341)) (node (lf 6644392003) (lf 1130500274633703462) (lf 6644392003) (lf 6644392003)) (node (lf 136904835915977) (lf 909831589071503392) (lf 136904835915977) (lf 136904835915977)) (lf 85771235967004)) (node (node (lf 123708011454623) (lf 15301640250) (lf 123708011454623) (lf 123708011454623)) (node (lf 99740291233317385788735498) (lf 765696601867108360) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712016057) (lf 1044949474571059248) (lf 16712016057) (lf 16712016057)) (lf 14228217940))) (node (node (node (lf 1089541) (lf 136347495776280) (lf 1089541) (lf 1089541)) (node (lf 1062946280693907620) (lf 1035944469642133588) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14832804037) (lf 1044928581433901068) (lf 14832804037) (lf 14832804037)) (lf 3244331)) (node (node (lf 1433759) (lf 9150566931048665137180) (lf 1433759) (lf 1433759)) (node (lf 12953526455) (lf 138001461182484) (lf 12953526455) (lf 12953526455)) (node (lf 123709890896033) (lf 107764488110102) (lf 123709890896033) (lf 123709890896033)) (lf 3359083)) (node (node (lf 1286173) (lf 8486421108292781178934) (lf 1286173) (lf 1286173)) (node (lf 97926090784102505085681668) (lf 138001461411888) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315742821) (lf 1044931881579446308) (lf 7315742821) (lf 7315742821)) (lf 11543085063)) (node (node (lf 12013838499) (lf 8412697187890150195264) (lf 12013838499) (lf 12013838499)) (node (lf 114912724082885) (lf 127554489204744) (lf 114912724082885) (lf 114912724082885)) (node (lf 210014640652382) (lf 127557309022288) (lf 210014640652382) (lf 210014640652382)) (lf 1138794))) (node (node (node (lf 882795696851353733) (lf 7527091322972686172188) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 12819226795) (lf 9150612004428334268512) (lf 12819226795) (lf 12819226795)) (node (lf 51133398278171) (lf 127553281114132) (lf 51133398278171) (lf 51133398278171)) (lf 3408193)) (node (node (lf 11879456909) (lf 918828887084318764) (lf 11879456909) (lf 11879456909)) (node (lf 4362575901) (lf 1130491477735243802) (lf 4362575901) (lf 4362575901)) (node (lf 1876069) (lf 6272631660065350516762) (lf 1876069) (lf 1876069)) (lf 3539321)) (node (node (lf 88521223348365) (lf 1116992771199942710) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907840311429) (lf 138002266832970) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040902830) (lf 909828290939273254) (lf 16040902830) (lf 16040902830)) (lf 12214951990)) (node (node (lf 15369281669) (lf 8486421118188385828936) (lf 15369281669) (lf 15369281669)) (node (lf 8117504253868195217548) (lf 15570812936) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3449251) (lf 864785690750451736))) (node (node (node (lf 1663115) (lf 7527136358968959959068) (lf 1663115) (lf 1663115)) (node (lf 97318457409680) (lf 137999044263944) (lf 97318457409680) (lf 97318457409680)) (node (lf 6510321749) (lf 1044926382947483668) (lf 6510321749) (lf 6510321749)) (lf 3490125)) (node (node (lf 10182728842672787832836) (lf 109962706092076) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 141300197744825) (lf 1130500274231050272) (lf 141300197744825) (lf 141300197744825)) (node (lf 1044961022799544484) (lf 1044925284241145888) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 85771235328024)) (node (node (lf 12819112095) (lf 13690830906) (lf 12819112095) (lf 12819112095)) (node (lf 44535120437257) (lf 765688905285599240) (lf 44535120437257) (lf 44535120437257)) (node (lf 16779067570) (lf 909831589742592042) (lf 16779067570) (lf 16779067570)) (lf 918844284475113544)) (node (node (lf 162730942447652) (lf 13422641224) (lf 162730942447652) (lf 162730942447652)) (node (lf 16040714443) (lf 7453151215494289850380) (lf 16040714443) (lf 16040714443)) (lf 3244303) (lf 475160)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008926169741606936) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238059478307651620) (lf 1117004865827848268) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1008921229322158224) (lf 855771899526119436) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3440925)) (node (node (lf 253969) (lf 112160655638556) (lf 253969) (lf 253969)) (node (lf 12349374612) (lf 138001461116940) (lf 12349374612) (lf 12349374612)) (node (lf 6510338127) (lf 747685501624123414) (lf 6510338127) (lf 6510338127)) (lf 3440993)) (node (node (lf 1261025489527668744) (lf 900819985864540214) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1663171) (lf 137999850127398) (lf 1663171) (lf 1663171)) (node (lf 1117020816129425608) (lf 1044949473497317408) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 819749693805658123)) (node (node (lf 123708011454609) (lf 16643981370) (lf 123708011454609) (lf 123708011454609)) (node (lf 927853687049044106) (lf 738678302235164680) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 893021) (lf 12752191582) (lf 893021) (lf 893021)) (lf 14630871130))) (node (node (node (lf 4630585349) (lf 7379472334386467536924) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 136353669906516) (lf 1433647) (lf 1433647)) (node (lf 120960574849172) (lf 882806691430170636) (lf 120960574849172) (lf 120960574849172)) (lf 3522861)) (node (node (lf 1187857) (lf 123155772080156) (lf 1187857) (lf 1187857)) (node (lf 136352328261814) (lf 137999044263958) (lf 136352328261814) (lf 136352328261814)) (node (lf 141302345375905) (lf 12751454230) (lf 141302345375905) (lf 141302345375905)) (lf 3309935)) (node (node (lf 15944730714125) (lf 8412670160794827784246) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907571876035) (lf 138004279984176) (lf 125907571876035) (lf 125907571876035)) (node (lf 7315693613) (lf 127556100849700) (lf 7315693613) (lf 7315693613)) (lf 100064886734902)) (node (node (lf 15235080355) (lf 1008911876761583680) (lf 15235080355) (lf 15235080355)) (node (lf 121509793849541) (lf 104465013489672) (lf 121509793849541) (lf 121509793849541)) (node (lf 17249018049) (lf 1071984267817238596) (lf 17249018049) (lf 17249018049)) (lf 774704900767711256))) (node (node (node (lf 40133852274697) (lf 100066027552796) (lf 40133852274697) (lf 40133852274697)) (node (lf 16040583343) (lf 126459138850916) (lf 16040583343) (lf 16040583343)) (node (lf 12765570287955625000986) (lf 6272586620770541846548) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3522881)) (node (node (lf 14027202705) (lf 1035922479140782124) (lf 14027202705) (lf 14027202705)) (node (lf 864796144030826654) (lf 1130496975293464602) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 107598678076771388835266596) (lf 6494019610548032061466) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391869)) (node (node (lf 990879889489084564) (lf 954868679756480570) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8412634141899923931268) (lf 138004682752110) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407076245678) (lf 1071957877524906022) (lf 131407076245678) (lf 131407076245678)) (lf 116557561364538)) (node (node (lf 3691372583) (lf 8043735289215570313288) (lf 3691372583) (lf 3691372583)) (node (lf 8707854109071898083468) (lf 15570026504) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3178761) (lf 1026915279751708696))) (node (node (node (lf 81000833945388945089052676) (lf 8412580074508629049372) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 138000118136840) (lf 1466419) (lf 1466419)) (node (lf 6241820701) (lf 104465953882132) (lf 6241820701) (lf 6241820701)) (lf 3342673)) (node (node (lf 14295408787) (lf 918828889097732140) (lf 14295408787) (lf 14295408787)) (node (lf 141300197695665) (lf 1130517866417356832) (lf 141300197695665) (lf 141300197695665)) (node (lf 13208400242012121219110) (lf 1044926383752790048) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 9328607256)) (node (node (lf 35736342732825) (lf 1035944469373550650) (lf 35736342732825) (lf 35736342732825)) (node (lf 1646789) (lf 693635708220506120) (lf 1646789) (lf 1646789)) (node (lf 991351) (lf 1044949474168406058) (lf 991351) (lf 991351)) (lf 981896878281670732)) (node (node (lf 58827831894059) (lf 8412670172889455689804) (lf 58827831894059) (lf 58827831894059)) (node (lf 53331750395977) (lf 8781316788803793485836) (lf 53331750395977) (lf 53331750395977)) (lf 3178773) (lf 105560230330392)))) (node (node (node (node (lf 1597573) (lf 1026943867054456856) (lf 1597573) (lf 1597573)) (node (lf 97318390292645) (lf 119860995244116) (lf 97318390292645) (lf 97318390292645)) (node (lf 12470404363979179180050) (lf 6272640659568023879692) (lf 12470404363979179180050) (lf 12470404363979179180050)) (lf 3244321)) (node (node (lf 81605370723245044590002182) (lf 8486457122796149047324) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11437512780695877238806) (lf 1130534357749841932) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1843297) (lf 765702099425329174) (lf 1843297) (lf 1843297)) (lf 3391845)) (node (node (lf 85232590957989897410068490) (lf 105565330604086) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 46734412128323) (lf 138001461362730) (lf 46734412128323) (lf 46734412128323)) (node (lf 59930565173323) (lf 855775199671664676) (lf 59930565173323) (lf 59930565173323)) (lf 918828891312324652)) (node (node (lf 1008911880453079184) (lf 8412634137495366893632) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 44535388921925) (lf 127554086502408) (lf 44535388921925) (lf 44535388921925)) (node (lf 2105595) (lf 127556503666756) (lf 2105595) (lf 2105595)) (lf 15033171979))) (node (node (node (lf 4630683653) (lf 8264916049926136627228) (lf 4630683653) (lf 4630683653)) (node (lf 3154468903) (lf 9150593986731289870426) (lf 3154468903) (lf 3154468903)) (node (lf 1843401) (lf 1071957875780075532) (lf 1843401) (lf 1843401)) (lf 3359035)) (node (node (lf 5435957261) (lf 126454307012636) (lf 5435957261) (lf 5435957261)) (node (lf 1414163272303001626) (lf 138000118136854) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 7181475939) (lf 127557308121110) (lf 7181475939) (lf 7181475939)) (lf 3391859)) (node (node (lf 51129237020685) (lf 981884781439172662) (lf 51129237020685) (lf 51129237020685)) (node (lf 117111747322053) (lf 138002266783818) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906480301) (lf 6494019617145101828134) (lf 15906480301) (lf 15906480301)) (lf 954863185889493046)) (node (node (lf 6778298403) (lf 125357211287616) (lf 6778298403) (lf 6778298403)) (node (lf 121510062301381) (lf 12752191496) (lf 121510062301381) (lf 121510062301381)) (node (lf 3195139) (lf 127557308235856) (lf 3195139) (lf 3195139)) (lf 954848888546885656))) (node (node (node (lf 1138699) (lf 954848888547131420) (lf 1138699) (lf 1138699)) (node (lf 4362477615) (lf 136354877866086) (lf 4362477615) (lf 4362477615)) (node (lf 137453719216282) (lf 6125039689778361270292) (lf 137453719216282) (lf 137453719216282)) (lf 3408201)) (node (node (lf 1812127763) (lf 8265006130714777223212) (lf 1812127763) (lf 1812127763)) (node (lf 864796144030826654) (lf 1130514567479771162) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 130307497681061) (lf 127555698114586) (lf 130307497681061) (lf 130307497681061)) (lf 3506557)) (node (node (lf 1302559) (lf 105560230330426) (lf 1302559) (lf 1302559)) (node (lf 1646787) (lf 138002668699728) (lf 1646787) (lf 1646787)) (node (lf 974931) (lf 1071984265803972646) (lf 974931) (lf 974931)) (lf 475143)) (node (node (lf 100067236438178) (lf 9150539933640156676168) (lf 100067236438178) (lf 100067236438178)) (node (lf 7449747535) (lf 5903624713299868942348) (lf 7449747535) (lf 7449747535)) (lf 3326217) (lf 1116987273641295896))) (node (node (node (lf 112710479126669) (lf 7527172387765978988572) (lf 112710479126669) (lf 112710479126669)) (node (lf 1499315) (lf 138001863180296) (lf 1499315) (lf 1499315)) (node (lf 14832853205) (lf 909831588266197012) (lf 14832853205) (lf 14832853205)) (lf 3490133)) (node (node (lf 14295408773) (lf 981879283881033772) (lf 14295408773) (lf 14295408773)) (node (lf 1153027620231119024) (lf 1130496975964553252) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 131407277777063) (lf 104465953980448) (lf 131407277777063) (lf 131407277777063)) (lf 196619)) (node (node (lf 53328528744465) (lf 1026940568519524410) (lf 53328528744465) (lf 53328528744465)) (node (lf 1908937) (lf 792714901499052040) (lf 1908937) (lf 1908937)) (node (lf 974903) (lf 909828291610361904) (lf 974903) (lf 974903)) (lf 13690830855)) (node (node (lf 90068884532267570048622602) (lf 8265123241897275113548) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12396644407632502292496) (lf 127552744243212) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3211543) (lf 954873077803057176))))) (node (node (node (node (node (lf 155653) (lf 1026932871938015256) (lf 155653) (lf 155653)) (node (lf 1417261) (lf 1008918473831350348) (lf 1417261) (lf 1417261)) (node (lf 123709085556937) (lf 828747003226963980) (lf 123709085556937) (lf 123709085556937)) (lf 3162395)) (node (node (lf 112711552966797) (lf 109961632350236) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416606373) (lf 1130484879725854732) (lf 12416606373) (lf 12416606373)) (node (lf 15101304989) (lf 7674755343157132083220) (lf 15101304989) (lf 15101304989)) (lf 3178845)) (node (node (lf 10256524826167014998022) (lf 123156845821996) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 5033730115) (lf 137999715909668) (lf 5033730115) (lf 5033730115)) (node (lf 1071984270166999206) (lf 127555698163744) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 918820095219302428)) (node (node (lf 87046201075363972919787536) (lf 123152416636986) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 99739700883462732043010058) (lf 6308413448) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 206716307161204) (lf 882809992380973104) (lf 206716307161204) (lf 206716307161204)) (lf 1008922874092453972))) (node (node (node (lf 1597587) (lf 15301640216) (lf 1597587) (lf 1597587)) (node (lf 130304007577741) (lf 9150593983432754987092) (lf 130304007577741) (lf 130304007577741)) (node (lf 12544308438262509879316) (lf 855777397084340236) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3424553)) (node (node (lf 1302667) (lf 8412697168098940895260) (lf 1302667) (lf 1302667)) (node (lf 101167352135846) (lf 1130496974890811412) (lf 101167352135846) (lf 101167352135846)) (node (lf 1585320401323032608) (lf 127554489204758) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3359079)) (node (node (lf 981871590655615114) (lf 7822338321638029361206) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 55531042086981) (lf 1130534359763107882) (lf 55531042086981) (lf 55531042086981)) (node (lf 13355929156955920744490) (lf 1044928583044513828) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 1008900880973791243)) (node (node (lf 2886000675) (lf 954868681233039424) (lf 2886000675) (lf 2886000675)) (node (lf 42336231399437) (lf 127554354970632) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941725) (lf 130857454469230) (lf 1941725) (lf 1941725)) (lf 15435874315))) (node (node (node (lf 11074183301) (lf 9150359765465805717532) (lf 11074183301) (lf 11074183301)) (node (lf 12819243183) (lf 1117012562409242714) (lf 12819243183) (lf 12819243183)) (node (lf 16711950537) (lf 747678904554274836) (lf 16711950537) (lf 16711950537)) (lf 3522875)) (node (node (lf 5436088337) (lf 7822239236948668891180) (lf 5436088337) (lf 5436088337)) (node (lf 4094124077) (lf 138002668584982) (lf 4094124077) (lf 4094124077)) (node (lf 15504007363) (lf 828750302701420570) (lf 15504007363) (lf 15504007363)) (lf 3449251)) (node (node (lf 88521223397517) (lf 1026920777712959542) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907571875973) (lf 138004682702958) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449960495) (lf 8781442903887011250214) (lf 7449960495) (lf 7449960495)) (lf 1026920779927552054)) (node (node (lf 11611185285) (lf 7822338331533634011208) (lf 11611185285) (lf 11611185285)) (node (lf 121509793800333) (lf 15570763784) (lf 121509793800333) (lf 121509793800333)) (lf 3285391) (lf 10469212184))) (node (node (node (lf 1155211) (lf 85769020981276) (lf 1155211) (lf 1155211)) (node (lf 106114751766673) (lf 137998104625160) (lf 106114751766673) (lf 106114751766673)) (node (lf 6241869909) (lf 1044923084412551188) (lf 6241869909) (lf 6241869909)) (lf 3244363)) (node (node (lf 97866870849683) (lf 7822320301741961707564) (lf 97866870849683) (lf 97866870849683)) (node (lf 1441187618913386528) (lf 1130493677161185312) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 130307497435301) (lf 6125057710773940551712) (lf 130307497435301) (lf 130307497435301)) (lf 3473791)) (node (node (lf 6375596059) (lf 1008918473160097850) (lf 6375596059) (lf 6375596059)) (node (lf 1892559) (lf 693631310173929480) (lf 1892559) (lf 1892559)) (node (lf 2056419) (lf 936849888971980842) (lf 2056419) (lf 2056419)) (lf 105562445267008)) (node (node (lf 2617548809) (lf 125357748158536) (lf 2617548809) (lf 2617548809)) (node (lf 1712335) (lf 828743704692031500) (lf 1712335) (lf 1712335)) (lf 3326221) (lf 123151745237016)))) (node (node (node (node (lf 286731) (lf 1026937269984591896) (lf 286731) (lf 286731)) (node (lf 24741897609229) (lf 1035940071595622476) (lf 24741897609229) (lf 24741897609229)) (node (lf 1008921229322191048) (lf 6125039685380314759180) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3326235)) (node (node (lf 7527046286980976582794) (lf 8412634117704157593628) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12349489316) (lf 1130496974353940492) (lf 12349489316) (lf 12349489316)) (node (lf 8265136760400524181660) (lf 765696601867108374) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3318163)) (node (node (lf 13745439023113) (lf 11543593004) (lf 13745439023113) (lf 13745439023113)) (node (lf 1614019) (lf 138001058676774) (lf 1614019) (lf 1614019)) (node (lf 136904835899593) (lf 127556100816928) (lf 136904835899593) (lf 136904835899593)) (lf 10469212171)) (node (node (lf 106113677893777) (lf 15435874362) (lf 106113677893777) (lf 106113677893777)) (node (lf 120410416455883) (lf 101165404733448) (lf 120410416455883) (lf 120410416455883)) (node (lf 140754200363192) (lf 1071984266475061296) (lf 140754200363192) (lf 140754200363192)) (lf 1117009265149542484))) (node (node (node (lf 872488965) (lf 16643981336) (lf 872488965) (lf 872488965)) (node (lf 1062946280693907596) (lf 126458065109076) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14832803989) (lf 855780695619272716) (lf 14832803989) (lf 14832803989)) (lf 3326251)) (node (node (lf 1695903) (lf 8412724189696705167388) (lf 1695903) (lf 1695903)) (node (lf 16711622839) (lf 1130514567077117972) (lf 16711622839) (lf 16711622839)) (node (lf 17248821457) (lf 114361557975062) (lf 17248821457) (lf 17248821457)) (lf 3391851)) (node (node (lf 18143888236565) (lf 918834386655871030) (lf 18143888236565) (lf 18143888236565)) (node (lf 97926681079912863791333380) (lf 1130514568956166192) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315742797) (lf 104465954013220) (lf 7315742797) (lf 7315742797)) (lf 11543085067)) (node (node (lf 15235063971) (lf 981890278997311552) (lf 15235063971) (lf 15235063971)) (node (lf 121510062301387) (lf 1071947978161569800) (lf 121510062301387) (lf 121510062301387)) (node (lf 25636552814) (lf 130857454518382) (lf 25636552814) (lf 25636552814)) (lf 136348770959466))) (node (node (node (lf 73735) (lf 7822239228152575868956) (lf 73735) (lf 73735)) (node (lf 16040452267) (lf 126458870415456) (lf 16040452267) (lf 16040452267)) (node (lf 52232909905947) (lf 5903651739295679725588) (lf 52232909905947) (lf 52232909905947)) (lf 3440961)) (node (node (lf 14026940557) (lf 954857684640153644) (lf 14026940557) (lf 14026940557)) (node (lf 4094009373) (lf 1130493676758532122) (lf 4094009373) (lf 4094009373)) (node (lf 59930162520133) (lf 6493992588950267789338) (lf 59930162520133) (lf 59930162520133)) (lf 3187075)) (node (node (lf 121506840682645) (lf 136351656640566) (lf 121506840682645) (lf 121506840682645)) (node (lf 125908377182341) (lf 138002669486160) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407076245678) (lf 936849888703545382) (lf 131407076245678) (lf 131407076245678)) (lf 1116992772475125814)) (node (node (lf 1026915284114751620) (lf 918844282260521032) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707800064226900869260) (lf 127556502716424) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3514795) (lf 900814488306286616))) (node (node (node (lf 1155085) (lf 7822284264148849655836) (lf 1155085) (lf 1155085)) (node (lf 864788446912544912) (lf 137999446966280) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510321741) (lf 6494019607249497178132) (lf 6510321741) (lf 6510321741)) (lf 3178833)) (node (node (lf 83418980732527781374738436) (lf 9150485875051465343020) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106115691323553) (lf 138001058627616) (lf 106115691323553) (lf 106115691323553)) (node (lf 1062975421309026468) (lf 6494001599448057430048) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 94560952975371)) (node (node (lf 12819095707) (lf 981901273039798330) (lf 12819095707) (lf 12819095707)) (node (lf 180325276262468) (lf 792710503452475400) (lf 180325276262468) (lf 180325276262468)) (node (lf 991349) (lf 104465013915690) (lf 991349) (lf 991349)) (lf 13422362631)) (node (node (lf 1400875) (lf 136352864600136) (lf 1400875) (lf 1400875)) (node (lf 1958095) (lf 7674512144379207122956) (lf 1958095) (lf 1958095)) (lf 3260687) (lf 981890277923356696)))) (node (node (node (node (lf 1138821) (lf 1026940568519524376) (lf 1138821) (lf 1138821)) (node (lf 90673421238059478307651596) (lf 136353133035596) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1008921229187940496) (lf 1044923083875680268) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3490077)) (node (node (lf 385041) (lf 8043735265026314502172) (lf 385041) (lf 385041)) (node (lf 1499191) (lf 1130514566540247052) (lf 1499191) (lf 1499191)) (node (lf 6510338079) (lf 792721498568917014) (lf 6510338079) (lf 6510338079)) (lf 3490145)) (node (node (lf 1269787) (lf 100062672142390) (lf 1269787) (lf 1269787)) (node (lf 1859779) (lf 1130534359494672422) (lf 1859779) (lf 1859779)) (node (lf 136355080093896) (lf 127554087010336) (lf 136355080093896) (lf 136355080093896)) (lf 819749699509993516)) (node (node (lf 864779649745649808) (lf 109964048269376) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 981897982156300426) (lf 747685501624123400) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 892989) (lf 15570813112) (lf 892989) (lf 892989)) (lf 1117012563684425818))) (node (node (node (lf 1409392645) (lf 7527046286976412385308) (lf 1409392645) (lf 1409392645)) (node (lf 3288719403) (lf 8412724223781565628506) (lf 3288719403) (lf 3288719403)) (node (lf 1843413) (lf 909828289194442764) (lf 1843413) (lf 1843413)) (lf 3359031)) (node (node (lf 1140957193) (lf 9150593952646429409308) (lf 1140957193) (lf 1140957193)) (node (lf 33539064422427) (lf 137999446966294) (lf 33539064422427) (lf 33539064422427)) (node (lf 1153045214430625952) (lf 15570812950) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3342703)) (node (node (lf 18143888187405) (lf 954863183674900534) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111747289283) (lf 1130534360165761072) (lf 117111747289283) (lf 117111747289283)) (node (lf 7315497005) (lf 1044942876695887908) (lf 7315497005) (lf 7315497005)) (lf 864791188308672523)) (node (node (lf 12013887651) (lf 123158187999296) (lf 12013887651) (lf 12013887651)) (node (lf 130305886871749) (lf 127554757672968) (lf 130305886871749) (lf 130305886871749)) (node (lf 17248821441) (lf 936859779476357194) (lf 17248821441) (lf 17248821441)) (lf 819740897712504856))) (node (node (node (lf 4899086345) (lf 864776894657544220) (lf 4899086345) (lf 4899086345)) (node (lf 8781505959783715651750) (lf 15301689444) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12765570287955624935450) (lf 828747003763834900) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3547567)) (node (node (lf 1204243) (lf 94565114003500) (lf 1204243) (lf 1204243)) (node (lf 105565935550638) (lf 1130500273828397082) (lf 105565935550638) (lf 105565935550638)) (node (lf 13134604257418382180388) (lf 828755800259641370) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3416479)) (node (node (lf 990879889489084556) (lf 981890277923356730) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8412670170696942895236) (lf 1130534361507938372) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 958563) (lf 127556100866086) (lf 958563) (lf 958563)) (lf 119856096297018)) (node (node (lf 6912663591) (lf 8265096218100487585864) (lf 6912663591) (lf 6912663591)) (node (lf 1695823) (lf 130857453862920) (lf 1695823) (lf 1695823)) (lf 3211529) (lf 1035922479140667416))) (node (node (node (lf 81000834017446539126980612) (lf 864776897476165660) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959873587) (lf 138000520839176) (lf 3959873587) (lf 3959873587)) (node (lf 6241755165) (lf 936849887495585812) (lf 6241755165) (lf 6241755165)) (lf 3342675)) (node (node (lf 10537312389) (lf 112161729380396) (lf 10537312389) (lf 10537312389)) (node (lf 141300197695649) (lf 137999447474208) (lf 141300197695649) (lf 141300197695649)) (node (lf 15638257891) (lf 8781397864592202580000) (lf 15638257891) (lf 15638257891)) (lf 7113736199)) (node (node (lf 53328528777241) (lf 116555346772026) (lf 53328528777241) (lf 53328528777241)) (node (lf 15638012101) (lf 720657306387382280) (lf 15638012101) (lf 15638012101)) (node (lf 8121147495) (lf 127554758098986) (lf 8121147495) (lf 8121147495)) (lf 1008918476045942860)) (node (node (lf 58827831861283) (lf 8486457149184428113996) (lf 58827831861283) (lf 58827831861283)) (node (lf 53331750363153) (lf 738667307118805004) (lf 53331750363153) (lf 53331750363153)) (lf 3195157) (lf 12885426200)))) (node (node (node (node (lf 1204363) (lf 123152416636952) (lf 1204363) (lf 1204363)) (node (lf 97318390292621) (lf 9150566961834990714964) (lf 97318390292621) (lf 97318390292621)) (node (lf 1744981) (lf 828753600296828940) (lf 1744981) (lf 1744981)) (lf 3277089)) (node (node (lf 1187979) (lf 954848890023739420) (lf 1187979) (lf 1187979)) (node (lf 101717107957927) (lf 137998641578004) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332690051105) (lf 792723697592205334) (lf 53332690051105) (lf 53332690051105)) (lf 3424613)) (node (node (lf 120407194837147) (lf 7527172402059630149686) (lf 120407194837147) (lf 120407194837147)) (node (lf 55531042021443) (lf 1130514568553513002) (lf 55531042021443) (lf 55531042021443)) (node (lf 59930565173291) (lf 1044926384021225508) (lf 59930565173291) (lf 59930565173291)) (lf 954857688331354156)) (node (node (lf 1008911880453062800) (lf 112163071557696) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 51132727140427) (lf 765702099425329160) (lf 51132727140427) (lf 51132727140427)) (node (lf 2056429) (lf 936859785516154954) (lf 2056429) (lf 2056429)) (lf 1117015862219309152))) (node (node (node (lf 4630814725) (lf 8412490002516081475612) (lf 4630814725) (lf 4630814725)) (node (lf 7449468971) (lf 1026940568922259546) (lf 7449468971) (lf 7449468971)) (node (lf 2040033) (lf 909831587729326092) (lf 2040033) (lf 2040033)) (lf 3391803)) (node (node (lf 2214731785) (lf 10469851164) (lf 2214731785) (lf 2214731785)) (node (lf 1414163272302936090) (lf 138000520839190) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 7181492323) (lf 15570026518) (lf 7181492323) (lf 7181492323)) (lf 3252619)) (node (node (lf 85837127663781805736280084) (lf 119858981978166) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125907840344261) (lf 114361558278224) (lf 125907840344261) (lf 125907840344261)) (node (lf 130307430383788) (lf 828755801064947750) (lf 130307430383788) (lf 130307430383788)) (lf 981884780365135883)) (node (node (lf 6778363941) (lf 126456722931776) (lf 6778363941) (lf 6778363941)) (node (lf 130306155323589) (lf 107764488110088) (lf 130306155323589) (lf 130306155323589)) (node (lf 3219847) (lf 1071984268622544976) (lf 3219847) (lf 3219847)) (lf 981870486713761816))) (node (node (node (lf 106507) (lf 981870486714007580) (lf 106507) (lf 106507)) (node (lf 4362477613) (lf 16643981418) (lf 4362477613) (lf 4362477613)) (node (lf 1126020867820175514) (lf 6272613642368306118676) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3457353)) (node (node (lf 5570256915) (lf 8412580083304722071596) (lf 5570256915) (lf 5570256915)) (node (lf 105015575691422) (lf 1130517866014703642) (lf 105015575691422) (lf 105015575691422)) (node (lf 125909316706469) (lf 909831588668850202) (lf 125909316706469) (lf 125909316706469)) (lf 3539325)) (node (node (lf 2214846491) (lf 12885426234) (lf 2214846491) (lf 2214846491)) (node (lf 15503794371) (lf 1130534362313244752) (lf 15503794371) (lf 15503794371)) (node (lf 974899) (lf 828759099868315690) (lf 974899) (lf 974899)) (lf 475147)) (node (node (lf 126455515504802) (lf 8412697192288196706376) (lf 126455515504802) (lf 126455515504802)) (node (lf 6375989323) (lf 6051198665889813790732) (lf 6375989323) (lf 6375989323)) (lf 3178765) (lf 100062672109592))) (node (node (node (lf 112711552868493) (lf 8043681221830785957916) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466531) (lf 138002265882632) (lf 1466531) (lf 1466531)) (node (lf 14832853197) (lf 127556100718612) (lf 14832853197) (lf 14832853197)) (lf 3359067)) (node (node (lf 954848892909928580) (lf 119858310889516) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1153027620231119008) (lf 1130500274499485732) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638257831) (lf 882806692772347936) (lf 15638257831) (lf 15638257831)) (lf 1138712)) (node (node (lf 53330676293657) (lf 119853881704506) (lf 53330676293657) (lf 53330676293657)) (node (lf 15638012101) (lf 101165002031112) (lf 15638012101) (lf 15638012101)) (node (lf 7986798647) (lf 936849889374634032) (lf 7986798647) (lf 7986798647)) (lf 13690830859)) (node (node (lf 783720904639398026) (lf 8412697194487219961932) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12396644407632502259728) (lf 6051225687487578062860) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3227927) (lf 1008916274136809496))))) (node (node (node (node (node (lf 548869) (lf 112157300195352) (lf 548869) (lf 548869)) (node (lf 26941055131685) (lf 123158993305676) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724066449) (lf 855768600991186956) (lf 114912724066449) (lf 114912724066449)) (lf 3195163)) (node (node (lf 6346382602072256233604) (lf 9150485866255372320796) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416606357) (lf 1130491476795719692) (lf 12416606357) (lf 12416606357)) (node (lf 14832804045) (lf 1044949472692011028) (lf 14832804045) (lf 14832804045)) (lf 3162463)) (node (node (lf 10256632915856673923078) (lf 1026915280154820652) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 5570601027) (lf 1130534359360454692) (lf 5570601027) (lf 5570601027)) (node (lf 136904835916005) (lf 1071957877122252832) (lf 136904835916005) (lf 136904835916005)) (lf 981870490002604060)) (node (node (lf 106113677910173) (lf 15033172026) (lf 106113677910173) (lf 106113677910173)) (node (lf 99740291179273090748661770) (lf 15569436680) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17249018089) (lf 127556100948016) (lf 17249018089) (lf 17249018089)) (lf 1026937272601968724))) (node (node (node (lf 1597603) (lf 15435874328) (lf 1597603) (lf 1597603)) (node (lf 130303739076749) (lf 125358553464916) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762974726246480931749908) (lf 7453250294686092181516) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3457321)) (node (node (lf 1433739) (lf 981870487788011548) (lf 1433739) (lf 1433739)) (node (lf 104465954168998) (lf 1130500273425743892) (lf 104465954168998) (lf 104465954168998)) (node (lf 15101305041) (lf 792726996127137814) (lf 15101305041) (lf 15101305041)) (lf 3457383)) (node (node (lf 981870491076804746) (lf 8265060179407863906358) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 46734412128261) (lf 138001058758704) (lf 46734412128261) (lf 46734412128261)) (node (lf 13355938164155175485482) (lf 828759099465662500) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 1008900883859898412)) (node (node (lf 11208532131) (lf 116561118134336) (lf 11208532131) (lf 11208532131)) (node (lf 44535388872717) (lf 765703198936973320) (lf 44535388872717) (lf 44535388872717)) (node (lf 140754267504860) (lf 127556503715908) (lf 140754267504860) (lf 140754267504860)) (lf 15436177510))) (node (node (node (lf 13221666949) (lf 819740897981153308) (lf 13221666949) (lf 13221666949)) (node (lf 16040468655) (lf 136354072559706) (lf 16040468655) (lf 16040468655)) (node (lf 136354475966664) (lf 792714901499068436) (lf 136354475966664) (lf 136354475966664)) (lf 3350935)) (node (node (lf 5436219409) (lf 100067101294636) (lf 5436219409) (lf 5436219409)) (node (lf 4094124061) (lf 16845094934) (lf 4094124061) (lf 4094124061)) (node (lf 15504007331) (lf 855771900465643546) (lf 15504007331) (lf 15504007331)) (lf 3473785)) (node (node (lf 121506840682651) (lf 125356540198966) (lf 121506840682651) (lf 121506840682651)) (node (lf 125908377247941) (lf 138001864179780) (lf 125908377247941) (lf 125908377247941)) (node (lf 13503516619794991923246) (lf 104465954029606) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 100064887128118)) (node (node (lf 15369347237) (lf 8043699260418551283784) (lf 15369347237) (lf 15369347237)) (node (lf 130305886822541) (lf 130854232637448) (lf 130305886822541) (lf 130305886822541)) (lf 3318163) (lf 1116978477548142616))) (node (node (node (lf 1269899) (lf 10469457948) (lf 1269899) (lf 1269899)) (node (lf 864788446912544912) (lf 137998641561608) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6241869901) (lf 6493992585651732906004) (lf 6241869901) (lf 6241869901)) (lf 3260747)) (node (node (lf 1220629) (lf 8043681230626878980140) (lf 1220629) (lf 1220629)) (node (lf 106115691389105) (lf 1130494776672829472) (lf 106115691389105) (lf 106115691389105)) (node (lf 1062977070778040516) (lf 6493992592248802672672) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3506559)) (node (node (lf 6375596055) (lf 1026932871938015290) (lf 6375596055) (lf 6375596055)) (node (lf 126457663258818) (lf 720652908340805640) (lf 126457663258818) (lf 126457663258818)) (node (lf 2056371) (lf 127555698245674) (lf 2056371) (lf 2056371)) (lf 12885426187)) (node (node (lf 3288653833) (lf 9150611991234194735176) (lf 3288653833) (lf 3288653833)) (node (lf 16040730831) (lf 855765302456254476) (lf 16040730831) (lf 16040730831)) (lf 3162383) (lf 125351036928024)))) (node (node (node (node (lf 548883) (lf 116555346771992) (lf 548883) (lf 548883)) (node (lf 59926403964941) (lf 126457528238156) (lf 59926403964941) (lf 59926403964941)) (node (lf 8265082710607389065360) (lf 6272613637970259607564) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3375389)) (node (node (lf 7527046286980775231620) (lf 8486421093999130017820) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12349489300) (lf 1130500272888872972) (lf 12349489300) (lf 12349489300)) (node (lf 53332690034767) (lf 104463939616790) (lf 53332690034767) (lf 53332690034767)) (lf 3342687)) (node (node (lf 18143619768329) (lf 1116987273641803820) (lf 18143619768329) (lf 18143619768329)) (node (lf 13624713411) (lf 138001461329958) (lf 13624713411) (lf 13624713411)) (node (lf 136355080093924) (lf 1044942876427452448) (lf 136355080093924) (lf 136355080093924)) (lf 10470121500)) (node (node (lf 123705863938193) (lf 868410) (lf 123705863938193) (lf 123705863938193)) (node (lf 120410282221763) (lf 104463939616776) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056411) (lf 107764891713604) (lf 2056411) (lf 2056411)) (lf 1008926172627337306))) (node (node (node (lf 1409359877) (lf 6715389547731715719196) (lf 1409359877) (lf 1409359877)) (node (lf 1062944631225090188) (lf 14227947604) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14295802005) (lf 7674638245168773726220) (lf 14295802005) (lf 14295802005)) (lf 3391789)) (node (node (lf 1695919) (lf 8486511165991677591580) (lf 1695919) (lf 1695919)) (node (lf 136902151184567) (lf 137998642167828) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101206689) (lf 15570763798) (lf 15101206689) (lf 15101206689)) (lf 3457387)) (node (node (lf 18143888236557) (lf 112162400469046) (lf 18143888236557) (lf 18143888236557)) (node (lf 112713432342723) (lf 1130517867491098672) (lf 112713432342723) (lf 112713432342723)) (node (lf 7315742765) (lf 127555698196516) (lf 7315742765) (lf 7315742765)) (lf 11543863340)) (node (node (lf 11476983971) (lf 119859653066816) (lf 11476983971) (lf 11476983971)) (node (lf 130306155323595) (lf 792726996127137800) (lf 130306155323595) (lf 130306155323595)) (node (lf 25636552798) (lf 1044946177378304068) (lf 25636552798) (lf 25636552798)) (lf 16643981323))) (node (node (node (lf 188423) (lf 8264961085922410414108) (lf 188423) (lf 188423)) (node (lf 12819226791) (lf 15033253984) (lf 12819226791) (lf 12819226791)) (node (lf 52232909840411) (lf 6051225691885624573972) (lf 52232909840411) (lf 52232909840411)) (lf 3473729)) (node (node (lf 11879587985) (lf 981879282807029804) (lf 11879587985) (lf 11879587985)) (node (lf 106115691372719) (lf 1130494776270176282) (lf 106115691372719) (lf 106115691372719)) (node (lf 13134604257418382426180) (lf 6272640667264605274138) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3219847)) (node (node (lf 121506840682637) (lf 900825483422728250) (lf 121506840682637) (lf 121506840682637)) (node (lf 8412670172896167502018) (lf 16845881438) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040706222) (lf 101166210596902) (lf 16040706222) (lf 16040706222)) (lf 105557411708939)) (node (node (lf 1368103) (lf 112163608428616) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898132620) (lf 127556905418760) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3547567) (lf 954857684640038936))) (node (node (node (lf 42334217805837) (lf 8043645193033766928412) (lf 42334217805837) (lf 42334217805837)) (node (lf 105564995960976) (lf 137999715434504) (lf 105564995960976) (lf 105564995960976)) (node (lf 6510321693) (lf 828755799856988180) (lf 6510321693) (lf 6510321693)) (lf 3211601)) (node (node (lf 10182981046450943836164) (lf 8043699245025388494892) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 141300197744801) (lf 138001461280800) (lf 141300197744801) (lf 141300197744801)) (node (lf 1062977070777794724) (lf 828753601639006240) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 94567328481304)) (node (node (lf 104464343359642) (lf 1008922871206674490) (lf 104464343359642) (lf 104464343359642)) (node (lf 180324806459400) (lf 101164465094664) (lf 180324806459400) (lf 180324806459400)) (node (lf 958565) (lf 127556100898858) (lf 958565) (lf 958565)) (lf 13422362635)) (node (node (lf 58827026571307) (lf 8043735291414593568844) (lf 58827026571307) (lf 58827026571307)) (node (lf 1712209) (lf 666609716973174796) (lf 1712209) (lf 1712209)) (lf 3293455) (lf 1008911876090232856)))) (node (node (node (node (lf 1204357) (lf 119853881704472) (lf 1204357) (lf 1204357)) (node (lf 90673421238057828838834188) (lf 8265123246295321624660) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6107603027) (lf 855774098549407756) (lf 6107603027) (lf 6107603027)) (lf 3178785)) (node (node (lf 253963) (lf 8265096193911231774748) (lf 253963) (lf 253963)) (node (lf 1396180759362289702) (lf 1130517865075179532) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 6376087583) (lf 101165807435798) (lf 6376087583) (lf 6376087583)) (lf 3514795)) (node (node (lf 50031738724379) (lf 12214288438) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235375299) (lf 1130500274902138922) (lf 15235375299) (lf 15235375299)) (node (lf 136355080077512) (lf 6272640672762163413028) (lf 136355080077512) (lf 136355080077512)) (lf 94561892663307)) (node (node (lf 1008894837821505680) (lf 8043699256020504772672) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 981897982089117834) (lf 792721498568917000) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 761917) (lf 909834889216999492) (lf 761917) (lf 761917)) (lf 1026943869671735392))) (node (node (node (lf 2483134469) (lf 7822194192156302082076) (lf 2483134469) (lf 2483134469)) (node (lf 3288719399) (lf 1008926170412744794) (lf 3288719399) (lf 3288719399)) (node (lf 1745097) (lf 936849886958714892) (lf 1745097) (lf 1745097)) (lf 3424567)) (node (node (lf 2214731789) (lf 1026906484061798428) (lf 2214731789) (lf 2214731789)) (node (lf 32439015923739) (lf 137999715434518) (lf 32439015923739) (lf 32439015923739)) (node (lf 1859683) (lf 127556502716438) (lf 1859683) (lf 1859683)) (lf 3482023)) (node (node (lf 51129505521677) (lf 116560447045686) (lf 51129505521677) (lf 51129505521677)) (node (lf 125907840311491) (lf 12752191605) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906676941) (lf 1044949473765752868) (lf 15906676941) (lf 15906676941)) (lf 900819990360948790)) (node (node (lf 15235113123) (lf 9150593972437638709312) (lf 15235113123) (lf 15235113123)) (node (lf 112713566560397) (lf 101166881308680) (lf 112713566560397) (lf 112713566560397)) (node (lf 141303889002688) (lf 1044949476315889738) (lf 141303889002688) (lf 141303889002688)) (lf 85765799510040))) (node (node (node (lf 4899151881) (lf 900805692213379100) (lf 4899151881) (lf 4899151881)) (node (lf 1450033) (lf 136354743648356) (lf 1450033) (lf 1450033)) (node (lf 12765561280206010400794) (lf 855768601528057876) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3195205)) (node (node (lf 1543675923) (lf 11543199788) (lf 1543675923) (lf 1543675923)) (node (lf 105565935550622) (lf 138001058578458) (lf 105565935550622) (lf 105565935550622)) (node (lf 128108474425541) (lf 909828290133966874) (lf 128108474425541) (lf 128108474425541)) (lf 3441021)) (node (node (lf 990878240020267148) (lf 1026926274868150330) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8412670172895966150788) (lf 138002266046538) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 958515) (lf 1044942876830105638) (lf 958515) (lf 958515)) (lf 123154631229498)) (node (node (lf 88859811120685952352403462) (lf 8412670170690432434248) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465227) (lf 666609712141336588) (lf 5436465227) (lf 5436465227)) (lf 3227913) (lf 94565113888792))) (node (node (node (lf 81000834017453136196747268) (lf 105563585773596) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3959840803) (lf 16845832200) (lf 3959840803) (lf 3959840803)) (node (lf 105180088500219139439820828) (lf 127555698065428) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 3391829)) (node (node (lf 117108525670533) (lf 8486457131592242069548) (lf 117108525670533) (lf 117108525670533)) (node (lf 141300197630113) (lf 1130534359092019232) (lf 141300197630113) (lf 141300197630113)) (node (lf 128108608643239) (lf 828759099197227040) (lf 128108608643239) (lf 128108608643239)) (lf 7113736203)) (node (node (lf 53330676293661) (lf 14227767354) (lf 53330676293661) (lf 53330676293661)) (node (lf 1712329) (lf 738671705165299720) (lf 1712329) (lf 1712329)) (node (lf 8121147447) (lf 1071984266072408106) (lf 8121147447) (lf 8121147447)) (lf 1026932874555457612)) (node (node (lf 90067113590792198824411146) (lf 954875278302806092) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 101553310987325458780586000) (lf 765688905285681164) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3227925) (lf 1116998268757737496)))) (node (node (node (node (lf 1335435) (lf 15033171992) (lf 1335435) (lf 1335435)) (node (lf 95119232770189) (lf 8412724220483030745172) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132995625029) (lf 1044926382410612748) (lf 51132995625029) (lf 51132995625029)) (lf 3326241)) (node (node (lf 1302673) (lf 116558702215196) (lf 1302673) (lf 1302673)) (node (lf 105015777091751) (lf 1130488178797658132) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332689952801) (lf 101166075904022) (lf 53332689952801) (lf 53332689952801)) (lf 3457381)) (node (node (lf 120407060603027) (lf 8412616117599299239990) (lf 120407060603027) (lf 120407060603027)) (node (lf 46734412161093) (lf 1130517867088445482) (lf 46734412161093) (lf 46734412161093)) (node (lf 61030076604459) (lf 8781397866791225835556) (lf 61030076604459) (lf 61030076604459)) (lf 981879282806915079)) (node (node (lf 1335331) (lf 8043735284817523802176) (lf 1335331) (lf 1335331)) (node (lf 59928820162635) (lf 792723697592205320) (lf 59928820162635) (lf 59928820162635)) (node (lf 2056413) (lf 127556906319946) (lf 2056413) (lf 2056413)) (lf 15301640199))) (node (node (node (lf 10000375941) (lf 8486276978811053899804) (lf 10000375941) (lf 10000375941)) (node (lf 7449468967) (lf 125358956118106) (lf 7449468967) (lf 7449468967)) (node (lf 2040009) (lf 127556100653068) (lf 2040009) (lf 2040009)) (lf 3440955)) (node (node (lf 3288473609) (lf 1116978477548781596) (lf 3288473609) (lf 3288473609)) (node (lf 11584825526706189451290) (lf 16845832214) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15504023779) (lf 6051252716781923729434) (lf 15504023779) (lf 15504023779)) (lf 3375481)) (node (node (lf 85837127663781805736280076) (lf 8412724203990356328502) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 112713432342661) (lf 138002669437008) (lf 112713432342661) (lf 112713432342661)) (node (lf 1957999) (lf 855777398829170726) (lf 1957999) (lf 1957999)) (lf 981884783653765174)) (node (node (lf 11611185315) (lf 12885770304) (lf 11611185315) (lf 11611185315)) (node (lf 114912724033677) (lf 111063023042568) (lf 114912724033677) (lf 114912724033677)) (node (lf 3227907) (lf 130857453863006) (lf 3227907) (lf 3227907)) (lf 1008892084880637976))) (node (node (node (lf 221195) (lf 1008892084880883740) (lf 221195) (lf 221195)) (node (lf 3288702993) (lf 16845283350) (lf 3288702993) (lf 3288702993)) (node (lf 137453651968154) (lf 6493974571253223391252) (lf 137453651968154) (lf 137453651968154)) (lf 3490121)) (node (node (lf 10403094675) (lf 8486367059599694495788) (lf 10403094675) (lf 10403094675)) (node (lf 1581121) (lf 137999044821018) (lf 1581121) (lf 1581121)) (node (lf 130307766132933) (lf 104463940173850) (lf 130307766132933) (lf 130307766132933)) (lf 3359103)) (node (node (lf 2214846487) (lf 954873077803057210) (lf 2214846487) (lf 2214846487)) (node (lf 1892553) (lf 138004682096734) (lf 1892553) (lf 1892553)) (node (lf 811091) (lf 855780697632538666) (lf 811091) (lf 811091)) (lf 1138746)) (node (node (lf 126456052375714) (lf 981894677043822664) (lf 126456052375714) (lf 126456052375714)) (node (lf 7449731147) (lf 6124985642184786214924) (lf 7449731147) (lf 7449731147)) (lf 3195149) (lf 12214255640))) (node (node (node (lf 95118293049477) (lf 8265042150715703230492) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466515) (lf 16845094920) (lf 1466515) (lf 1466515)) (node (lf 14832853149) (lf 7453367392674450538516) (lf 14832853149) (lf 14832853149)) (lf 3391835)) (node (node (lf 30238247673875) (lf 8412724198492798189612) (lf 30238247673875) (lf 30238247673875)) (node (lf 1153027620231053472) (lf 138001058660388) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 16040911075) (lf 909828290536620064) (lf 16040911075) (lf 16040911075)) (lf 774704907143184412)) (node (node (lf 87045020344130017658339344) (lf 14630469690) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15638077641) (lf 127553281097736) (lf 15638077641) (lf 15638077641)) (node (lf 2039929) (lf 101166881685552) (lf 2039929) (lf 2039929)) (lf 13691347020)) (node (node (lf 95669055742090) (lf 981896876067078220) (lf 95669055742090) (lf 95669055742090)) (node (lf 114912858317001) (lf 6125012663782550487052) (lf 114912858317001) (lf 114912858317001)) (lf 3277079) (lf 13422362648))))) (node (node (node (node (node (lf 548871) (lf 13690830872) (lf 548871) (lf 548871)) (node (lf 26941055131661) (lf 1026932872340865100) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085556881) (lf 7453178237092054122508) (lf 123709085556881) (lf 123709085556881)) (lf 3244315)) (node (node (lf 7526974222789667537028) (lf 7822338307344378200092) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12013838485) (lf 1130493675819008012) (lf 12013838485) (lf 12013838485)) (node (lf 14832803997) (lf 127553281703956) (lf 14832803997) (lf 14832803997)) (lf 3211615)) (node (node (lf 10256632915856606773254) (lf 125355869110316) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 5570650179) (lf 1130496976098770982) (lf 5570650179) (lf 5570650179)) (node (lf 128108608659657) (lf 882809991307231264) (lf 128108608659657) (lf 128108608659657)) (lf 1026906486276390940)) (node (node (lf 123705863954589) (lf 125351439925306) (lf 123705863954589) (lf 123705863954589)) (node (lf 99740291233317385855918090) (lf 720660604922314760) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 17249018041) (lf 1044942877501194288) (lf 17249018041) (lf 17249018041)) (lf 116557561544788))) (node (node (node (lf 873787397950750852) (lf 868376) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 792728653582860428) (lf 9150611997831264501844) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12544308438262509764628) (lf 765688908775505932) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3195179)) (node (node (lf 1695883) (lf 119857237147676) (lf 1695883) (lf 1695883)) (node (lf 104465887019174) (lf 138001058529300) (lf 104465887019174) (lf 104465887019174)) (node (lf 15101304993) (lf 12752191510) (lf 15101304993) (lf 15101304993)) (lf 3539303)) (node (node (lf 981871590588432522) (lf 8412634131997808754742) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55531042021381) (lf 104465416757296) (lf 55531042021381) (lf 55531042021381)) (node (lf 1941613) (lf 855780697229885476) (lf 1941613) (lf 1941613)) (lf 94567328989228)) (node (node (lf 11476967587) (lf 8265123235300205346880) (lf 11476967587) (lf 11476967587)) (node (lf 100344827939109294114947084) (lf 101166210138120) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7986864223) (lf 127556906369098) (lf 7986864223) (lf 7986864223)) (lf 868363))) (node (node (node (lf 13221798021) (lf 7379517370382741323804) (lf 13221798021) (lf 13221798021)) (node (lf 11745452199) (lf 125359358771296) (lf 11745452199) (lf 11745452199)) (node (lf 1794139) (lf 936830091722407956) (lf 1794139) (lf 1794139)) (lf 3375425)) (node (node (lf 10805715085) (lf 900814488306401324) (lf 10805715085) (lf 10805715085)) (node (lf 4362575917) (lf 138004682096662) (lf 4362575917) (lf 4362575917)) (node (lf 1035953273856082082) (lf 1044923084815204378) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3506553)) (node (node (lf 86322065875085) (lf 12214681654) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747289221) (lf 111063426048074) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040902862) (lf 882806693175001126) (lf 16040902862) (lf 16040902862)) (lf 12214255627)) (node (node (lf 125905692565637) (lf 8412634141893413404744) (lf 125905692565637) (lf 125905692565637)) (node (lf 8707854109071898132676) (lf 107764890763272) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3326211) (lf 94561892663320))) (node (node (node (lf 1400971) (lf 7379562406379015110684) (lf 1400971) (lf 1400971)) (node (lf 105564995961004) (lf 16844505096) (lf 105564995961004) (lf 105564995961004)) (node (lf 6241869853) (lf 828753600833699860) (lf 6241869853) (lf 6241869853)) (lf 3342667)) (node (node (lf 46731190542357) (lf 900814490588217388) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115691389089) (lf 1130496975696117792) (lf 106115691389089) (lf 106115691389089)) (node (lf 1062977070778040484) (lf 828752502127362080) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3539327)) (node (node (lf 10805829787) (lf 112157300195386) (lf 10805829787) (lf 10805829787)) (node (lf 1646665) (lf 738667307118723080) (lf 1646665) (lf 1646665)) (node (lf 1859763) (lf 1071957877793341482) (lf 1859763) (lf 1859763)) (lf 12886040640)) (node (node (lf 3288637449) (lf 126457259802696) (lf 3288637449) (lf 3288637449)) (node (lf 1695947) (lf 7231790286609372577804) (lf 1695947) (lf 1695947)) (lf 3211535) (lf 7114014744)))) (node (node (node (node (lf 548899) (lf 14227767320) (lf 548899) (lf 548899)) (node (lf 26941055082509) (lf 13691076684) (lf 26941055082509) (lf 26941055082509)) (node (lf 941365585509941392) (lf 828750301761896460) (lf 941365585509941392) (lf 941365585509941392)) (lf 3391773)) (node (node (lf 139275) (lf 918820093004709916) (lf 139275) (lf 139275)) (node (lf 11946721428) (lf 138001058463756) (lf 11946721428) (lf 11946721428)) (node (lf 6510338139) (lf 127553683800086) (lf 6510338139) (lf 6510338139)) (lf 3408225)) (node (node (lf 18143619751945) (lf 136350985551916) (lf 18143619751945) (lf 18143619751945)) (node (lf 15235326147) (lf 1130514568285077542) (lf 15235326147) (lf 15235326147)) (node (lf 128108541542600) (lf 1044946174962384928) (lf 128108541542600) (lf 128108541542600)) (lf 1116978478823964700)) (node (node (lf 123708011454621) (lf 136347495776314) (lf 123708011454621) (lf 123708011454621)) (node (lf 8043708269824413548682) (lf 127553683800072) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 958557) (lf 114361961480272) (lf 958557) (lf 958557)) (lf 119856096428122))) (node (node (node (lf 2483101701) (lf 7084324429206577840156) (lf 2483101701) (lf 2483101701)) (node (lf 1062946280693858444) (lf 1117009263874359380) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510330671253) (lf 1044931879968833548) (lf 121510330671253) (lf 121510330671253)) (lf 3457325)) (node (node (lf 927837191354318986) (lf 1008892085552283676) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 16711688377) (lf 1130534358286712852) (lf 16711688377) (lf 16711688377)) (node (lf 17248821409) (lf 130854232637462) (lf 17248821409) (lf 17248821409)) (lf 3285391)) (node (node (lf 51129505521691) (lf 8265096208204882935862) (lf 51129505521691) (lf 51129505521691)) (node (lf 117111478853827) (lf 138000521216048) (lf 117111478853827) (lf 117111478853827)) (node (lf 7315693645) (lf 882809991575666724) (lf 7315693645) (lf 7315693645)) (lf 1116987274916986924)) (node (node (lf 12013854883) (lf 8412724209487914467392) (lf 12013854883) (lf 12013854883)) (node (lf 114912724082829) (lf 101166478606344) (lf 114912724082829) (lf 114912724082829)) (node (lf 17249018081) (lf 127556502929476) (lf 17249018081) (lf 17249018081)) (lf 16644137080))) (node (node (node (lf 319495) (lf 8412535038512355262492) (lf 319495) (lf 319495)) (node (lf 16040452263) (lf 136354475212896) (lf 16040452263) (lf 16040452263)) (node (lf 12765570287955625001034) (lf 6125012668180596998164) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3506497)) (node (node (lf 14027071633) (lf 1026915279751823404) (lf 14027071633) (lf 14027071633)) (node (lf 106115691372703) (lf 765696606900404250) (lf 106115691372703) (lf 106115691372703)) (node (lf 13134604257418382426148) (lf 828753601236353050) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3375485)) (node (node (lf 720662262378037388) (lf 918839882200645690) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 7822338331541218279556) (lf 16846225598) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407076245678) (lf 127555698212902) (lf 131407076245678) (lf 131407076245678)) (lf 112159514787898)) (node (node (lf 3691307043) (lf 9150503904843137646664) (lf 3691307043) (lf 3691307043)) (node (lf 8707854107422429315212) (lf 127557308121096) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3383707) (lf 1008900880973791256))) (node (node (node (lf 80999653353768227677749252) (lf 8265006121918684200988) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105564995944592) (lf 137999849668616) (lf 105564995944592) (lf 105564995944592)) (node (lf 6241820749) (lf 1044931880505704468) (lf 6241820749) (lf 6241820749)) (lf 3244369)) (node (node (lf 10537312403) (lf 8412634126500250615852) (lf 10537312403) (lf 10537312403)) (node (lf 106115288670369) (lf 1130514567882424352) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892455) (lf 7674593220167616217120) (lf 1892455) (lf 1892455)) (lf 100064886702104)) (node (node (lf 1318945) (lf 1026937269984591930) (lf 1318945) (lf 1318945)) (node (lf 14027399365) (lf 127552744161288) (lf 14027399365) (lf 14027399365)) (node (lf 958549) (lf 1044942877098541098) (lf 958549) (lf 958549)) (lf 954875280517398604)) (node (node (lf 58827831877675) (lf 8265096220299510841420) (lf 58827831877675) (lf 58827831877675)) (node (lf 53331750412365) (lf 1044916486805815308) (lf 53331750412365) (lf 53331750412365)) (lf 3326223) (lf 1026926274868150296)))) (node (node (node (node (lf 1335429) (lf 14630469656) (lf 1335429) (lf 1335429)) (node (lf 90673421238059478307602444) (lf 8412697198885266473044) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5704933395) (lf 1044925282898968588) (lf 5704933395) (lf 5704933395)) (lf 3211553)) (node (node (lf 385055) (lf 8412670146501176623132) (lf 385055) (lf 385055)) (node (lf 1396180759362289686) (lf 137998105296908) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 12913153249393756454942) (lf 127554086502422) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3375461)) (node (node (lf 85232590831888008332066826) (lf 864791191127326774) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1613893) (lf 138001058709546) (lf 1613893) (lf 1613893)) (node (lf 61030211084331) (lf 828753601907441700) (lf 61030211084331) (lf 61030211084331)) (lf 864785690750451723)) (node (node (lf 1008911880453079196) (lf 8265060184905422045248) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1679437) (lf 101165807435784) (lf 1679437) (lf 1679437)) (node (lf 1711431637323710524) (lf 936856486981271620) (lf 1711431637323710524) (lf 1711431637323710524)) (lf 123154631311456))) (node (node (node (lf 4630618117) (lf 8043555121041219354652) (lf 4630618117) (lf 4630618117)) (node (lf 7449485359) (lf 123159932829786) (lf 7449485359) (lf 7449485359)) (node (lf 2040021) (lf 127555697999884) (lf 2040021) (lf 2040021)) (lf 3522871)) (node (node (lf 3288473613) (lf 125354795368476) (lf 3288473613) (lf 3288473613)) (node (lf 1414163272303001642) (lf 137999849668630) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 6913040483) (lf 127556905418774) (lf 6913040483) (lf 6913040483)) (lf 3359091)) (node (node (lf 33537050976269) (lf 8412697182392592056374) (lf 33537050976269) (lf 33537050976269)) (node (lf 125908377182403) (lf 16845881528) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906676909) (lf 1071984265669754916) (lf 15906676909) (lf 15906676909)) (lf 918834388870463542)) (node (node (lf 1351717) (lf 1026926275271098432) (lf 1351717) (lf 1351717)) (node (lf 121509793849485) (lf 127555160375304) (lf 121509793849485) (lf 121509793849485)) (node (lf 3187075) (lf 127556905582666) (lf 3187075) (lf 3187075)) (lf 864776894657298456))) (node (node (node (lf 79791760533807327459983364) (lf 918820090991296540) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288719405) (lf 15435907174) (lf 3288719405) (lf 3288719405)) (node (lf 137453719216330) (lf 6051252713483388846100) (lf 137453719216330) (lf 137453719216330)) (lf 3227973)) (node (node (lf 1812111379) (lf 7822284272944942678060) (lf 1812111379) (lf 1812111379)) (node (lf 105565935485086) (lf 138001461231642) (lf 105565935485086) (lf 105565935485086)) (node (lf 128108474425509) (lf 936849887898239002) (lf 128108474425509) (lf 128108474425509)) (lf 3473789)) (node (node (lf 990879889489035404) (lf 1035933474257109050) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8412670172896167501956) (lf 1130534361910591562) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 974947) (lf 1044949473899970598) (lf 974947) (lf 974947)) (lf 9329000506)) (node (node (lf 127005875298467) (lf 116561655005256) (lf 127005875298467) (lf 127005875298467)) (node (lf 6376005711) (lf 5682263784414951669772) (lf 6376005711) (lf 6376005711)) (lf 3260681) (lf 11543085080))) (node (node (node (lf 95118293082253) (lf 9150449837458353291292) (lf 95118293082253) (lf 95118293082253)) (node (lf 3959840787) (lf 16845881352) (lf 3959840787) (lf 3959840787)) (node (lf 15101305051) (lf 882809990501924884) (lf 15101305051) (lf 15101305051)) (lf 3424597)) (node (node (lf 14295474325) (lf 116559775957036) (lf 14295474325) (lf 14295474325)) (node (lf 869299194036617376) (lf 1130494776941264932) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16040927463) (lf 1044931881311010848) (lf 16040927463) (lf 16040927463)) (lf 9329000472)) (node (node (lf 35736342700049) (lf 1008926169741606970) (lf 35736342700049) (lf 35736342700049)) (node (lf 15638077641) (lf 747678904554258440) (lf 15638077641) (lf 15638077641)) (node (lf 974951) (lf 104465954111536) (lf 974951) (lf 974951)) (lf 112159515033676)) (node (node (lf 90068884478223274941366282) (lf 116561923440716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396576851988690042896) (lf 792710503452557324) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3162391) (lf 918844280247222296)))) (node (node (node (node (lf 1597579) (lf 1117015860944044056) (lf 1597579) (lf 1597579)) (node (lf 97318390243469) (lf 1008922871877861460) (lf 97318390243469) (lf 97318390243469)) (node (lf 46734814781461) (lf 6494019602851450667020) (lf 46734814781461) (lf 46734814781461)) (lf 3227943)) (node (node (lf 1433745) (lf 9150539909450900865052) (lf 1433745) (lf 1433745)) (node (lf 855785096552530086) (lf 1130491477332590612) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1585320401457348688) (lf 127554354970646) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3506533)) (node (node (lf 711654513434574986) (lf 900819988146356278) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 55530505183301) (lf 138000118562858) (lf 55530505183301) (lf 55530505183301)) (node (lf 13355938164705535475786) (lf 6494019616045590200356) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 981879282806915083)) (node (node (lf 2885984291) (lf 8265096213702441074752) (lf 2885984291) (lf 2885984291)) (node (lf 44535388921869) (lf 101166075904008) (lf 44535388921869) (lf 44535388921869)) (node (lf 2105581) (lf 114361558089808) (lf 2105581) (lf 2105581)) (lf 15301640203))) (node (node (node (lf 11074117765) (lf 774704904928591900) (lf 11074117765) (lf 11074117765)) (node (lf 11879702699) (lf 126458467762266) (lf 11879702699) (lf 11879702699)) (node (lf 15101239497) (lf 1044942875085275148) (lf 15101239497) (lf 15101239497)) (lf 3473723)) (node (node (lf 5435957257) (lf 136349911810076) (lf 5435957257) (lf 5435957257)) (node (lf 1414162721943142426) (lf 16845881366) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15369789635) (lf 6125039693076896153626) (lf 15369789635) (lf 15369789635)) (lf 3408249)) (node (node (lf 85837127663781805736230924) (lf 1008906379203444790) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 125908377215173) (lf 16845832286) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449960551) (lf 828759099599880230) (lf 7449960551) (lf 7449960551)) (lf 1008906378532012043)) (node (node (lf 125905692565667) (lf 1116998268758081600) (lf 125905692565667) (lf 125905692565667)) (node (lf 121510062301325) (lf 114361557975048) (lf 121510062301325) (lf 121510062301325)) (lf 3252619) (lf 1026906483658555416))) (node (node (node (lf 352267) (lf 1026906483658801180) (lf 352267) (lf 352267)) (node (lf 4362477585) (lf 137999045009434) (lf 4362477585) (lf 4362477585)) (node (lf 1810525) (lf 828750302298767380) (lf 1810525) (lf 1810525)) (lf 3162443)) (node (node (lf 12013707411) (lf 864785693569187884) (lf 12013707411) (lf 12013707411)) (node (lf 175926223011888) (lf 138004279803930) (lf 175926223011888) (lf 175926223011888)) (node (lf 130307766132901) (lf 1044942876024799258) (lf 130307766132901) (lf 130307766132901)) (lf 3383707)) (node (node (lf 6375612447) (lf 981894675969933370) (lf 6375612447) (lf 6375612447)) (node (lf 1695939) (lf 138004683096174) (lf 1695939) (lf 1695939)) (node (lf 811059) (lf 1044931881982099498) (lf 811059) (lf 811059)) (lf 981890277923356683)) (node (node (lf 126456052433063) (lf 119860189937736) (lf 126456052433063) (lf 126456052433063)) (node (lf 7449862223) (lf 6272559594774731063308) (lf 7449862223) (lf 7449862223)) (lf 3244301) (lf 105557411708952))) (node (node (node (lf 112710479093893) (lf 8412616103305648078876) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282388643) (lf 16846225416) (lf 12282388643) (lf 12282388643)) (node (lf 15101305045) (lf 7674728321559367811092) (lf 15101305045) (lf 15101305045)) (lf 3440987)) (node (node (lf 30238650343447) (lf 8486511174787770613804) (lf 30238650343447) (lf 30238650343447)) (node (lf 1153027619828400288) (lf 138001461313572) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15504007335) (lf 936849888300892192) (lf 15504007335) (lf 15504007335)) (lf 819740903416971292)) (node (node (lf 87046200935750735069642768) (lf 1117012562409111610) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1663051) (lf 96760244649992) (lf 1663051) (lf 1663051)) (node (lf 206716307161204) (lf 127555698294832) (lf 206716307161204) (lf 206716307161204)) (lf 1117004867103031372)) (node (node (lf 94569476931722) (lf 119860458373196) (lf 94569476931722) (lf 94569476931722)) (node (lf 123709085573325) (lf 6272586616372495335436) (lf 123709085573325) (lf 123709085573325)) (lf 3326231) (lf 1117002666804314136))))))
set_option maxRecDepth 524288 in
private def p26037 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x83c096844d106d0b560518e5316862ae2003c24d000e069416a8b409cff39fc04c4e818d7617ea4ddc9bd0a7e26ea738cabd14ea013411b80bd15d62b54738810d01b239fe2f58dfd02012d061268007034a076c27d8b409cfb02642f485bf0bf6041a56ece7d15ba05945584e7d82c2058c5624e7b80ba017c5684e7995a2058455c4e7380c6052472645b78d9617da003c007049a15942db81d89c9301347244e71957a2cfc02683df0131399612682d5853a0762003c59b049a018c72d82290122163400b8021004a2d4c739809d015605640b48089010a0e541cb812905aa00845a9819d0b36093472d822900be08ec738804d000e39dc5698b2f165603641ef844d0a3a0e1c73281168c131abc3044e7783ce081453d8e758476017c2c683dd0a3a23e40fb86270b76179c04c80c115921134579400795f62b2c5718b031602036406080069ce7093416d829d15fa2c940f38a749ce3166c1268e5b04522d0c736c2db053a2af25a1c02116a600942c680ab072a2aec55a8ab115822b14102851d089a23e216ac2d5157116de14e828a85ab2b9c58a8ad1163e2c6c060823700ba0364003c3df089a001a048c59b012216dc03182d5150209345a182291cb706b41004b43950238cc5a14e5185ba05f2719c2e516470a741694a8185aa2c1458981e315012a6616e829305a50b562db8091043e2ccc16a824d034a38cc0ec46658286397a2dbc5b70146396a2dbca99012239ac7338af5016a090c02d8e6d1646199472d816b16ba2b1c570812d0b6e043454045b781b201347258e511c5e026411c8b1303b20a4c08085f70bf216dc2dd86150c0a05fc24781169cb7024473582431cb519960488e6b0486199472dce5b05ad199654c80911cd6399c57a802116a62b840968e6d1646166c11681a5162608e40278025016a394402d858d01560e545ae8ac716ae392c06c844d0cc939be36686049cdb2a640488e6b1cce2bd405a8e510486016c101858d043208045828021004a00d45a98ae1025a01bc2ed85b70c0639b416b80ab072a2d745638b5701b2113408b4e6d8122396c735c59b045608bc03382491cd3069c1004665822e026430285c38d9a179a003c1170c0a18242dd85c30bce199404c80070705399e0b4824305d60b5a048c0911685399630486af0cc9398e30a817e9c5f03640268e2e9cc30b5c05782dd07a6393e0be80991c9e185272fc58d1cbb01940914e5782d20b9c16b4e4981b238c604c8e2f8bd216fc2fd810296a705ac71c4aaf8bfa1abc310409196a62abc15480911ca62c8c2ce82d7013a028c0b5816904ca2ccc1028207160a2a64144803f02a202125a9caaf053a38ba557c0911ca62c8c2ce82d31c8e0b7417382e515ea2ccc72880c1040a081c5828a990512018c01f8085155e04a40a88a8102d638e4087802d01a61c760be80e90be7185c36685f28123024438e8b43055238c416d471d812238c416b40919cae1634390871d0122394c591809d02d605a45ae8ac715c203645a98e489cb70b945a14e5380ce394a72cc3af0725395e2c6816b16ba2b842268e488d571b4c3554e55848603241344e53849207f2048c09115c20584563409585ce0b4a048ce5115ea056404a80910b1a01940918127028204a40a180d3155e2a64563803300de177c2df85f501d2042c5404e5182ba2b1a727c6cb0bc92d4e5708af51c9e392c02e859d0b1a113447c88cd03e220dc08b815302a21814304803d011216ec2e183970bce19941c180990606030c5a983bd16b5393e094812b025a2abc54c8e4d807a0212725c58d07b639267008b569c8f0274722c09f05b5390e1268e41834a076271fc24d1c7b06940ed4e3b8ae216ac6e6857e9c73163471bc065024d373e2b88dce9c6b37342c04e33853a2d0a718c24d1c5f090c59982d59626079454042d385aa02a4169463781560b5a2e6c5cd0c6d38b60d78e2b836215a203cc48900f1172e21186790b06172c3634e2988da05cc250413b822a04ea36ec6bd0b9f173c36e8e278ae216b270ace150c71389613c828c9c47193c1704e218352009a70fc5cf0c8d38762bc85ac9c370b8414b8e198c8e18ce36f86329c2f11ec2d246118c2219de36186768cf71b7c33d4e158dbe1af22e4c5c90c6a0a5a709c0210046131a03cc18b00f2054a708c24703f5383e2428535068a0f1a348c57f093e104e36086c30d21102e20580a1082538362bc82949c170054011834e9c13019c0d38e07849207ea702c5a10902065c0ca816905f1380e1888de69c0301a41f38311072937fe05080ab032937f635785fc9bf70f9c6fcc3651bef13cc2b44df5814e009a6f9c56d09a61a6e2cb869b0d861b520d4c1a91be306ac2b44def89020f32342c6cb0d09066e24083d0832f066c04e81969bdb14e42d24deb8d9619aa6f4c2450a9d379e03483e7071d12c625884a90b49379653d844d14f9378e034830d07520f841c74de18b2e0b7c36886d30c91377e0e481c1004d377624485a49bb71b7c3674dd98ad616042678dd78d7e1a6636986989bab08446e9c5970c5e1ad436b4dd18a72102624085a48803100420480ae9b9f16042d58dcd8d7a372e36f86dc9b9315ac6e3c5750b0537166e282c1059221926e2c875058a256a6e1c2c9059623826e0c875058e21026dfc27305820ada2bfc56b0afd) (q (ReplayFast.packedGroup 6 0x125455f8a6115ae2aa40328ed71052205431c82fd02ce048c0c7881b091e38d47134639957e2aa476b827305de1bcc15c86390dbe1af46e446f38b3a0b0c16287d50f82087c0ab4495855e2b7c14485791272163417382e51d1a01940b58ee102460b6c41486f30dea2054094823104a215ac048849515d22a1c53982d50176393a766ce9d16113a3614482730b3a3b740a88ad30f820b1415c863d14d21b0c0f2863505292b7e49c856505160a3c0728ecd1dca0b9c73c82e51d9e3a345658ad303c216ec5668adf04a213e40ef4ee58aca0a3c56b8aff01ba38e40548a7703c62d3c58684fb03bd3b3615882af05a61d8c3f88ecd15ad19f6369867c9dc70ddc2074ee18b3a163417382e502d6048c16d815704a201ac76f80ff1d5e16ec5394edf95663b3c0878a669dbb2b5c54e82e71592043c5344edb81ca3b3456b82e71d9e3b0c5644ecd8b1a037473c8125157e0504576810d14ed3b1e2b28ecd166d24e6160893904e60ae432186530dce0b741698b370562387476c82c104e60ae431e86c30c6a18e436f8647166e2afc7638e0d05c207840848aff05122aa276cc58d102a123c21d881a92730b741698b37056224e45a64ed7821629da49cc58d1272123c21d893e9dab013416f82e104b609640ae81f702023a043144ed38d861b022f6c5ed01313b467338e6a9d9f2ac473c8a9a8ceb1b4c33a4ecd851a39e456a4ecb872a2d22764c2e515a93b1e1608eb11c3f0b7c70f86389d8b063c17e4ec3821a29a2760ce9316913afe5a483dd16a13aee0328eba9d7b05ac16d4ebb83fe07f401080a91c713ae60b386649d6f39cc17f4eb380ca16347594eb580ca1634015802d15222aa4759c0dd028e0492758c273057139ce0638e729d5f04340858a9f0cca2a0a756c2510b9f0f942a6449584aa16042dd86bd092a173a755ce7905192b46568851d15b116fe12a8eab000e16fc7564eab8b7e3aac756cb0b03ca29d2755c2510a021522550c3e5015d23e61198235160d16fe12a88f91d3a16fc5508eab053a29bc0f3828915ed3aae47c82551d3a3a961288ea505b5395e1ed8e9a9543094472b8aa1053a14040ef4aa18b3a054455b8ae5159a2a84084812b0f6116fe12a8e9d04a205ac2df4ea984a2153273cc0dd16a5393604e80a31c9923e647c82511cf23a96055854c9cf323e412885be93772bbc0ae8ac091f317142c689bb11f2079424a8a7c937717140ac80911ca639e47478ea300ca26ec05685bf8b7e0b6a751ce8d1562056c5594e8f95ce057455c4e798b8a02447298e57014a02b475489bb8a3a07940ac858d14ce29ec0b0839514d2008c71c45c584aa16ea2dfc2a905ad16ee0488e9d03ca16ec1ee8ea08b77024474e85bf03ca030402782371cf229c402f80990bce17b42dd85c50c4e1ac453f82371d1e096c7498a7b0a3a151427781d31376251c15683790a253a3e0d1805f03ee14747504e7980ce09240fe8e6b043a3aaa6f2c58d15f3380458d45bf9d3a024475282370b1a05a472b82e7013e0294056824905a6064c1498aa30b7e39ac041866507262be473c80bd14e229a46f2851d04be26aa73cce7b1cf12be673d8ad9158229ec06c80bd1cf92a8e1ee83df1d262d522dfc5bf06fe3a8a2dfc5bf03ca29ea30fc6bb0c3d16fe17382d30526395c1248169009e08dc03085bf0cca2a8c28e8af91cf307945338a6901b239f257cc58d017a29a46f2825d11f12a8e55c8af91d1e39e22dfc061009e08dc75680990bce17a42dd85bf0c4e17ec7578ab915f239e40a08aa29d5f018411b81a30a3a07940fb820714c52a8e55c8aa314e2042c0804ead817a02dc5314eab83c207945364ea983ca29c2753c6190bab1aec2ea4ea583ca29aa751c1e51d4316347008a7a9d3b001c7388ea10122163455b8e9d02b205740b08ae5159a395c0328e390cca02b412480231cd62a245838395040e2c3c28e890a9ce3016402e805f159a2c1c0b58e709d4302f45374e9d800e2adc74b804d01223a7411b80990bd216fc2fd8ea115ca0b9c16982931cf93a86750810d14dd3a8674b8e9f809a040a74ec58d07ba3a6e7008b0e9cfb013473e4e9781a6036474b4e998dbe18e274bcb5315993a5605582da9d2716347004e91818202f45354e7980c239e473e4e8f9ca602f45384e8d82ba05845644e8b8aca05a472b82a305b5177636685dc9bb715842cb8ddb0d6d3a2601f80849d0f063c17f4e858bca1b2c2ed4e5987c23962741c5e901313966031858d1cb139de0a481929ceb16642b282a305fe0b4a738ce3904922d0e0108200968309241004b258cca2ba2543c15d15750b562c683dd1c022caa003c0071cd6394c04882d5150e2c5a57cc0d301b22d4c5684a878122001c16a824d0b32017c5438af905fe0b4c16b829302b205ac7384af9950e024400382d51cd609340b482d705b60a4c5478abd15f2058406c804d016e081c11d805f164a2d0405783d31cf92d062c68191167e23ec2478902964b01a4393851d16712be62b28ad51cbe05041464a878122001c59282d59cd6394c126859d0b1a0a7472b82db03b2028c055815902d600940ce81a502a60e5416a8a8715d22b4c5468afb162a2cbc595812d089a082c41b4a87809a2be45a08e75040a081c5434b41809a39dc5804af98b3a054c2c68a8b15f22b445738b1b163e) (ReplayFast.packedGroup 6 0x2b541728a848a0305640f2810d0176012c02e80d9121a160c2fe8129025a1abc54285eb0c42078c28082e5151e3a2457e45f7815602a42a641ed85ba17dc0f64af583ca2ca2565c16f0c0f048c0b645f782de048c14982d302d907b616e810d0176048c0ac809d0152012c0f68a85159a017448685f70bfa1b2c35785db0bd62b2c04c8af515ee00bc0f38b091616099475582030c0e2a2257ac123159a017416e80bb013a02a412c8b091d12099454482030056181a565ce5716212a16091809d01520794542826d15a52a160ac81e5021a02ec025805d121a17f435785eb0c423b440f185008c0f04b4037450182b202ac0548afb034608e404c81d505aa13bc2a88b3283db0b740b781230b3a054c0f68a8500ba16740b7812302a6012c0868159150a24340f181e50bf61aec30380d90252140408b844d165e02a47618b02950b048c05481e503c62a12280c16f0a012a165658ad28a0316740918153015207940f18e9316023b0c59541ed824604a4086815900961634566805d01b224342fd86bb0c0e045c74d844d1621048e0b58ed9161a02ac0548abb1dc207b4725812283db163402f806115f1048e55d816b16323b3c0b3816b02460434576412382d63ad40f68b211d9e05ac0ac80a90146012c2c68123024a008406981010bfa1abc2f580990476076c2808b5083db02cc0f6412382ce048c76f816b02462b8c0ac804b150a0262571c2331651048e0b58159015602a4025812303da2a1404c823b0a9a2d42542cb211d9e05640258ee50bd107b608981e902ce02ac05480bb017e2bc45428e5915ea2bba091c1291576044c0f4816702d60564025859d0b3201ac05981571dce080c0f6820b01321794365861502462b8c14482fa9dcf02cc5908ecf02b2012c03785df1dcb1aec2fd81049dc305ac5a64b5d815602a41ee8b5d1d9714042a84b219db205ac5908b0c962715345894e578b1a395a725c3df0a9a392a57ac51d15e92d7e2c68e0116012c86590829302d602ac05480a30b1a07640128eca96432aec149811303d202a45af851d03be13ec5904b5f852602a40ef850109f62d7a27cc0ab015213e42a84edf81763a445744edb87be392a57ac54d15e93b6608981e902d602ac054858d03ca078c5948aff154e2c642a68b511daf147476ace0116913b4604e80a904d93b3e0b58abe9ca316341ed8e0115812b8e0ac809d0152166c1168ae31ca20992759c2431d79170e74086068b73004404c85c30b712bee57d8b151cd3019c7344aa7834e2a9a757c3951655195e35d86569d5708c40648b0d1d0b0b941364e6580c6086c0fe4e5b848a153271cce85013137ae2f3809895bf02641fd8deb0bc92aee0338e34954f019c10c81fe954b069473249bf809602cc4df4a9f82162a9a4dfc06f00ae24e62ea85de921b036408046f582d61bce12182d684eb017c0fa41e9892a24e40f4827500ca15942cd81670cca3b4415082a71c6a08ac06682ef1dad18962b586f2824701942ce858d0482099404e80c90246188e71c80dd02ad07a637a893900ca12542c685650c4a09d40b78167024605041468adf055620a44df890d0d82192c361862303d11b06163825b05c518962b586f51272019424a858d04ea05bc0b3812302822b7c37986c50d821ad436186250c96396c0f487e70fe20b0c17041e98aca2a7c0f481cd054e399c552810b1575396e46988df1b9f0b041704a9f84b626f254dc2c105bd1bd60db893900ca16342b2827502ce048c0a0828e8ab708fc1004275892a09d4154855a8c771b4c31d4583809602ec0ae817d02023a0430c455580ca1634091859d1c7203740ab806b0aa9156e49c84950aca3aac15045559d5e2a6c0878ab284eb24e424a856504ea0a84151816b049a0b5a13ac939092a0a4c54f87e70dea1fc4160855505be09540f282ab105215ac6e786f30a7a1afc74e86d3157e18ec15c82bb04ea09dc76a45558fce192432586510da61b0c329863b0d821b9c15c85550ab616b476c858310512a7e032858d0aca166c76d8a9f021e043454d8ecf1cb62aea54fc0650b1a15942cd8ae91566042c54f8e791cb73acc06e82a7024e090404e8e5b04ca3b76144822c9db7079c76d8ab315c6042c1448a9e9db7043c0868a9b05122ad249cc93914d12a76066826c94bf19c432285e29273297c54e849515ae2b5414e8acd03c624e276bc24104d92b2e5658ec38192087c1324e8980c6032410f8e889c9f399c5694a5f95aa29a47278a5f092a0aac76187e70fe220a41608ad7053a2b340f282df0de63b1e769864a9d87042c5584e8d836e0a3a727c0e515be125271ac1ad048e080256fc56505520a32563c24103b116062c08a878b2e1afc36986d092730a2456545cf848a173a48bc54d158d172e2b5841508c6172a3edc2411c81125624a8ec68b770b941694495892a1d5c2dd82891dca0b4c76d87e68b7712542dd8abf15523b5c3f345bb892a244c3ab82d30fce3b8476e44958b3a163449c8495122e1d145438ec705ce0b9456f8e7902d60b6c091825102ae01ac3ed8edf1d5e29ac0ae81090b762de256fc91705ce2b245588ec30fb52a1e59b8abf092a3b941448aa91dae1f6a379c5710b01125649c8adf092a0b4c59b8abf05122aa476b87f0892b125476346398aca3aaa24acadf0af216342cc8289055e))) (q (q (ReplayFast.packedGroup 6 0x1ae2007c12300ba012c2c680a7015a0f4c5a68a6102c638041f58b49122e2b7c04c85e50bce1b2c36685db0c0a189c3308b21000a003400783070612046408b82c515462c6415a851d03ee0e1c2d385330736376a551caa303fa2a44101839f00e52c861c4838316320e7c5518a9095ff16347008b49024601742ce859b060200341818117168a078c0948b4f15fe0dcc27080471d120f341a84b1f95222a8c58c4b1382263a8a580c24316012c460348394961f08dc11e8b08960f0da41fa4b058482153252ec54703ca2972572c0a1015a09a2560c24f0a992a8e11f8e6482472b040918b4d15ca2c44551800695cb048c582810304862b9416b4b0583ca2cba581c0a104d92c065748e6715e12bb67668b0a95d301a41f080d1015d048e2c68e0102452ab657a8b0c952f00ac0394123889a048c5a4824d04862ab20fcc0bb017a2a5c5774123958211345ab8123163608ec76d816300ba012c0fc8099017602f45778b2b1cce2d220fccac1089a058c081804b0bd21aec2fd8b4905b60b5c1498ae9161e07e40034123889a048a0fcce6703f22a9c5774ae983ca2ce41728b2a95832b0454c8245049e2cbc0f28b1095cb0b9459f4a8d817a02cc5464ae1962a07945834ac19532093c122844d0b1a380455643f78cd60fda556cb2b155707945874a9987d6153254bce67165507b62cd806703fa080405781a703d9048e0338e350245181e10285be84130fa42a641ed819608ba091c201161e069c0f18b008207048c0b480ab020602fc5a5809d06ea05b625684108247040c05e80bb03da2ba43038e3315d5040e0f680ab015216340818e011d962b82081c12303da2aec73d8159015602a4025816d020605a40fa8a970132179c36686050c4e198476582090b1a380458c8b51157e036408c82c5056a29845a68b490a3a0e241c3800f060e0c2423985a715ca07da104c11701b22afa081c1ed1576040c2fb80a9015607d4048823b041238cc58b41038bee07b41048a9702da048c55d8e7b02b2012c04c8a991c66024409181ed157639ec0ac804b0132179c366866102da16345558e010206003406c83891581040e575812303da2aec73d8159009602642f486bb0bf6040a555c1ed15762c5a54cc5e70d9a19843028e7b02b2163454c8117001a2c645a88e0107122d2254cc09d014616340948b1916a22bb4700812b025a2d245548a910a3a00f41c38397010d17be2f7809882db05b40b48b0483f32b142268ac083eb07d411d8ecb16a107d655d8b1882db048c0f68abb1cf605640258b03152e05b45568091047602642f285e90d961aec30a85fb03ea07e45628a9915e507e60f68abb1606048c0b68aad012208ec54b8e7b02b216342268e0115de2b040868e4883eb048c0f68abb1cf62a5c0ac804b160605b45568091047602642f386cd0c4e1634094811503f20454094812303da2aec73d8209152e05640258b0302da2ab4048823b0132179c36686270b1a11347008aef025604b45558a931d1207d47264aad83da02ac0548eca952f02ac054858d0a9a3b6c5ae86b883f32bcc700812b025a2d545568a970a3a393410181f8960b16345a68e01089a2d22581cde5089a2c7a57ecb1904762d4254cc10d02fa2a64486410382062af20fac203024607b455d8e7b03ea07e40cf8b050a3a2d7a57dc42d0889040e025810d02052be604e8af7815209a2572c5331bb52b860f68abb02462b460f48ad115c10e2628e838895c70a4c0ec4adf81222d42565c49d15bd2a8e7198b3e89f31754337420983da0824594800709f22cc2104c0ab0152153409181ed157639ec0ac804b000e2a2456b8a6116a22c645a68aa3157e026406c85e71d821b3428e844d0c0a189c3308119022e0e1c1c482b5056611cc2d3800f06120c1c10481f6956b0cd427542098412376a558c10d0b052a9e086890c951f179404c4a8995c62c6252ec4f71661245e5a8823d16191ae67008b548bfb078c57d42d5959a079456941ed83da02a40518ab705aa2ae410081a703c62ad216ac1ed015602a448b81ed156e08e45628e5105aa048c558805d14ba0564054804b0b1a3a4c560844d0a3a25ec2d382b3056a2afc7458ab3017602642f386cd0c0a189c33081f7070e0e24299800d060e0c246ed812f022d0b5605480a3033a068c1008ab883db0b540f686b915da079459b8b2905de17f2542c51d16311ae605481ed05aa3a2c04e80a903ca2bac7428ae88bfb0274054826d165116ee07b84308a031b4c35c856085ab07b457280a91d162c320f6c1ed15960b5428085fd052616ec58545fd8a0207b456582d51622395c74b8e7102462b3408680bb02b202ac054804b121a160c2fe812d0d5e2a242f58e6501322c1c11d8b128a032b2c0f682d502de02ac0548b091cea153474e42d58176048c0ac80ab0146012c2c68501150a0b5430c861b0d761abc2de85fb0bd62a3c0f281d1039e2b4c597805d01b2026400883db06023aba547c10d02b2012c001810285ab2a14280810d017605640c18a8f0bfa1abc2f580bb0246056402581e503a22b4c597805d093a026459682d51d5a2cca547c159021a2a14091804b03ca2b4c06c8102950b140414985bb167e2a140f18afc950b048c56a805d021a02ec0ac804b154e2c5c717823901320f6c7498b388a03048c0f2850115a6) (ReplayFast.packedGroup 6 0x1e091800f0206093416d829d0c722b74003400f8246040c2c6800f00d207b40938023072a02b408c400f8246040c2c681ed00ca049c0108b4103da040c2c18123001e07a40f88091073a07d43328e6b0b7e07e428e8207152507e62c18ae083eb001c00781e91d1e14744dd41f18246040c128811985ae0b6c74582dd052616340328103024e034c72f8129000e0464558816515e50466559815f1589001e091811903ea07c40fc83e5000d07e6091811903ea07c4081824d05b60a4c16b82dd157601a42c68e6703f2397c09385a7060e04a406983e9061208ec04841f98206046409181f50bfa07c20fac123020602ec05f85e716020b520f8c11900d2040c2c6858303da049c0118395015a0f4c1f482b30bc90466091800f03d2040c2c681f51576093416b82db05ba0a4c08c82b503f2179c0328e5f024e0b5409480d31cce173c184851d0121046609181f5049a2aec08c81f1000e0e6c09141f18b1a0e240328103024e034c72f812902460b6c14982d705ba003c0f48e670aaa0c240f887e887132a641c44119824607d4081824d05b60a7416b804b0b1a166430280651cbe049c73c80d30b4e0bfc0c580af07a617a404c805f00c204622f4c1230206093416d829d0526012c2f486bb0bf6189c54f81008c4f048c081824d1cd9169e2c680650206049c06980211cbe04a4091824d05b60a4c16b82dd1576012c73383070aaa0c2405083d300be398404c85a71565181609181f5020617f612682db053a003c56a41f5824615940fa85e705aa1bd43138eb28bcf02f405d8123001e393c56441f58246040c2c685650bce08c416b82db05ba0a4c2fe80651cbe049c74582a30252008406982e5040207d418445fd8246040c11882d7001e2b3411a8ec915a5179e2f38123001e07a42fe8541012117f62f383d31d52048a2f3c00f03d2160c09181ed0bca0924128839d01222b8428e8aaa8bcb16340328103024e034c0108e5f0252048c02582d705b63a2c10082dd05261554184805f013217942f486cb0d7618542fd817d02022aca0f6c1ed0b07048c0818565165d048e2c68ed5001e2afc56b858d00ca040c09380dd1552042c069802102460b540f480610b062c3455d8b191512147456f824f0bce17f40b28b4c8bfb012c2d380988bcf0f4c56045a7809617a435d85fb15c604022c1c12315e90f961f48ac0873b2cac58a851d16650b5608180bb017a2c9454641ed801e0b52091c00f03d216340f68adf1dae048c11f8b18860f16742c683068713003c568430995722ac457341ed801e040c2ce858d048a2b5c0328e5f024e03741f581ec860f019472f812701ba07b60f680ae856b003c08180bb016602fc5788a950cca2b6a0f6c0c9019a055a091c00f0206163456b8b1900a701940294119801e040c2c68ad91636014e5a18126801f040c2c68123001e02c405e80bf03da0c1c5468b2d00c639640fc830901220f8c08c8b150a3a014c15a89dc86130944550430783da003c05d838883db0c1c0f68adf0246003c05980bf16962a4472c8b490a3a163402989dd06ee2d3a183c00f017a2ca400780b3163d0ad61bb8b3083db07b41f28e5b001e02f459441ed801e02fc5a54119849207b2007c00f0612046400382b503ca2bb215ac00f061204640038a8116120ad458a82490bf90ad62c68e011656048c15a41198612048c08c8abb0b1a2b7c58c8e01060d0c26184839b87d63aa2184c30907d62b02184c3eb001e2974586430796920ad628e8a408567245c5878a8083eb23e411c8b0882332ab4007c12302061634007824103ea0f4c08c854d1db62b7c5ac80d1015e15043c741f5856a07d400782411576048c02e81130206012c2ce858d0566399c16b82db05ba0a4c183854d01220c2411d80990bd21aec2fd839b01a22ba405780630f1e054c28e870515de04b4549430982062c745738ab901a2043406c80af0b06018c0968a8a860f01740258307061208ec04c85e90d7617ec1f1839b80962bc45538ac2856707d400782410246040c57f854d16962b7c0688ae9056602ba184c3eb07c62d6a183c3e3163907d60fa82b59626399c59c41f583ea003c081824105b60a4c7198e67056a2aec183860483eb07d45a642b3950a2d220fac05d00960ad4007824103ea02642f386cd0cc22aec091858d0612298458c8adf1c020acc5a44309856a2c1400742b5801e090455d8103056a399c16d8e3316260a4c1f58091060f01740258b17047602642f486bb0bf62af4486810d15d50ad659c800f15760fac57e812300ba012c2c680990bce1b343308a6116322b7c7008b49169a0ace28e8b2112f60e1c1838309056a0acc2d3839b073a376a59cc1631699003e0818565001e2cbe12182d705b6189e17282a28c0b153456f43898206090c16b82e51cce2baa007c58d001e0f4c72d8e011d7d003e5a6800f169603445308b0d02460174081804b0b1a058c5978e5b122e2b7c04c85e70d9a181431386611c022d2454280af047e2c640d1851d071225ec0fb8387001a0c1c18482b50566169c299811708e6376a542c58d00ce2a143c74b2f801e2bfe1f18b4a95471b3433046b980ce08fc057439380d20e4a007c3ed02460174025858d001e04645a68b0d02c638045a48e5b122e2b7c04c85e70d9a18143308aff164104662c683d707aa)) (q (ReplayFast.packedGroup 6 0x454736c90d0571399629687449cc710441e64451891e1142730c06900ca116a72fc0a5013609a2584c4151612171a597cb2f0841396e2b5858098ab31540998c049cb304ac0968be49caf091c0d681da9ca3090471e4e4f8a5a07bc3308e99056d06d60d981b50ad129ee1858a7a9c9b033417782649c970e44588847b08b138e61cc83a5187538d60b480ae9c670f8c2074e0582d23812718cdd70afd38be1cf839917cd38660d484c69c2300ac1cf80709c0f11341c14e0584860b626fdc0bf07aa37026f2c067049202ba6edc24d03b1370e0708e369b8301347184cdd808e009a658c4c30ad130b6131853900f608aa59fc3e7167d0b460b5824905a12d7e2198439069d2d76111826f81920222133c26f013e099a112c22502920a3a5adcdc91b9a16b25acc4890106055a5abc24305b52d566e585a896a321641648950969f12dc26746458c8a1a5a5a6c4a10dcb1a4c3724b4b8cee1b825a4c5b10b492d1623f8ad69687037408f4b4185820aea59fc31106c90d5e5978426869b0d3400c83569673032c0444b3380820ed4186834e9663159c2754b2f8cf2199a2d7c5af0b492cb6247846109412b8e2948ae2965719d434c84cd0aba1082594c1c5051d2c961a28430964318e43528522963f1afc3124b1d868a13aa58dc5c716333b4c3124b15961a108a589c5b3031e0bea587c4c1004d114e2478452961b19e4363857e961319dc2114b0784920b5a582c6bf0afd2c0676984230ab215fa07ac0f508612bfe26084bf004d2b862368ae095fb1a343304af587da127a579c4230842039418b815707a205bc1f684a295e33b1c170418d831a061c0574aef81ee0a3a576c5270b492b9e0d381fa95c7018402f8ada95c3017402d82c902ea04f256dc4b90a452b5e2d985a4857f09cc15f4ad584923af2569c063018e02ba03cc48900f202bc031815295a311ec22d4a6382fa298c0374acd8082021a564c39316220c340cd4ac5959205845624ac9991a059466e4ac582c632c205ec0bf016602f46164ac38b6e176a560c13300dd2afe2418156957b14e41e74ab981c2047a55bc47708ad2ace06e81670282047a558c1cb04f60a32556c0b9006e0e940394aab88ae3972554c269015a103a54cc0cd153239da553c16903312a7e068826889fb13f42b44a9985de03347398149007a088c10f808714ce12145464a9780c6055254ac4870b4909ae121826a95270c4c2b44a9184860b9453e4a8f861e0d3a546c2f50b492a261f18364950b05a473b4a8185e2169253fc279051529f6068826c94f70dcc1b24a7987ae197a53bc0c904d929d62708514927300ac1b483a500ae24e40384a739c320b7a538c5b71cc529be054819294db08ec7414a6b890a1692534c24304d9299e07d80df051529960bf807114c7177430b4a61861e0d4a52ec3a500e127762db8e9e937f0a0c2b449bb87c6103248bc09f013a0b5a486ce990cc123e601283508dbf06a40e543f78cbe0fda2a7c2510a9d170e74f85c3022d1b6e1f5830b06c91b6632885968daf05a40c946d5811212240a846d384a20b5a368c30b06e60d4a367c5df0bea03a2366c30b06a51b2e2cb865105c10c3e18785688d8700fc11283c501111aee067840c8d6f036408346b58b12144a08cc05b02311ace1888dfa8d6302fc58346af80b626fa356c4891c091aa602d8a9680af012c02b44d18ada1342039c05b00e501d602d807483ef017c0fb411780ba045a037c05b00dd0e16030838483ab013c0ea4107809a041a082c04d020904060268100870701841c1438780c20e1a038c05b00e1109e2b78426884b15bc21244238ade108a210c56f08411a566e18dc089a715b426944cd8ada1332267c56d099d18d636186348c031b0c30046658da61992316c6d30c59183e369860e8b7b1aec2de45f58d7617d232fc6cb151d194e365865e8ca3194c32846438ca6190a318c6530c611a4e34a86928d031a5434046798d2a19e2334c6950cd1197634a865c8c271a5430946a58d6a1ab2351c6b50d49196e35a865a8d3b1ad434e45618dbe1582346c6df0d51191636f86a28833191420c468b8c8a1aca344c6450d1919c632286708d071a2c35846738d5e1a2230dc6af0c35195636686548b2f1b6c2cb46678db2165a332c6d10b2d198636785968c731b5c2cb45c78daa165a2b0c6b70ac111d63418474883319cc20c40118b8e00422e0c5c1002116f62de80108c5f019c708462780ce381a1c7c069071d0236031808c8113018c044439180d20e42100c067040107ee03381fa83fb019c0fe41ff80ce07fa22cc58d08b1116e2c6845a88af163422b408780c6021a042c0630109022e031808a82430194090411f80ca047a092c065024911762c6845c8ab7019c2ad4605800e3a82301c00714f917f60038a788bf7001c53745eb800e29b22f4c00714cd179e0038a648bcb001c53145cf8d6a18ba2d3c3c10961160e17985a50a6a072a204c5b30811155629c822887cb16cc6e8439d8a720f1a1cdc02306c90e5625384af0b490e26322866686130ad4091824305ca0b5c04e826c860f176c16ac6cb0c050ad60038a74856701340278ab683f30334120826883eb06940e541f1800e29fa0f6c00714d507a60038a72813317ac04c4127800e29a2091c00714ed046671c80728207001c53d400f94e2) (ReplayFast.packedGroup 6 0x128c380848908fa1cdc39e84150b021082380c46900d2018c032815508b61bf60728ccb0e791bee23f846d058615ac37d8e6516351bee16186ed8ad6372435f8e590cc91466161856b0d8e199c6e48e6488ff0ce4389847f0e361bb428c86fc8a37317c629812d17c514662ba82730e360b14238856b00d2019c2bf86bf0cca1c0438c86fb0a021c9c28c851b1ac11bee0348065082a2b4439046ed8aea1d1439286ed082a1d5423e87208ddb11a4034806300ca15fc35f86c70cea1a4c3a88423084205bc07284a302aa122438c8581874a0e64619447f86723a8c3908581090e11fc37e81150dd9160675187210b021bf408a84330ddb1bf437680a301360194392819502e6330a2c0c06300ca1d3a19cceab055e1ebc2c0875d0df61c4c3a186fd0eea0b142ba83390e4a16cc576877d0e363a8c39084671cb51df616284711cf604542b587768eab01a4032841508b61c8219cc575014e026c0348063093211b475985270e021c641e783cd06721d5438d4339867210423bac6fd058a15d42b5845f0eea1c6c75184850e421c6408a87010eef165c3218eb08eeb1bf422f8755961a1bb4034806501ce108c20a845d0e411d0e38985750e8a1e14392871b08d215fc35f86c70cea1a4c3a8816f05ce128c3aa846900d2018c032815508b61d0a3aac06900c6122423e87190e42105471c84208ea3018c0328153029e11f43a1c0e519961c82380c52b0e4d1bee37d87008e6315c472d470780c6019c29b8e848df70bbc172806300ce1c1c37d85371db91bee17282ef0e0e018c03387a105121bec116470780c601940a78c550e191bee177806300ca149c2d1853902a61df43d4870d09720b1423986fb0e0e1a7426683230f123a8c3c88115159d1c1e2b586388e03018c033822b044e149c2d185390a6e06dc2b58c8d0e02155c2ba87370e861bfc26782c508e61a6a380c57f0d7e1a643988e930eea1c0438347318e121ddc380c2c517411bc62d1822a8b030abc3d78eab0b021cc437887450eaa37243c286bf0e021d423c2c06300ca1d4e243874f81ee05523a2c06300ca1e52380c6750aea01a403180651b9211a436386930e021d4c20a85cb084203940a7815502de0b9c24484a31c721d3a380c47d1cc11bc63a2856b0e020b2c378875508da2a1a3a2c52d0ead1bc6380857500d21e1475087510de22adc3a946f18b661d142d284810e9e01b403480630de21d5c073838117d11e162d985751d4611fc3a985a50e8b119c16585271cb51c0e34185ec8dd3315c0968bda8b030abc3d787850dd21d1403380a5003a0764051809b00c61e3c1448ba505de0b9c0ca8b8908ee12042c08703176201b460f8b6903ca30625d8c06900ce35a43824ba5981a1bfc384827308be15ac727478f8f1e029400e81d900ce3454615806705ca34823c7c0a5003a0764101809b00ce1e3c5d281e704d234e23c7c06703c631441728bb08e8b0294101809b04d21ba42d082af0f5e1e1405280a318023a5a2c0c45f058615ac3a2878f0aea11ec3bb85330b0130060f780a3013630043c7847703293006051809b00c601946008cc505121c2437b819508fe12043c3877701ce01b45eb46e9855e1ebc7558c150dd12e26052801d03b2019c0328ccd19a207945c44c158f0a3052628c1e303c22eb2615cd1f03ca2e6a60acc1505ce0bbc052801d03b230aa60fc06300ce307c0988c6a9857019c6ae8d3d03ca2ec260ac2e705de0b0c101806303de30ac60a87450e1215d46284c2b841608146154c5185e616942938013003a160c3bb8ba188e6396a374c2af0f5e1e1475786e917420b0c1018e590e1a303408a8ea11d461e3439e846d1d652e860f78ba08e071c0c08a8770974339843c746e980ca1ba40f78ba11802331414486f70e121e5c0b98c891896042c5c346e9814a080c04d806300ce01945ff8c8b0dd23324107826919a11ba6033806519820a246068c5102121ba2600c06300ca082c1028c00982b30541038d269d6715d472d4eaf8b66080c05280a3013609a474bc2db05f930360338e97181a04b40988c5a981b3a5c031806717be04ac6064eab814a028c16d81229743080c72f478f8f1e1c223c2c06300ca1e143cac483031e054a3c2c0a5003a076416180a70146018c0328eab0ede122403c8155191a0bbc17382f301ca03dc09185a50a4e14d43c28b0117421e523c2c0a5003a07643c28ba183762e82580c46916013aae161856b0a663aac58d4b018ad6199c2e3867916013ab62b58739150f2a1c6e34eab80c6019422f846f08d6055407b87828edf0b0c2b5806300ca1cdc3b98dc71da634642e3845f08d2055407b876e9a3314b43bb4ba19a322e840f28d269d4701a4032847908b53a8600d801301f535a60f783811ad1332e20a8422998b018c033806517f633241038cca991b018c032828902a92e362d18152959f0b941778c8d198a04345c6490d80ce019415e8acf12193a7631c869d09993a6e0dd8b4e9d2f018c033806517fe33040998c509d1f08ac0528e8e9d2712e42674e8f813609b2742c1c504592bf657e85209c9f0b0c727478f822a1e3a73dc0690e422adc3924e778ace0a3a72cc7a90a5a1cb262ac06300ca30466088c5498c315d473b4c119cb231840988c108b9317243704c5598aa331273bc2970afe39d62e686c89ce3)))) (q (q (ReplayFast.packedGroup 6 0x19e42134e7b96562c7a738c315098d39b61f083909cd301ac1174e6586220f9c1c84e498d36133a690c09f0142348271cc17502e2206243fc11510fd386e58883e107a1315662a88708f8305d43e04dc780462c426b0c17115e103d6242834701e935760108023040202b45884d3d815202ac6904d398226054a56dc52915b5349e2bc85aa95e7122435f86c70cea1a4c5794d258cf21a7a690c201004a2c42377c33b0ddd347e06784109a3314fc4f34d158a7e292a669c53f1455113e20a844e999b123c36e43f7818a0fda665c0e70b952c365868426999302a40cc441388261892292c4bb0a7e1492662c33b09d5330602383d0867b0cf41e84af195e23722654c349038e13aa646c167015d322e25c8c898ae23762636c23f04d931ae734822e98ab05cc3f7472f89061cba5adc57916b5299605a8a6482770b1409d47258a521c9252ec0b914b92b060198ac088a711842294a85818e2a1249cc0b912711abe01586ae853706bc14d4c15808e3052592c03316491e2e244878a8d5302cc3544ad980ba16340308e0115b1314e2c68e5d02d6048a628c391061a10c2625c18f0e352d3e0dd8531169d311e12081de85370a6c0ee4c2b834a0772045c0cb01151ce60d1873896a32d4416082c510d530866ce8da30a3a359260fcc1f14a614bc5074c1f8a5614a45044c199012119c3dc4c15843213840d381ca981b02e41ec81188277119c09d4c018ad20c3c3d4c4c5004d18be2b887a887d713dc1f54549835a18ba2a3c547015a15225d8c0410109064e0ca8ad703252e9629784cc974314bc6ec4b8988c610542104a65806629925c3cba9176e07845d14b6582ba2d92531c0b514c52dce17282d896e311342e14b65818237025b1c5351bb912ae1d4840e894b12ac25285a496ab3b1c31244b189621042592c133016a01c2183c039060d29960998a6496131114576c48508612b4611a8239175917fe24b86890bfd2b3e5ee8a8783ca2f82486c1ef1b7d1b7636e86248c0f181c00747ab88c6332a3d4c57f16aa1af23d2c2890f251e6e25c8529099d1e5625e84e68f27145428984bd09d51e4625b84cc8f1f121459245a98ae216a23c5c53901060f423c4c1611c911e1e3c18b7316c204b45b847838f062d940988b868f0704cc0958b62881b14c420640ff86d2042c65440fd81fe03f42dc42ad855a08323c0c5370b49041e0ea8aaf020d1dfe16f877d8ca21b9a3bac10d021e311a3a7c74f17311dbe23e85a48ebb07940f18d248eab14dc0e28b3105151d4e0f18bce8e87058470d43078172058c098844d14ba0c1c3a147519bea0d921f5c3eb06c91d3e67b81e519e11d2e05580a103311d26186838e8e87035c09881168e8338b40ec46b782c21ada2f6c04d02ca17b239ec3150ad11ce611c81d48e07051c5a1462b88f60e2c22b45c382c2036409581090b850976030851d034609740fbc1f70c561a2c2a2425d84ba1c0c2a2473782f61cd657886248e5f054c55f80dd1c6d06360c6871a8e4f076c00e80ae8e4b0c84390c4b909991c6e24184b2812302441288548883f157420f84d08ddf12f4377471984fa03c4147444f88c2123c22747138a72020c115470f86620d0c013470d8a620b1c0dd825b042d1c26020808c8e031c1c03c46ed80f21c1c37683390e011c16287820c8e03083421e850e8dff14fc27846ed80f21bb4383850c8df734ec6a4851d1aa11bb6052801d03b20ce43a487a50703074c6a7420d8b62162a03cc75d041a10ec03c87ae841b01e41c08339041a09cc37686fb1d461e4c397806300ca1bfc3a9870e8dff1dfc031806500da045460146fb8f361eac751879308c21cbc29681ef090a3a8c3c982c300c6019448681150e9e1c3a376c07907021cbc3cd820d0dda1e2a377c50709c91bb63d584a388d215bc376447f89ce159c145440d8376134a1c0c5b106720294051809b05b609a417c420d80f20ce43a5820d07021cf42d88339014a028c04d8e6108fa0b6c0ca82fa8703018c03283810dfe1d4c1c086ff0e261ce43a080a70136007c009843d0e6a11fc2448737081a0d3c1f8831d1b2d11fe2b784611cca0b0c031806502aa039458443818e82028c04d801b002601940948115086e1ce4377819501f605cc0738c4a841b01e421d874a80f31d24755833908fe01e41c084a31d461c3437d820d168a1e32106c56b00c6019c0328467022a09cc1618cd31806083473646fb88fe01e419c83810e1a09cc161856b0a4e1bec2338e708df701e42518ea308661e322c0c26905fd128e23f807906720e0438684a30b021e22376c2731c9d16060f7852d04e60b0c031801b0026019c238890d184204c407d8c6c89471e1c23f807906720e0438682c308e21bb21c0c7850e8a01a403384a3091211f43b9878d0f2e07bc1c08d608a3319e421044a38e8a1e0c3a0857500c601940aa80e51cc2172c3c6407988fe0ce437d858100f23a8c161856b0f0a1c142308dc70d7e1994296870880f30ce42c0870d00f2117c23484611cc21e0203cc07902de0b0c2b5806900c6146434984a307da372435f86650a4e14cc68c86fd89120f3203cc4990586029c05280a300c601940a7807901ca1dbc2998b011d591606161856b1cca1bfc3c2873908d2199c33c869308d2018c032858102de054c0a7847d0df91606234806900c6) (q (ReplayFast.packedGroup 6 0x311608f8b7f802a3f6a5bccc4516fe2de25ffc05f00ba2ffa7edc02306a13f66096803500e13f5e25e850509cd091e0d6824703b13f560fa8fd384f20aa4021828c9fa309145818de89f9f0dec35a449f87be0f6424f4299809a013c14c4fcd88e2396a724c56d1cb6155c7244fcb81ee38927e4c2c905c11a1e24b81171cde1a1a371c6a30dc53f1e1548e249f8b0b143324b1b8ad60b142398b1a9f870aa453f4e178b1a385a7e0c56b08e60b2458d4f79808e3de22e4c5790b9238727dfc167023d3ef671681dc9f7705947ba42ed85da1692622c10f021a31127dcc47908b13ede23586649d4f02ec0be8ea700ad3ed6085810917313ece2b382a29f6309cc14a4faf82123eba7c1c47d1f053d060418f408a3f14a428f4f198a523c62625c5b3189532a629c8ca88e4314a43904b1d8a6a2c72560c0b515812a161738a849f2b11dc22c4f8188fa3e0273fc5371f2903f602680fc8e87013473f43cb82b61d0a1e4c3cb0b460f227d7c15d1ee93eb61b4803100ad1e2602e87889d8f15b476346e5893e1b942d64fab8ada1992130c26304c202ba7d4c4650b8d382e0228e0b01f53e9e022834e8c23119c20a80e70846184409d4fa594b614ac5094fa3845e08b413082009f43123c70e4f9f808201140a74efb80ca018c77d4f9d80c601a41e74f3d80ca018c04d80a31e793e6e25f833709c92dfe087810916fd3e662b382a0957f063c55f4f97882a10927acc34b1eb13e5626081bf09cd332604f8cc89f27059c71b4f919a8a3d8e0f18bb88cef07247b1444f8cee113a2f2c279196108460f782108b7f07a42df85e49f1f07ac08982ba9f1b0cdc2184f8b8a6614b44b3419982d2245c0cc4efb8136028c77d4f7980d23de27c4c58d1ec93e1e0f481230c0f181c2f54f85819a06627c1c0ef023a05527c0c11d08b1188e2d2862302a509ae48b826a8b7f394c2df8207001d297601b8a5c9eff05ac71b4f7d82a6055c7bdce7902453de618680269eef379c25f830d09d53dd606a8e9e9ee7092410046079ca6181a782c2c71e09112e31d850108960ae27b8c24d03b53dbe1608eb09edb09e42b44f6b871a0f1a7b4c47d1e7e11641c8811d1be93d9e08d84589ec7377c7ae8f629ecb3d542b44f6381de0a325dac30b1eb92e7e0bd86c08ebb2ed45cf875d1a2d3d862738567097e13041478f5f81de009a7aec27b04fa009a7acc3371eb13d5613f8f5c976b3d545da4f5d8502009a7adcd85179207946a9425d847a09727acc0f71eaf1c64147827b004d3d560f381e1174d3d4e1608af09ea303dc1484f4f850215a27a6cbc31afe3d2e0f28d4e9e930a44147827905613d1e0e2822e9e8b020c37e4bb59a7e1d745da414d829a1692370c6350dc13d0e06f85689e83122455e4f3f88fa115a79ec199029d383613981d31c193cee2418ad68d370c8434d4f3983d60dfc2914f37813e027416c451f8972147a73dc3231cf53cd650c846513ed3cce2b88ebc9e6314ec2d24f2f85620a2a796c2af05f5101e190840c87ff101c1ff80ae9e5712ec2904f2986ba1112793c5690f53130c3d44f259dc2009a791c33308613c8602383511e3f00940e54ebd897214a475e4f1388620c5c2694dd78a52375a749cf1305bd297e52f83f48ca7194c2ed4dd78afe375c7494f1b8d3219d47498f1b08453c761918321139919ce04c8673092d3b2e1638eca8cc7198c1c14b4d969a16b278dc0e51d193bae775852d0a52241a78cc4b90a411a6e34d87209e2f11a42308a189e2b11a42308a1689e3074c2784f138c9218b410848ef8c02192a44ac89511dd3c461918b891a4b34942694b2f858e05ec59785969e1f0aac712467f81e6072414746778cfe19dc5c44f0d87e2275a50ac34309d118a62378a0484eb167c17f419f833e16f4314827493f312f427449ed93f227b24f7c017004a0d3a4f6c9ef08d611844f649ef93de119450a4f0b897a15a2228c41508a13c2677c86649e0f28b429688f6947311a42318a389e0b096c16f4f0388d2118c4d34e6380c601a404d80a71cc53c0623484269dff118450d45bb890e16ea77ec16902a12a5e0328a969bf701846fd4efb8332054a70dce1b079d17ce11f81fa81d703ac2f9817e9ddf3bbc295852d11e53be6520852d11f53bde52d852d121d3bd629688c48eff1dfc2d54ef3898212f43a84ef18a5a240a377c5350ddd115608984549ddf283c299890a9ddb11b4235888e9dd7294c298890a9dd300f40424ee788da11844524ee588d611844fd4ee1898a15a276fc03d1dbb03240424edb9db628e423388b29db7118423688a8940328042328a329db321b4230886e9daf01141a848ad88d622b2711c6131c453b5676a846b08da222a4cbced7132e11cc4374ed788d611b44344ed5940211cc4554ecf88f23b36023804308613b2e12d8de09d9314a471887209d8f14c43324ec386421c9428cc5190d3d3b06231846f13f53afe1918b2a9d7b06ec6ec49f988c611bc23489f89d0b3a1434f4eb588de18e2757c469109915ce25b85731bb12c3e27684e706922c3a597c6510d81281e2b78b2e920b00fc04648958a522252478c4bb0a7e147a477c8ef0a6214bc47848ef920a14cc50348958a5a14ac47748879d5e3ad4443846b11293ad6236847313dd3abe237846908e22222756c03f010d3a5e12a82289d0b) (ReplayFast.packedGroup 6 0x2f0a0fcc27905520be417d81f9053d081616482c110b5025604a8c2f182e08146144b738b3e0be20cdc40303352d866558c7302162efa567c16703292abe25f8a930616166c2754aa58a72103a541c57108620c5c7644a79866e0d2c2178f56947309f40778b28944714dc27542b783de09cc16182b68dab1b540a746b7838603e4147460b804e0ccc7fc438594723bfc51142d18a723d1210cc2511c6900161eb80b9073e113408b860b0c120e242f08383000a01c204ac0951abe082c6944095841e081c691400b8b42055a004c0c314f1000e0018b6100122f7411a823903c62f845f28bdf17b62f8c17282188013002c5f2400385a2002404a80a1013e000c5578bf117de13dc6f442d180122b3c04a8b61154a2f6c741838480132f940048bdd0017409c04a809f205a077a004cbe517aa02540588b61009607940f18be117de2f6c5f180d1019a0b945f58bd9021a0574004865f0ba2002a004cbd5012a03345ec815d16c2043402f805d05a20022005c0950162028404d8b6100162a0c7d68be7008e162453d830b05623d546004101834a3372004c09501a22fac5ea80b116c2017c0048bdf020230546fe8be70bae3eb210cc21904cd025635b80950d6e2d840f38bdb154b2f8c5528be48d6f1adc5f04ae9881e1d0c208853915ad1ade57486b704d92ba68148be4950f3f0c623454b89ee152a3c4c30b19351d0e207848108211ad60688788812b40945ee400b801602545ee8be317ca2d8414980030d6a40945b98be08d6b090c5434095a05a008c04a903706c90256005829317aa2ba406983d307ce0f8c5f68be917d60594030903917ca2f8c6e0809516c204345ec400b97aa2ba4069800b07a60f9c1f18bed17d22fac0b28061207239f2005cb6100162f84011903706ca079435a400b80162fac00d80030e8603443c4902a80172fb481c8023206e0d942778bd515d2034c541816507ae39f402e800b17ae2f74070902e8e871adc5ea8ae901a6008c00d8003150602bc05880cd16c22f64086815d02021d0c6fe805d0002175c5eb805701c20d9c6fc8bee959f2b3c5b0502f89fe15a2574cae9046200840ec902f15d32f7411c8bdf046200841004acb82be2b2a557c3d907ba2fac5748be895430fd41cb8e03088e125a3c4c24515411ad68168bdc80072d840018367206a2fac81c903117ba02ac1b48be717de29ec27b8bed17e22f548198aaf047a1e2435a4003a06a2fac0018e8387ae2fb2001cb610006017435acbd702d62f92001cbef00062fc427b8be306f21ad2001d03517d640e48188bdd009e0564557823d1d06175402b80031b822f5281cc0bf16c140de1bc8beea06b2d848188bdd17ca2f8c5488a86a0670f7c1ed8bf117d20c441f54e1f8582387a818c0a9205a077c817cbe3053a2f92816c4fb17dd2abe557810d17a92abe5ec816917c90e165f580d103ce2f82083c3d506060e12005c0090016041a35bc24317c907560ea8aaf0d6d40ae5f883df17d909761ee825c95970f5c5654cdd861e3372814c2e517c507de11d81f6a04f0a745f142d185262f7c1688bd6a04b07945b04f678a6e1e4a64dc37307d501de03b815698070a2c7128bf7808603ea28dcc030a350ec61d88a8097e72fcc105820517ed2fce5f98207193538be23e8f669ad312241e34c7f9c5e31fa641cd6919060e8c5f54d69874a0e645f44c0d874a3032696c1611bfa3a7a35dcd2d1a9e078c5e144a989521aea637cc2f1ad22dba634cc6f16fa0794634502383b60a9a386c2c90582215209ac1350e192d2e5a58b889c2b005c012835293e711c423989f28ee714d43b94cbd882a039c211478d9b9238546df4773890a0d147ce47718f1a1dcc23087708f1b1194235878c98cb165c3288dce98af082c1038c64989b14e46ee4c0b99f204346534c09821631c2374c6e918992eb66048cbd0262315a5cec0a501460b5a5b5c5351cc60cec7ce4b698262302a5b3cb69173a2d9c1028b6a973b081c1058b9c973710b41a94b6996d22e6c1078bac961f14d45875021967e2a241e6501f8a6a1392435c99f08da21aa76cced908da119c4d3485d88d611cc42e501d845a3b9e0648086946b3b9c45784671469406e165846d0cc91a9e19187208833173435340118832004280cc3bd1599405e05f8faca02b140c1ae851489e315ec2784e97858236fc16f81eb1d2d404e1608de0835f093472181d9035e0a2a808c1bb0f35403e126874084230b0c108500d96562c1247cc01711f1402e01e808ca0132b1c3ed900784f60a2a802c267200714dc0e287949ceb14dc2734d418aea346c73a86249a37074c7d84b87970e346c0f281e31a51346e68d81e71a8140062cd82291f0d060624e81808b53123c2d44fff826600cc05a806f0a662c92075c0d502ba03aa7fbc03f167138c671887249fe309cc15b4c039fee3fc46014ffd8a6a13b27fdc0dd08b13fe624384309fef04cc6014bfd826604ac5fe4ff58496080270fce1f1b7d1df6693877d0d813fce2b784710cc9313e5ee8c4f025a3162601cc0f0256300a7f8c13119853fbe0998131198d35a60f28c1c805f00bc02b48819ad222027f6ce2d03b53fae00f8350806b00ac01a8ba29fd3036474f4fe781b2045a7f2c1b503f53f8e0da82009fc306d43134fdf813e103a7eec02b00ad3f6e04e80ab081d))) (q (q (ReplayFast.packedGroup 6 0xb1443344758a5e14a44e543cb81563f6c0c642d587ae0fd2097c08308f61afc57986991656157418b8457099e1e2c1c581b7208a08ba08bc2731d6231841e582e101b204bc08b82d508e9281e50385591cb5155e29c8b488a3311bc1918e290aae156428c8ba4960b2c54582445581063d040aa837f08a94156138828a842308443cd4f0d8a72020c116421184221a824e9cf0d13a536b605a815d0e392c7e58a8b1e99bf36bc6d6844d19bd414e29789e28117022c2594f939f26055a7afc0f31ebd31b60668c6c83af075c281447f838a14dc23f50518a6a1022827c52f1f513a1e2d98e86a09b14545c34b7b972e2f0424e8bbe860f2dec5c58b6d17762ef41838bc0a09715e45a6504985d21692823c479086140e63a7813318dd112629b8a94802311240084fff81063f8629c822e9c5314bc7144f1b82be05fa702c5291e3537362338fc49b6711b472d4ab1808e2ac26d5c2492049369e05682da9af3230416588449adb36ac6d3851d1ad932361cf86a88dd32aec11346318c621ba2640cd0d19be04ac6404bfb8a3a35e25d6c065191918c65d6813302562fea108c631042136c61ec83df07ba36ca6bdc353069e14d43ca4c0780b601846034c019802343a65dc25b121d32de2b6856f144d323e22e848a97f332d465c8bf9191e312465d8307196d35be29c819a87f70f641fd4d6387862b32604cc091771345668a8a4c8a931524729829e940b40e4448846d14090fa61f48390995705ac55c4ca3813a02ac2084c979b9237346934c739b6235bc28e8dac967b057c0b28c96967701340278ca290a70b2c46543f787b20fda05bc0b71af638944298290816f02dc7338d8e816f31cc6558cff167a389414880b7186a3a246bd8853a0922efa05bc15d0212035459d8033026602d4074871d0bea0b742ef861900de01c47ff817f0406214c23580b71bc12cf66c78e05051a09f41488e55167a358a72ac14f02ae11f47bf4d639c4a0b4a59ecb3d1caa0a3413e803f00c6358c17f859f0b4216c40a88f7f1eba3f840e28da10a2a0d6c2864fe1807e2ac40448335071a35a272ac21f1ca92cf659e809f019235ec5df8e250e8207946a54f6b865a3daa702cbbf052238946b190471a9607946c78e051af5358e5df82911c4a363c1758d7b03ca390c6a540b781aa02dc0198b3d01d217d42ef806f040e358c7f08d8ea09307946a590479c86363a822c0d10821410e2b385029fd70f345d883c69c4707ac15d4a7394e6383209dce23027536fe0098fea95e3141c3ca45c3945a14ac4fb411981720462246c2731b922bc463086bf0d9204240af80d51f5e18ec3288e811b7e3ac416f861900be08cc09585c301822d94246817e8da3011c27086d0a083017422683db0ce540fe1ee8e7c82330e7c1ea8118a07b13cc53d503b81c61ea24b1c96308da215a81cc46b08e622c281bc0b500e540d61368226a06705ec6e74c6382ea373a437cc631f6a325a435c86b08e211a44375031928a14a44a3502d937214a44de4c71904614a4413481b98e233e40848ca68f831f044d888af02e2206a815c9351a8228aa814c3df03ed409e7ca8fbf096540962b28fe2a03303840924b158a5e2c5265ec46319791bfe2bb86fea01b05ec5aa4ff5871a115a108c52d04213f6605a8fd89f5b00847d641078732041a70bc5391c2d3c8e2428f228b7f39ac2df4fdd81663f727f4c47908ad2fc60a48bf097ff016c5ff4fd3819640621bbc3770a293eb600a8f689e2314bc788425d809e09727b5c47b1ed53bce2c685689dc312fc779445188c6114213fc27f1dc117fe2ff8f749d1b0dbc4dd4e21808638826f2c1611fd112ae1f084aa95cf05ac6f2424b84962b9a126c24d03bd1fc674684d28f831f040b9817b10e51f063e087f09c5311ac191900c8827104c7144b5596aa373a1dcc3b915013d161bc83ea9e5b069c7fa46e5891e1b92284c50904193cae688858919fd3c9613885009d7f05c46e74b1588de3afa278c0e7162912de25b84f09acf0b242e34c399ace30e41038d809a0b296429f8a5a9817302c5dc4caf9a0a32bc0868bc49ba711ec29a838d066a0f3a37fc4bb0dfd085e165806d08e6374c10b4f1d8ada15bc4ea4bf5898a08025f9c1c51e912e6e0228b9a841f083c5f98bf485430a841518eff849a3fb2741c24304d202745ab4e7799da38d6650810d174d0b660b582d89c0f0aac53f4d5f84e61402694c53f1e55348e24d8dce9a373c744eb831f13ed33ae0ae817e8d3714a434d4ca58b623cb264cc33b1ff9214e16382c310a50d5e2b78356841f01ac5f98c99041e3292672c017004203ea537c09f14dd338e010802513de2c3c1a94c9b81e603bc3d44c4787a211ec58883c8985f0f6c7034c29808600fc0aa44199a3610642784c1784f217962f28f24982b2bfc0e28a22982707147ab412181ba0482600cc13074634325f8c0c7172b00f40434b31838a29e62d18a7916620a3a4dfc9bf0b152e4e7ae81230ad12e465c88b93172a078c6754b9383ce07845c94b9199ca2e440f28ce297df008400a81ca97db0b1472d4beb95fe13a25f4c3151bcd2f9e6ac8d3703c62f4a3a9c7531aad2f967ae828e97c739dc2744be186462e921a3c34715d9285625e850714292f7e7e98fc297bb070c5edc0f3051d2f6613c82a097af05c439a4bd580aa) (ReplayFast.packedGroup 6 0x1f1a46bcf5911ae0b0c4a84f59858e0b0446547df8fbe0b2416087b48fbf1edc16287de92b31e147ac48dfa10e237c1618958a10f0b1c16088d2a103253c5828b50929f42044a782c510d1420e8418959058a21ca842c97505822692841c2c90582218a840c2c90582215a83fc32d03353fa61b08f5c927b0a1449e4ee59cca2ada500cee514012d0e7f4839101562d0c7dc49238642248a627c46d08ce11cc627441d8ad612e4764841d0ac1416e82d8934a0fb219445d8851056e21025ebc91917ae1f724a0c903149a250415b8984a0f7250423489349f9b26947e68874a0f326e45128911116d415e4d28935145a23dc829897495df1e142dd905715dd41de2c68e611e4d41d650f846d113541be5da8f269e47118423688a2927b3c8c1a34931926211a449e496d88ee12044fe434784f6257c1a38f5c92d725ac230896c943b3c5450e4eed9dda41bc2398a02a0bb063c2418abf01ba054a586c5951619115618b8454907720ec42f82cb119d20ee16182c51075255682e885f05922552831d06310ca0b0c4205063858a0b2c46a505d85820b144384819903211b43df480b901611c43df4d9b88c6366a82dca2d11ee0adc4ba50438f4e2b8c3cf426f843e09ba50ac8511176210443a890d10c927ee0e48a1493e70d6c7ae488da0c611cc4fd486190c227cc4464ec19d82226c237888e9d8311c423989f497fb41745fe484f924e11cc4274cbf997e22742368a20997f11a423888b0989f25044d9811713092ff64fb847311392da63a0904293e30ac423f495792ae0b1c16088d093ab313c5fe8b69197d268676089f108ca285a46dd05b11b522664d784691341222e44589d5112d21864f98898907b218441e82c511a1218616582c310c141ce655816b16860a32838c0f70b760a3482bc341065e3d72757c28b052203cc7ae492f9ebe0a3a492cf5f1eba0a32424c84908da11cc492484b9d5e24bc236884a911711c4237888a97ef0a2c1468bef17ed213613d905689a315742684849909211ac426506f9dda22ba836d06d124611cc425506d88e211bc4244999933211cc43848ad88e622b25facbf5045141ae29c8a6aa0b3266c82c89aca0d30cdc13d895ea0cf032c75650658b7e0bf2831c8a308ca222a4fdc46713f5418683082c1058e2352830c8e10586256a48ac8c50586245282fca4d13662504481905313094176238846f11213abe2388eaea0b70b0416388cea0a707bc3c6501f863a28227dbc7a90a053ea629b81c509d93da619a901e9e8f08b411480c91729315e72b8c569e3b3d0c07d4f19807e010c0ab4ec7868a407a762cef309823da274ec8270a5a1f5a314c629144211ac4fb462988d218a26cdc46f13fd32f629b8f46965712fc5954c5b813e2b3262bc1db048208a254fc241153d311652b852d1211304e4af8c1293a3274409146d382d61b4a5facead04552d566ef84bf1ed92cae260895e9007384c7a1406d8f7e200c03687d0963311bc72d488d88de223246dc8db058625524abc8dd0586255a579c52f1f6d276e01280190395275623989f093a7411c6228fb893a30c242df424984922fd2001c00318ae316a4e6c045051d257e07c895e92ef118c2348976938b3d7c0ab46918ae21184247869093870b0c4c5453385523f2a10bc533042d257e078802692bb096c54d491f88e2118c451491d859e02ba488c2c91fe5239e06e80fa9107274c4e1487f80fa0d42075c10901d5172e0e1802682d305a472281948a87163423b8ad6891b0b2c76341778aea2d6c64b8b55091a057c1ef854302ee172c3394847810612240a9412f825e27aa3bbce991d62044c7dc444b822a119c3bb412f924204bc4b0844b0c4a1afc35e863b1b9610cc75889e102263e847dc89de88eb16d46ee444b889611d2265c5b31d89112e097844b13c603dc243857508620c5c76489e8889704bc48e84cb0ae2121c07b8431062e3b2448f412f93d6112c09789e313ae189435f8883174a3fca3f0cb190c79112e4b0844b08fa04bc49086250d7e18ec758811308b104be0978475908e2582097c9eb089625844f189d70c4a15c416182c10b2a164c2c68b05132623a44e68c4d0a7216cc09789e0889727ac3f084751e3a24842ba896104e6189435f863b1d6221fc4eb844b13bd1f8623a87e1108f0b1444147e188ea132c2ba857f0d7e19d44ae885512be32f43f044cb92220b14423447593d6239c23a444b88961b7223ac9210aea15fc23a896113ae09cc2ba8f1d16b6277c225c57f0d7e19d45c484630896132c39844758d7e19f433a89d513b6118c20a87ab17121cc423a80e5062e115457948e793d6278c490896113be275c78e86250d7e15d416186750b2a164c59584150f560c5c6af80e50972346c35f867d11ce1156244845490ff21fc4ed44759da61afc78e84750cca27144e88fa913852bce57989e2938f06d40ff494d8ada3a72433ca931bf11a3634b868d1e311c363868867129911d68298475138d365e0ab804116b9339e08681e319cd36566cb8c319b2a0e7c1cc8c309b2b36541d28c329b2f30d46cd83a31b2d3e4e7c98154a0b3119472d43cb85062ac20c6c0a3015202ac0b58169079606341e08b8c9dfb05ac77e505799ca0a3a753c02b1d4d38a6164817105c52e9629489e895e714c447449c588c611bc4e248678582)) (q (ReplayFast.packedGroup 6 0x1c3c5114117838a0cfc60940118022251c2ba857f0d921944008811703e63c1448541f38022045c10185750afe1af43198dcb131a3ec43c68e0d1c3a325c0e79028822f26f4008c0110fba045c00881f30c4a1b243288f051189045e0f98117002221145eb885083e7004448c4117802215f415886250d7e19d408b81770e0e2fcc3aa867701ca0c5c19a81f30b22109c2e141f3838a15c449a892d161a2c6208bc0110afa0ac48188117128a189435f86ab0d3212e46448721036e0c5c438892d162a24d208bc57d1efa2262008c1f3060a00443f985750afe1afc2b587c30fae3a74488901b022d0d660b988d8860b0c140f980110d2a15d42bf86bf0c76358450a430583e6004434a857510ea3dbc48089b308663f32008c1f3002215f415883590afa0c121acc1c517e6214c3aa43058e0e07145f9875520d20a2a0f9c359060a00442ba857f0d9219442be82b103e60e04782872d06c219da1c0c2670afa10e42898d7f04b61cb44848677070200940ee41f386b20c140f980110aea15fc36486510d7e19d431d857d056214dc38381c517e61d5433b8e9701ca0c5c19a8975084e3b946cd43598aea15fc35f863b06b2256a3b3c1ef175d0d662be8011060a07cc2ba82b1134a1d9c0e287550cee2c3419a890d1dca4162182c1f300220d6418290611b650d660f98011060a15d41ac450183823cba1acc9a520c2357a182c57d05621c1c3aa86770662111214ccfff18da3c320f9c0110afa0ac40bbc5bb0f0a0cdc33b40118aea15fc769856b02ee00441ac81f318e21efc3f7880b1acd07ce4dc8e39116d00461ac81770afa0ac40f985750afe1afc34c879b036e14a46e28eb320aa00420f9c3590a5205dc4d2887508e2371439841178aea15fc36486510d7e18ec2b587c305923f043f48eb31b9a045a0bbc30510460d64182829903e612642ba857f0d7e1aac8218a250f3a415c0bb898886b310cc0f94305853215d42bf86bf0d321e6c0db857d05623d4414582710a5215d42bf86bf0d56004472d906121122c12008c5750afe1afc34c87210ad612e428083050f3600ec3558ae30d7a10740088974853326e42ba857f0d7e1a643cd81b70afa0ac47a881bb0afe1afc34c8721062e1e6c0db84b90a521aac46d887111c107ce2ba857f0d7e1a64769856b03e60a6463883590f6a1e6c3df88191acd1ed63ef8eb31bae1ed423687e286b31edc3ef87ec853315f415881f3032e0a641ac88591a060de428a43598a520d646e28cbf1d650d662ba857f0d7e1a643cd8529083615d42bf86c90ca21afc31d8dc51d66375c6278864853326e42be82b103e615d42bf86bf0d3214a43cd81b7053221ac72d869521023d24426853914ce00f42bd42998afa0ac421a889883e715f4158829903e631c41ac88230afa15d42bf86bf0d561a6435e879b1d7a06dc79782710fca42243e687c7083a3aca3f2c57517a90d663c28f5101ee16ec55881c3176a0a320f9c57d11fa11142be88fd053215d42bf86bf0d320ac463a87e50f3606dc797827103e6122477d83591d5d31d62be88fd053231d47a9505f9d5e06f44924f53948e05ec7a98988a0af0b044c44c758aea15fc35f86ab0a5242245eac6290e622c161609085160a25a247ec2b101ee3df428a8bc3195a042c63a42998fe615f4158829911333eb428a8bd4853315f415885751efa23f4775905711320a6282bc5751d7a238247ec9b90afa0ac47be85750afe1afc355908911b72694582899a8dff074c37f48cf866e3d723f2c5750afe1b2432886bf0c76236c3f288fd119e2e7c4c0502583ca35da558cf5101ee2ac42dd4dd79b921b2432886bd0c6615d47d881e105bd235e812822883e715d47648dc90d7e15ac25c8501060a1af429488d7160a10740f98eb291af372435f86ab15c615d47648dd7007612e429488d71d6600440dd88ca920311b439847378faa1cdc480505393ea11ac50f4803900603ea4c3c987160a259a7b7c52d11c136ce2ba905f20ae34b439b8e9c92b7238415b895a9abf238482f852d1a592436295899a8533236c72d41f385820b1c46440119b921af431986bf0c7615d42b582731ede1e340f98d5f0532036c00848fda0a61cdc47e47ed9b661fb23f2c7d1121a1f92844c52921113d8638385371ec12c36148875501ca0c5c5864f6189ce159c7b050899bae12e47648ff5836e0c5c4384f618cfe3d82422c2c905822112400c17110012c7658e87731fe9421e7c588d2a0e339647778b1d1feb2cac3c74e398592358262ac2d30245304e38c8c151446159c35b49af8e0e14dc7cd8e7f09da0d2c609485990b238e462a89ae9f5b15f409743fb818a0fea671c01d19c506060618180961f38c4587495992b216ea7bec78520e1075e26281d69ed305ac72e4f5988f63fd279cc0231f593b0e2ce8f7c9c6312fc7b44c0780ba301a65bc56b196d15ee117855b045910662bd84189a5b11a472d4c0384f2300a343c0d91a590fde11b83f682c7058c3434ce3802e338a004c15f001100160b180048303057c0c04b318e0e2cc260ac707182919de33b8eae90e33c3479c8f4090b321c43df817b1155214e0228a668ab315f42648559025d20d641a82c510a520d642c82c3106920fe41f82cb0586218a4a8c2c5105920fe46982c5107d15662ca8e310ab23b0a3e3c2c70582) (ReplayFast.packedGroup 6 0x93c62e81e518b1093e5bc810d03ca310a107c7bd0f8a1a443dd408b971e2f345b88b848007093c2ac800320a22c7442681231ee64002001c559049e0aa4001808b08660a3c5f1884d0aca159c13e88d703fe1c24699816f05ce3efc7ca8bc9012a184402a87d681171564001824f055210cc4268e0b13f235ca001c559049e0ce41578433109a144c25e87d1051e159446b81ff00060b9c0c8818909ee13ec1b189d280071f441278559055e144c14785650866213425e88d703fe09c42d9833905520bf461f8cab1fd2022c3848003124227ac5c887fd18c204343e5820e8007000c3eb8055041f2e445bc820f0f0604244218c611059083e5ba81e116ed000e5b3820f000618c43e1400382160434001408b89d601242d1808a8fa31564157824f0a2612f421982851c1613ac2cd85688f972d9c68c820e8c23239447188c70f9618444184559849e16cc15782a90a2a07c456284091ba2149c219884d025e07fc69982e7095a2f2453c8d0d078a025402a87cd0faa1f643d887d108e215645034a7986d229e2699c5b31a852b16157851503e2093c2d98499055210cc426834d1a660a3c13e812f1a860b9c25684a71f7e2b148138e03170e1d0468682311a6a0da45db8b8f179a2e145e880c5009a4102699c24f08662134157851503e216cc1548d4317e2129c56b853b0dd22e1a686cbcb1a66079c6c349d384a602ba127c2af049e274c58e844493a7093c19c82af13a62f5e147893d0889274e157844513a6166438c80f9050a0ce479382af0a2a0aa47de8b869727008c1a949d3855e11141428339055e0aa438c80f913a60b9c58c8b9293a703e438c828506720abc17e851503e23c9c6de424f85520abc6868339088a1edc097828f04f637142cf85a10862102c28a8b87048e076411480a9049e1c244e98e01012a22544348d35100e243c02a851d17ad34d65e78a799a6a079c6c447b794f21eda6e2cd0d051e0aa413d8d9b055e41323bacbcf0eea3442686c339055e0aa41428dc51a1a0b9c58c844515f61c6407c8dcd1ace144c3c9859b1e4d373638c8b93a09a077c0918f268f530d843d48b929b8b0a1419c82af0552167c2cc844515f61c6407c87931e4e2e1c71581dc9a1b0aa417e8dcd055e111407c871905fa0a1419c8dc4996b34345e5810d196937367238b949b8b16fc79385131b7b3bfc5c34db789122d641798dec9b6713a45f184c1097e3d7a6d3c3e30821368624384890699366e61f8b1903b136667da8b849b03048c73589d59c8e3ab2318c63103c627526b9c1dd170d359e5f180f917d5085e0dd82169ac332e41b48cb49abf34c46a981e31791350e61f8b869a3304345c84807900e207267dd009201e0be266bce3f1ca20be2654ce891d6d328e5548c4e96e72dcc17f8bf11b56089a64bcd1913d1272e7ae89ca991f14547a6480787e2201a63ac42f0666398c4af4c6d942a04ba493c485079d1ffe7d687fe9247248c4934c4f855e16c417f4c47855e083261fcac71bb60bf25fdc0451e392fce0228352872337fc5d68c470722323a38ec0d50e39272602181a90ad2388425f81ca9233246467f420b9a2e306c1058d3a8f1b27240f2878c9393356c5fd8d809293074c4e4431d97ae0c744a44bd7907e1cc2598cb3105ed2f564068821102a3c444024bc59e3e0d4a5dec7db1c860be25d7c023003203ea46bca230a6e235c56b4b898b22109c78348d79f4601041e18d631dce2a3c04f88d69633027c58c4b31926a328c7228410963302a40ca4b0f84863f6c16d4af7819a2bdc0ca4b0d85d623b2582c5bf05f12b6e022804705212ad66208369187d2aa60b482f88a3b2f345d9851d17a50ce61548338948703445544a2f8a763b741e44a1d9b7a35cc28e8db6942b36845e183691b31284629a8a6a8b0302b40508dff0b01130e2b384c3098a272e4af828c932b2ba4134498f88e2039c1908e850e4925b62388463115125961f88a1292b7275c4908961094623a249ac0ad1d29247e66b812d186924661b48cfa8d3715b434d48bd89fe0a8a414c1e71a85112e6d3841086af36544e5431d917a28bc238882901ce15bc47e8ef7107e263c1ab844b063a290c4b68a110b1a14d456b49119bfe347a486cc2b1e9923f63aa81c510a7214c14848ed85fe3a0c17d48e189ea3dc246dc40b016d22be50c8467113922ae2c6847d0f0111ce6cd8f3488cb11ac2328473114121a6434847308ca20da434c83308ce23b23e3c7c7132a119c434485f92ca11cc42f4897923e285c233889691333ffc786823f1fc521d67ff87130f160b440d38f791f023572435d07508d211c44574845a0a611bc2348a029033019c0318e8e90171a6433a84cd0aba109222ac7ab1712039422a47f380ce018c11647ef838a14e414787ef0ace2ad23f7c1c50e0e0a3c5f2856719511f962b5857f0fca1afa3f6ce3b0a2e3fc23f2c4b91e4a38123f1c4b91d923fd43cd47df8a5a1cc23e3c47308ca21b21a4c56704fa09ec27583350692009a11dca1d1e2a118c519419f95c6147c56d823b033d1efe29588c88f6f3e34218834b1ead1dc675187708f6b28cc23388aa8f3b027c100478d977a2f1428e8bae8e5b0714383875505160cc41a18f5c8e1f06f45f245c396621c1c0e28c1316523e341a58f5c870338c46ef8b0e860b14d43c98ffc83e7))))) (q (q (q (ReplayFast.packedGroup 6 0x2f9a046c3bb0771012605a800305e20abc024905114221112024c0b500060bc415780490117374429c8a6b0889012605a800305e20bbc157808b00920a240464049811602d400182f105de0abc024808d811a2c22024c00305e20b9404580b505de0ce41578edf07922cfc0248f29011b1204259408b816a023400182ef055e0aa41f680d101ae040454f8ae504d24114054823f048a10cc55b8e5d025e02f4144808b041e1f0c640813790460c8440740bd85520abc097800305ca0bbc0fa818901ca04dc05e41f580060b941578d6d14b506262b8857f0d7e1b1431d86750cb6416c3d5836b064228f2080c3c1077e2a0206bc3ad07562a0205ac08d016a035c0808189165207142b38e748313035c05a8189034b0a0c26d418981ae040405a808d00060bc41778339055e290c3db828f088a159c27385a3096504062168e0a81af02d40468fa9016a000c06b82831e162a4c08040d7811a02d400184e913f212fc08040b5800602d41a684330852102c17885a505520bbc216808d05ca0abc0978189044604dc06b4189816a0d34001842905e23cc206bc7c3100e310468881331909001606b8004826f083c5e440b5811a000c17282ef06720abc15480b503020a0c1448e89026e06f40e1812f0ad22a4c5e4871d004e083c55a80d30f86131c101836304c239940ac8e9f0bf2177435482710266300209bc00303023a2414482e5011a02d41778bef026e1c743ba87c318222be408f413780060aa412a82af026d02f605e87c283030234154800305ca357c09cc2410e8104de7d689e5110a273c475856d042d012638c87a901f2012205ac00301a202d4092c3e315d104065728364816b290c001408d811a0ce41578181016a1edc28e8339030202d43db828f00060bc417782af088a04dc26e8a81020203246b14101855e0aa400182ef05ca060405a83390f6e0a3c13d82f1187e111409b84dd150211dc7d1831704f617cc80c8e65027218c4092810082731e1c080836d0cb218ec83e41378ace13ac51185a3148612ca092c0550f85040643d887910aa220441840bd8c621e1a05ac2af03020a14785851280db13cc78e4003816a07c4036800305120abc2ac812505e601b4001828306720aa405e81a51c8230ac6cd80ad06c237445f781f502023efc01f8f95162212b41e440bd855e049417982e7016a01b4001828905060ce41548691093210cc2408409032206246e884ad196e04bc2938b3b1792160c023803f0e3a2ad41e480bd0ad20f9c02d837f167e380425a80af09fa111c118825303d61d3c08587c3104e04e409b8b208e9f321c642816507ae19ca2c1cdf10b051a461798dff16121114023833314d614e45f78f2706c917c60238bc4824b01b40018289055e04942acc78f0a3b4144222425d889a2f32092c003024a0a0c154825d09b340bc615425d816a3d6a107c25d10dd049605a806d00060a2415782a905d2390c1078481081237440978bef09662cec24c83c1075a17c455b81250116014412e8d1319e233dc6878cc7167a08d4820425d821e0434624408b81162f42107c00305d201b41448283055e2c242228429008e37b4076cdf10395022e5be808b173102d600182a9030207240e280ed016a0b9c09140b58b320bf43488e47010901b603682e70246000c10780b500da0a0c2538ad709b215a2107c20f03e2000c14480b500da06241418339094e2b5c0d4853b1526070c0138e6501c62adc72e420f80da0b9c09180ed800602360c0828304b901b6001806d038a0b741418289016a16cc17e82a91c86072404686911e1614742ac8433041e15a47708a8f01a61c743ba8c6918de1d3c07680331b591c766b08b848ab302d42d982fd05523f6c16d89351fbd1476001828300da07240e2808d0d2209767858558849f252448d406d8552000c05a85b305fa390c144843305060ce4157834d030201b40de81c30e3a07c43c185691cca2a4c12784c7104e13bc27e903b15aa31cc28e8a1d06d22cf46ab8dbb1b6a35c412e8d888f07060405a85b305fa000c15482891c86419c12785f080db06040018289016a10cc15485b305fa390c24c81b717de241470486910a762b5c23b8e651efe3a941278bd5143a2cf46348c6f0e9e3fbc0368a650f723c443dd424f98d2093c6cc47758eea32d47da836916f91c763ff8fad18d2276407388848be31f0c076d03918d102d6157844500060aa405a85f105ce2c647208f5a816b000c14180b503920714046869101da136e26d8568841f151c64b8d8b17a607946ac40ed800602d40e281c9011a0aa414186911e1630ac2f8828906720abc16e84310b463e6c6ef80d3208e102c20d871d18d231bc3a780ed0266093c403820e8e3b325c71d89ea8d23166483246119c3215a205ac00305060ce415480b516fe3c8447c8d8119b902d60018283051217c41549047086216842ce82fd0ad2390c5f48611002a00a401f840b05ba31a4637874f026602d47bf8bf91f6a057438e461180060a24218859d0552168417e81a90396275430841f7834607da308c5a105fa168c7b9822a8be30abc22280030302138426b8289050610c42ce856883030abc28a40ed98d231bc3a78133006603b42f885f50b6e18647d78b8303022e022acc2af0a2509c66418c7f18f9093e127810b021e32440f28c92849f) (q (ReplayFast.packedGroup 6 0xc01485b3161a000c1488edf051609ec2f9813915ca159c01485b308760bec0668269048a10cc78e801906ca40548288a4300060a2c01482910b660bec5598f951c0201e407a8433024a05a66958f630df504961e48eef000600a421d8ec1063a0d5a014c003056a000c0928437041a00a47e38bdf04f2339478e8f9911c20a8a036c24f189d00a600181250b6200a421b88fd04a500a600181250e0a000c092820d086e09d4014828d0516070c03640298052049400182750a7209ec0b481c301023e8a0b4c2750a72083428284371fd2007c1a9816884eb16c4129c253155223b2092c125088905a603182f71cc504960b48fc3060e071428a81bd005214e413c8fc7000612142b480f118ea3e7426182751ce2244449381251d123dc47a6430782d22f7c7e38fc3005209e422280f1035227243b981ca85ef01a404d80a70e860f22173c78d0df50b96572904482d311140148003090a05a41728513167e0bdc173828d01ea2bb2173c2e5167e121407c80f107020b9c1b28751151202840de8feb0b3e1602173c4850666276c1af82e7157a01ec57442f7890a05a4148828b163a03e407a834706be0b9c488904516610b9e1e383c90b3e14e45178eb685cb0d84172416982d201e2172c4c3068e15a214dc287152509d60d489c919ba15a47108539062a0f1a0b4c5391cc500a600180291f863f1c5ef827902d216c421b82ad1e3a0a8c27a8cd682d300a45ef8fc71f86000c0b4844484e309e445e8f1c82d309e454980f103521d4481782a2824b0a7c72882f68053000c0928437041a00a40b4850f167e135c26f8569169209f4245845d19563efc65241698b62083421b840b0a0a37dc1b0834d02022c640b482f91d12094c066822107222d22080c5b1189e32944768b570386028c7ae40298b62000c10684370522299c00c83eb02020d9428284fb1946000c01482eb04c73e4469541598816363c4038055177100a600181010b6210dc1488a670026094c1308159040600f4014885308160b74652816b04c61ff41388b8b16f62db45cb812d10f909c673b81e319ce3272131c40b04c609c402a8e77195e2eec5b68bbf009e07446064271900e3cac61a891f14c5098e13180551232201c48f87b284c72eec5b68bbf074a248a129caf711d9093e5ab8ca4842f30c41274125824a11120fac28b0d7609ec56341258816000c0fa8513024a0a4414686ed04fa085c09780f5142904960fa8513024a000c07c80f104a611fc72f8aff0ad20a1c8348d6684a707d428980030816094c13d86ed025e257c1858a1484a7049407c80f103ea000c1458223037a2a4c3a8422395ca088a0fac003024a07d4148828d04fa094c13185c31cbe085a131c28d081604bc50a8adb1b7e2ed2129c28d052214542e181c91cbe3fa20fac003024a102c07c80f103ea0a1c7938f0b1b7e145463641f5800640240fa823d8a2a1aea0fac28b04f60d84380895e824b111400181251bfe24d417b41818a263d32092c003024a0a44146827b03ea07140e181810a2a272c1b0890c83eb000c146827d052201e40fa8513042e088e4ed8364842f377c7cd85a31f1907d6001828d04fa0a4420581f506c203d46ef8c6c83eb0a34148851503923fa2092c003024a060403c4125824a0a1c13d80f10816000c4af83610a260c2c6b38c6c824b03c407c8003051604940e2851503023c9c486418180ce026c0518bf5032a09d2092c003051603c403c89c8820324d46ff8ca481eb2b6c5da40d7847a08e46ba40b5860e02da001c003011b0aa409182e503d20b9c0f68ea50b8a01de0af86028007000c03b808d0b6610246e880b51896063c06880d7020209a455b905d171a02a471b40b580ee000c0468409016a2afc1e08c4a816b000c03b808d0812132c2d9818d01de312c0c783c1075a3cfc71b8b8c811b01dc00182af011a06941a28444811b000c03b8339055e06042228afb042e03d449e8db717de37c43054077800601dc178808d024a120c3c080b4824b000c03b82f1011a07d4092895909c62a520fac2af000601dc04681f51486312c0c041f5838a3d9c7b041a58b761112046c07705de000c0468da1069a2a0407b8d96811b01dc00181811e76023455f8223016b290c625408d800601dc0c082ef1e7603cc5ae808d04c6312c241840f07c23f6c22b872e811b14ec79d407780060aa403b808d016a10cc2658f3b13de376c26e84e3170d02d60468077034a01dc00182af12b21112046c077000602d40c0818f090616cc26581510f023bf40fa808d189507d61478ee51b85060600185bb024b0abc22240b5800601dc19c82af01de03cc144828517d63c9c289407780060ce4157807716fe23e405a812505063372092c34d01ee0a3c82686e900fa2ed205ac2af000601dc6d0834d16fe03dc19c8f210a760a3c54a82f3209a055c14d804120dd01de00182af0b7611140c784830b6612cc00182af0b761114241818f094a14ec05a8077024902d615780030b76111425284cb0a763f6c28a85b3031e0aa41448d43004a39b455b872f019624d4574408d85123fdc55f4049a0ee3dfa001c00305ca048c024408b8a2a07c2024c003055e02d4024808d03ea022c707851c811702d400182f1055e022c02481810506011c076421795f62f5a0fac3b30761062664b80bd8a8e) (ReplayFast.packedGroup 6 0x4366748c9f021a2e8a156c6331c190a4679187b484fb296c2948a5484eb095473442718572261207ac0f51425094e40387fc841b05ec106424f831638ea11ec8af08e2118c453422392d211bc4ba421788d22602108c98508d225d2107cf17146e118c510420d82e220e2105c49f092218ba0fcc52f0b2d05660ac81f902f622ca0fcc7f502b221da0fac46f1411043e63b8bc7021e341a09cc1390f8906961078d9916f906461a588ce831b062c2348d148317334c51641858b1a1dba0c0c9c1058226420bbd01d045105a64b68a1b08ce227a0acc17302e226d209cc81f02ea1fd2092c919172d040660c847108c61eea07fca250f5628f207ac323146102d62d082f502a5022e5e18d03021a32b2036c90f14b62644527894b094628c2014cfe3044d000e001802900da3f0c5ef80b5031e1d1424185b31d0e2c4c16782cd0116166c311826f07fe312a045ce871f863cec110808a816b01b401480031f9602d42228fc7061216645828149189d02d60368fc30052000c7e5827917be02d40e28a61034a0ab428780ed84f237da05ac02900da3f1c07780031f963f0c05a8b551cbe11142d882ad189e07e426f814b05d902d60368bdf1f8602d400e81ca816b01b413c80291f8e03bc4e48fc280db00a4001806d1d0e0c24014806d00062c4c74385b30e8a3cec0c6808b016e0d7c130408b9d0e2c4c121826901a2312a036c00300da159414580b5038a022a05ac003005201b42b2828d01ee11141068eab01da022e001802900da1594146859911da05244e8406d8052000c045806d038a1d54383830b1d5d01b60458029000602d410680f500ce018c376806d0de2089c54b82871bed01b600180b50052022c2d88c4d081610dc1a680f501fe01b4175815881ff01a40318d950ed101b607a80b5014601b207ac029016a022c001820d01db02dc1b0850e816b00a405a8013003e1e141a981a4816b02d404540b79d5e06f40e18924816b00a400181a515b60c2c82f408b811601e401480030cee006401280ff0b6208342828b631f7a102c05a82ff05f205bc0c58627011203d414884df09c22d2422f847d126a153c59f80b705ce03b41ab40f580f200a4001808b0cee006407f85b116c602d417f818b0112009417c862702de102c10685051f7a05dc0a581411692137449a854f02020494732845913da0b9c076c0ed091e03d2092cc97187223a2080c40b1cca02de1738180816b00a404580ff0b622d8c2058003041a01e433b801900462b94092829109be13841378b4908fa07d417581450726040405b82170169049604580ff15ca01e401480030cee00942f985b116c608342828fbd097e15a41438de90272061454c82eb1cca05a409241819b2a280a09cc0030b6223b209bc4bb0831049652b89470302242a07fc08b0052000c0bb844481eb367c5a683f10af215dc49440ed9b2a27f2045c0290006022c14680f701ea00a4001808b051a03cc07b80ef051603b403c85150b62313c17c8a61030a062c0a5814908962d24710873d079214ea045c0030322022c07ac20d0889022e0c880ed00f200a400185150a1e16c417c8e531fd2006456d8eaf036e03d40458eeb01fe0c8409b8a2d12ea23dc02a87668203365411e40ed827200a40018101051a03cc076410182720644001827b050e072c4ed82e5079600fc09283c9112a082c097810105d60842105c19105ca0a1c1e5827b039600fc1e481b70416088c32c869909a6022a092c139050e0f2c0148003024a08340d2412582720a1c0c883cb036e095401480030a2a380423e8b49024a03d2108c2111b1903d607a89e08423084411e832313c508f63fb8c09194d08464418b610ff10496293812501fe022e483808b148d03fe26986970d3e3a6432e867906d60db44a0905b08d2109c07f87dd104e1fa425187d6824b084409289070117022c4a24211864228b44ba821111ed088e1b5836d042f0154403420b9a36407c51241f59caa32920c8c02900062ac20c0c1d3041504e6001802905160a4407980791ea211141068fe90a1d04965238321144103d64ad89e88117289452984a3131100a60018029087603d42b2828b0116000c07a856505160a3401485b319520c24582408b838a022a07ac029000603d47e38bdf04f210cc13882a081eb00a42d980030876049407a81c5177a14547a68003005210ec09280f5038a14542d98dd104422d141a6818102720bea0c0c4a715ad03d609280290b66000c21d807901ea0be417f81f5051a159c5de819103923fa40c041918b6624d45de89db06ca064421d8935043240520fac003005203d42d982f9024a0a1c5de81f51e16010c49a823c83eb10ec64740f5800600a42d98b0d00f207d4001828d04fa159c09280291d121f6c2d9843b05f603347df82691f2a091407a8e01044641440e48a431fd2144c05b8a15042e3512111d015044507d6572812500860a1c014800303ea3c2c11ec433073603ea0fac43317ed04e60978b0f1429049601485b300060a4414581251ba204e417f8bf116e608ba09cc12500060a4401485b302721e0447e842f182504e60148003087614540fa412580060a2c13d8567052200a42d9843b00f204e417c82ff19f641cc3138e7303223e5407a823d20a213a4701851309ee24d420780290866000c17381248273))) (q (q (ReplayFast.packedGroup 6 0x4fe09f8275022e03e404a831f08663b5213ac0f9022e222c09f8095063d04fe04a801104f20d1c07c81170b26149c2c8852b112a22d4312828f0d7e1b2441080e50c1e19440b88e2904ea04fa1a3c0f9012a045c4cc89b70a560c7e4aa873081f30c7c07c8095129d0c7e07c8095068e420c2b88ec9063e10d43864191832215ea1a3c0f9012a2c7c5a8433f8646109207cc09501f20cfc1dc8731132e189435e8dcb0e6a389c24d880111110cfe21983b9067d03e625984a704f214bc261849f0ee211942b886250b1a1afc3558eed068e3b2407880f90742179447888ac898710cc259cbfd093d129e04a80108947111c701449f8a5e1cc2245c0e51015117600b870e889707147b0413b858a04ea206c47109e10ffe75d8fe4868f11e454142f981862b2a17bc6ab0a4102560018fc307fe045c2068aef075a0bdc04a86250d7e1a6436286a3068e40ac353892d0dfe283217bc3ff081a0eb40018aef1f86045c127c095108a0be460f8571049e0bdc6a08a0a885f062c2d4440d822e0ffc0018435183e1032127ce7b049d103631286bf0d3215ac5fe840d085e2c6c4c686a712e910be45d86a7113910a601180ef17c90d2e4be848f069510662b8897d12ea219466587e8881b22447e2896887ff3f0c1ab83ad022e26242be89451a823ca452843b9822e307a1d9c32309a50ec65a788c31a82232a1d6c43900050e462c68ea31ec90d0e776888f1f8a259a0c8c03d03210cce0568636839b34ac6a281e11aed045e03c8707022e3d8417f8a23039a0dec00141cd80f2004413c81170cfe1c1c17f8a230afa3d844ac81cd0666141c557834e866701e408b801114fe1c1c17f8a231f9e3d820e6c2790cfe1c1c17f8a3901060e4414c8ec3182d06461d98176822f15f403c81170a6e13b41bc8792822f01e40c88003022e213429b8343067605dc7d18c5b040106462be80791e9214dc0c885630ace12f426083330022315c1d682a7122e3dcc5348554832315f403c8f490e0e39d40e6850707622c740c88f0b02460c2448b8b950b7d0ec67a4884d1c160ec40918f7305730c242aa41cd80f239d42be837b0a2501e60e6827900f23f0c15c422391ee25744ba41cd80f2004404ac35d000501e62be81cd012a256403c8fc30772088a1e5cef3097e3b121dcc4890a6a0e447ce82fe844718943648651049e0c3c237899b04460ce64ae88f2861f3bbc830873085ff159c25f84c1125d01e60e680950022000c03c83791b6509ae161890883b70ffc4c541cd839a3f0c1358095039a09e41478fc30cfe03bc133856909aa0f2c57f41cd802202544ac800300f20cc41a18f5d051e15c42bf86bf049e19d418b80e51e0210e417f409583b612f40e6809504f20c3c2178af0861f07347e1857d012a1a54187830506710c3e0e6809503b60c3c18b8fc30d2a189435f8675081a03941d88b890b1a08f4398430f9f860c3a19fcbfd0e61076e0ed8095039a3f0c18783791931076e2be81db060a07347e18095061f1a5419c41db812a07347e182790afa144c19f8ce303e2076c056830f06c90ce65fe8eef0e6102560e68279012a0ce425e84eb0b363c2a19cc1cd1f862c7419c90710d2a1cc421f8a048673073413c8095051e03e40788fc30afa0ce41dc833f84ce0cde2898b86812b07347e18279012a0ae625e826b0ad1025631286c90ca207347e18695067e2c7438483370ae215f413390710a261cc40f88b8708be106472b8b43012a3fb40568a6f057231440d28ab70f9d10663e38f0510d110360e68fc30afa3d2219cc51309d109ae091826b1f0d073603c857d039a2c7400880030dde0e442b1856720a20a3c072840d0672212c3988ef5128d10362b8857f0d8a1a8c12782ff081a35041ff440d907a311458043ff8dfe263217fc5710afe1afc31d894080f301e400841cd85fe00440018419039a0ffc1ae842887ff189435f869906ae20d41ff8b1511910ffe165840d0646215a0e6c4190ae2225472d83ff039a41b42198848839b15c472d845f0c4a1af431986bf0c763ac471d8d4104e60a54089853d039a116443481bb1bb212d421a901510c10ffe21c83fe8833189435e85711076106444a8e5a8833223442f888b0eee213a17fc01106ae0bfc20c8eef08521cc48368d4110c110a619c8d41107910662b8857f0d8a1a8c35f801106ae0bfc2b584190852199419c883f0dfe20f217fc003097a2bc417f842f93f6166c78e828e8853000c21c88868833421c7c587be882705942ff43ff90ba258a1f0c90308d223da1e5c0a3013602940538727170d0ee60d88aff014a076a1d6c53719ca0eb42ad8f46875b339465e83ad07671e745ca43b18a6a12f45fd84ea875b08a41138537007a200a1d5c06700c6026c0529034872314d41c884e6873732ec4e04393858e3a4a1c8ccc50a250e06346879a868309ec280432f8f0a03dc2188341065e0db6387802686d723d47998a2884df00fc137435f91aa262474d898a86af10d4001434b930a219420987e8868f26144b489890a3225d219ccd7905862542199c1c5022e144c4d7432183c20a5218ec50720050c1e4c282c511610bfe4fd89f285f7159c81d42f9928624cc49f851912550bde4c3897285db07746159006855b1e44156869685cf14bc4fb42e58d6e0a2c0de89ca8573240472d846b1065) (ReplayFast.packedGroup 6 0x32fc314845f1cc241ec0418f830b1a381c13c82ab037a337405b838d1e810c7e26784cd036e0c7a122ca2508d2291a104c4e1048a0822270cfff1e5a1c4a1a0c97712d50cd63288f0485732f9c7e88b86847f158c11f81c51ce908fe2ce858d047e0ae4270821d1c022af215cc23f0a6e17ac15c8309045d0ae655d85fb043607840f4423f838a0ae203bc07703d906fe1a08b59108e03740df8c4d11563dfc09141bf8a1616641a08b59108e03740328083047e06fc19a8dd31e821cf469e8dc2847f3ffc11f85991fc5148624484568a170d045ac884701ba019413680831e1a1c4c0df8ed11ba638da1a0c26d038a0a62136c44b068209b4275c50b00050d06034809b014e1d141688f4106761042136c0830a6e07143f78a39197a3c3417f84eb01e608fc19d83350006009c53e826d06821bf47c48d208a3b048c2d2451988c21b92280cb4b1f41069e13c82a91f86069c0dc44f3887a000a278c02b00662df2276c303074630bc329807089d3017c53644179f3e1b5212fc00305a5073600185b4826f073412f813713d618943648651026e27ac78284e711d1097e274813713d6189436486510d7a372c35f86990eda1dac4f18fad0a2a258454d87351c4e095412c825f02be38ec1ef85ef0d16105c2a2879b036e079c53f8b87053a2f2220bc4ef192d04de21b843b13c2275c2348003087627843fe899302f604dc4f1856d12c2105c5d286ca89d3258420bc2c1039904de09b87fc839b000c4c94137882e2484001899312c20b4c160813704aa099c53981c50a6e3f5c4f341378006264c20b81371aee096c47481c50a6e3f5c17681cc882f000c4c98137082e23a4133825b087627840bd8cf5033235da0c4c579052a1b8470e4137826e161c0c441378556248428289e713d2325c09b896083130aac49085790006264c3fe84370876275c4f0856f02f611a45a6848f13be16342748fbd031207144748c970ef913a60018993097a400c4df88e90f2a149c59744e7838a045a271c2d31a89137e79b8a68883310644dc41c784b623ea0dfc1c7037e009a26ec003056103862b481a901c23de2116c59f04ce3b4435c822c879b018c03483cc89b70c7400144cb836e3d22261c56f1d69130617f8535198912ce055809d015229f41be8994894f0f541cc86b0893f00c402b9017017633ba24ac8f704b62692246cd311b0a079c5e4439384b60e4a233c57b045203245344167815a2c0a0abc15702ce0552232cf8501522a72228c0151725113e04e8ab88773389402183b91ed908ae58386f304551096282858a8833096c4834417838a29fa206c54715bd0f267aa80270ad2314c07143b98ac612fc150cf5505410a0629b84c1037e13aa0b3c1671f09038e14080e2876312ec57e4305868a0c121b5cf6f13790d7e2a38d051b150d2e2b68af2868f293c2348a30867b1e2c168831706fe113a18fcf0d1ffe0c5c11f8a7d0f150bd64d98469134909ae14082a2849f1cf46f34247865a3d020daca4f12ca27aa0bbc1b502ed04fe781813e8417163460b41db80ce018c11541b99ee62aec14f40138026007c1a98f9c82bb0254008407f891201fc6604153891201fc19e413f933a11844cf4095875a000c21a84c9027e02540db86250d7e1a643cd824e827f00ec09f800302a6057417982f50e26091c0dc8f4c82bb31340dc81f082a7020c244800306ce0b740948b5902a6076c2cc820b037205720c7c0830b6637440c78ec283b73dec626413f800610e4001843500060d742648eeb0c4a1b1435186bf0c761a642b8813f128234b448a81db04d60d7a0edcd4103b50c1e6e38e3682bb340c5e1808b195a30dc0ae8ea685fb0e2c1e442098bee1ad410482d0841714e42448a8105123ffa0dcc37b06fa1e2a0cfc59f05f904fe1d8836a822b0454228403b8022000c21a813f063e0d1c29c82030772189435f86990f3615c4764803b0d562b8c29486c70d260e5c2b6840d197e19947e283070eb225d41a581b90636111c105819f0fc910362a1823d1f8a10621dcc3470006189436286a310a21bfc45c857d08723ca20cfc4170b7a198c0cf4347827e0c7c45d840d0772080c001843510d6293431286c70d26082c4c682c5068d0ee6264840d07720b14489440d800614e42b885b31ba2150c24a843f148204543f38ccb12e50ee649f903112010c7e2b684c91dd60ee420684250c4a1afc18f8fc511a9109600183b90c4a1afc2648eeb087e18ec8318ff320b510362b88ebd0772189435f848d09923bac1658ff30ada406c00186bd081a0eb451a8a1f0eee24fa206c973087e260a1dcc8411e6622ea1a3c6250d7a18cc35f863b0ae238ec7f882731a8207dc14a43438686118423388b0868728dc23688a6863f240c2368840852f1eac228812b165904fe07c81b7063e164c2648297027e15b42b886251bb21afc25c8342863f132407c81b7027e0d1c18f8e48868f132460f431f81f206dc6458eec852f03e40db852f0ae22e8425c88bb1636263209fc011000610fc09f80f9036e307c2b88dd90aba12e44fa888f081a201209fc011027e15d4001852f01f206dc5d0857f09721afc34c84d306460a5c724843311360b144b94297887e3b0209fc00301f206dc29785710c4a2e8435f84b90d32134c21f8323126503e608b80f9027e282213ac0eb052d)) (q (ReplayFast.packedGroup 6 0x2e9c0858c671e9a10b4368875c813b031c633407f830a01fc04bce3519da399c6a2407f983634fc5d383a500b63d2c3ae80c718ce012c5858ca100fe0fdc6a8829b1e8901fe0b28d4c80df159c2168bfa801301bc60d8ba7019234fc6a6809719da033c6a5807f013a34ec004821d0eb90276025805f04660be2004c009013e0382037cd4d012e33b40678d4b093a0f5c03f80b1019a0fd433685dd00de01c40158ba680df041c633809719da01bc04e8129025a034a066c0cf1a960e940668d46820f033c6a58d4d012e33b424e83d700fe02c40198133020e351c0668a5f00e1033603780cf1a9602841cb839f0e92352204bc0090142027404f8ad3019a306c69f80970406081c69d80e1836607ea04bc0970bbe027404f80a115a6306c5d3802b00de033c6a580b1155a32340398d471a920e5c3a44097812e319c04e809f01422b4c60d8ba700fe17547ee80c78216328204bc009050e03343ae406f888e01bc04b8ccf018e306c096813119da319c06680e100861d72070c009088e01bc04b8ccf018e306c0988c671f7204a42b38b0b1e39031e0048447012e116423d85a3199e01bc09480c719da04ac633900b050e09ec0c84097801201bc094844e80df033c6a58d4d07ae02c404b8c1b031a33b40668ba71a7e06e4650806f1fce333c0708d4480df00ac025805b0c12178404c825700dd03860668d3f174e002403f8cab01c20504357810b18cd06e66a68165194106360678d4b1a9a0f5c058816f093a057c24b86890c3a39dc0bf4107874a297c52e4097819e352c6a680c719da12740648d3f174e01fc05880a1194239dc67586190c3a1754338849f012e0fec6a38a7b09ee3542070c09f0406081c1ff8d3a812f2e9c03f8fdd012e306a06dc3d51a91034e0908cce812f03247a64009819e352c0508b0b1a9a002424e8ced019a2e9c69f8f4b01230de4433407b86f21aca004cd4d0012036c6a483110122306c0648d3f046e08cc6a88d3b07d201ec125875c8123025c2ef85e30baa19c40698d3f019a02445d340979a9a00245d380db1a92038469f80cd012d038618882371aa20fa41cb82570d51025e06d8d49012e033c6a583d700fe02c404885d10bb21a143388aa0812301fc04840db819e352c1eb807f01c219bc33685d50cae2a8c0838d3f0192033406d8c1a820f08dc1198255174e3d346a8807f019e352c3c48d4700620e6418181070656079c1c040e180fe033c6a580b107ea0e7c1cc8c1b1a8e032469f8237031900266a680e1183603240638d3f01a62e9c67680cf1a9601fc0588e77009619bc33585d50012000402b40d380fe033c6a583fb01a503860678d4b1a9a0f5c03f80b100b63284026816501c106366a887891a9d038632f86730cd6111c1fa8397073e038203fc07f1a9d03867018d4880ff033c05080e109ee01fa070c0cf1a9602c4050809b161635340c68d4714f60c2c81e84ef1bee32840b280e11a7e03240668c1b19da39dc24e81b918ce01147f441b9826629c47d740e1813a027c04d80e1183601047aa82db1a8903860678d4b1aa208dc12a8d4d07b202c40508b0b00b617b43418d450a8a36ac37d8e4b01c21d720c6c0cf1a9606161b48ba6823b035436740cf819e034e6a880a1013e152c6a740cf9a9a034469f8237174e012c0658c1b00b6033c67680b107be057c6f5865f0bba185408e80d318ce04cc560825b02f9034e0678ced0196306c02d83df01a234fc11b811d0eba026c585804319422d940d480d30536009a08ec0cf1ced036e5d380919cee3f7203fcba71a960da453d8d4680f3036c108807f012207bc03c825b1c3d01e683d820f042201e417a809100fe096c65f86290406163403c826703de04742da8b63068e3ccc122411d84f20aac2a48d5a81b70bd403cc62900f2036c22f820f1cc232fc15482791c4a326c77940db81b6025403c82450dde000a03cc07900fe036c2c88245037615cc7998a5680f3084422f8cbf041e16345b580db00fe080c08e8a4b1a8241ec7c08b5500f104760c6807f01b616442348a2b0c4a024435f81ef09760bda06dc4f3068d02465168469149901fe107845f1cc232fc10b80db0b1a18a41f080830a7209b40c282a900fe159c44c81a903721c4c05a8a8d0a42047478c85e51ce101fe314862b08be32fc06d83e10c5214e410b858d05523984104826d012208ec1c68e2f1f122264130807f0e262aec80a8377031a368a11dc45f08ad085e10b80db197e18a41f0826d01220e1404a823a842f024406d8217012a0d1a10bc0db197e18a41f0826d0122117c2ca831f126215c42bf86bf0c7609c410b896e84e3163429c8ff11d6207ac0898713151a211a048c3e101b6024409fc2af0a12000a048c62901b6117c2ab8123031a024206dc62901b60f8429c8cbf04e2036c1f083410a7604fa1a0c0db07c2142c1a0853b8b1a14e423a8cbe8a170f842ca8cbf09c3189439a86bf0d9205bc31d8651108e0b7c12a81131c461c4a266c53908e90c7e5138469149109c61c2858d08e9058e149801081b70f841078cbf0c5206fc12284cd197e18a42c882f50422036c2348579145a12e418f86970d42372c3288d230b59036e2668cbf0c5208441398447025216442c785950af2293425c80db0d2e0c7a06dcdcb1d3215842d585ad04e2036c2a08162899b) (ReplayFast.packedGroup 6 0x35441ee802d1a9602fc6a68ca1008a03540b285f91d0237ec27485dd046208dc6a28d3b1a7e0bac13282030436323460d402f822e3412016c00907c6103c585800907c600ac67683bb096100ae6a680471a9612740618037183600ac6a3800900fe0e5c566812900ae01ec6a4800d18ce0c2c017841b194203ac0168ba680ff32840068c671a9a011c6a5849d018601ec6a483db07f219bc7408fae8057011c6a68d4b093a01ec6a4806f0055015e6a680471a96127403d8d4900de03346a3802b80562e9a023c057008d01c61e08aa51671015e650800d18ce3ebc5d38dfd0bae3a0430c80930462003463380711a8e00e46a6815f00de002402b836707c6104424c807f030501c66a6815f001a319c037807119423ebc7408619008e08c40498096808f3534650800d18ce035403d8d4907b6057c030806f008e370204bc17d00ff0b7412c8a7d1a7d01c60068c67025204cc7e98c1a806f00346338133006d011e05d8ba6806f003463380471a9602e40068c67006601bc5d380371a921b3c7084037806e352c6a38a5d0bbe17d4037800d18ce00cc074800d18ce011e06a8ca0808b0034633806f1f76328201bc00d18ce01bc01b8d4d194205947ba8dfd0bae031a01bcd4d006e0d9c1f38009008e380c22380450956352a022c00d18ce01bc00483d71942104c1f9849d07e201146768c1b02862b32023c3e7072e0ea41da8d4b183602e41eb8ca1008b016c0068c6700de002406a81651b823dd411885f9175a17745928cec806f2e9c1b3800d18ce00b40378ccf006e0e5c1d483b51a96306c05c8ca1026203840384037967e0c340048e031f2a3ee422c8e8d069e0d342d18d4b008e3f5c08b81b480630f141a6402f872e0e7c1a78041183500ae80b84f9094d0036017800d161600dc035802b1a8e0114216830b01921b347d380df090214d47859020805700240068ba7006e306c01580b300b6012c58580311a9612b41f18ced1a9a057c03d8d4907b60c0c1d1807f199e019404c83890bc6025c2f740999a9200bc1c18447024205ac6a24097a06e08c412b8d4f015e12cc69f407f825a13b203dc06b1616000c6a7807b04f2138a018c031174d01ae1bc8d4e806f0024006802f16163ba45ca8539006e12946a54037801a10cc5d380371a8e00c601883d71a9900de01b8009005e2e541cb803d06160dc40648353004203746508ccf01a6033c6bd4037801a00240178b951dd214e45d38b0b094a35346a583d70062351c21686d11a9d00c6017800d093201bc085901709f21ac2017c00d093201bc0948037183605240a38ced199e056c0178d470062352c061817f0c3217540834031805e351c01b8c1b029233b40a38ccf02b60034094849900de00245858ba7006202ec0bf86190baa015c1b383e3081e0f04252402f806e306c004802f077a025a017cba7006e306c0a48ced028e333c0ad800d093201bc0948d4b018605fc30e86710c3217542418009161601ac0178d170d8616bc03f826f1e9a0dcc53a407f872e0ed406d83f480d70c2c01b8c1b029233b40a38ccf02b6003424c806f0252352c061817f0c3600f403183671a9e10b45cd8fa70da2033c4238099004d00de0068129093200dc6a38ba700fe33b40358ccf00ca04ac1b3830b0cee2e6a095c0b300de3f742eb8d4d0c363c6a04bc36f1c6501ae03f806b001a120c69c407f806e351c0228129001a05046678ca100de058403f8d4d1bca17e47378fe7088e11346f18d4880ff03640b0806f13ba352c5d3802b0166176c70880711a920e5c1868b5e806f00dc0598ba6806f00346508037025212640378009174e24e46a584ad19da33ac30b85dd00e2353c1cb83e31dc5003604b807f0019041e80b8ba681c32b0c6f240979a96025c5d380e11a8e33b4061800d06ce01bc80b85d90ce2041c0858d4d093a0b52085c009072e0e945ca8c1a820f01bc0708d47202e175c30d8ced018604a449c8c1b028e333c0ad817f093a3532070c3710019025e6a5800d012e351c066c37b1a9d025e5d3806f0012405c2e885b7194237946678141159d00360068d47012e352c0c28136812f00246d3400d808a003458586cd06160d3c1cb8097199e0334064802101be328478580d3861601bc59f83650db6352405683d31a9a379422685f915460e1c10086fa819f2c2c26a8f4281933a8402280c90d990336006804506160d3c366848916d6003402286cd061619da04cc5e10176012c02e83970012345c6718fd903ce1e2460d8d3f1aa20ef459982691b6208c404c4097801a025a064c30b1eba377c1454097808a1b3403280dd061619dc02280fa801b10d404b8d4b001a0e5c064400d812e352c2168d47030a106c03787fb174e00c480b85d10ba616dc32a8329001a35342498e9f194103262168d4700120e9460d80f71729031e7ee8ba6813b0dd41f18d1e812f00241ba8da680df38d4676806f1a9612b40048da700de352c03fc37d1a9d01be03f83ed1c6a33b40048b0b174e01bc04b8c6717e205247398539018e02741db85a5095e000c0cb40c780fe38d4676809718ce05241bc8f4d1d121aea04ece73007a05245f8839d08561ab47448a66812f031c5d3406f80fe38d46768009161602741858bf1029239cc1e183c5032602ac1b8842d00de2fcc6fc847e80ff025c650807f1a8e)))) (q (q (q (ReplayFast.packedGroup 6 0x309c0a38f0f05a635aa054c05300ba017c05487230e2e1c545a0863b0c9240cc37540a98eb61e6402e805f05860aec31d86490c7e1a9432180ab01521e9a055c49b05c21d92054c06100be14b429185530b2d026e0a38f0e813301640298ebb138d0166029805903fa07fc05680251c95016602f805d00a6099c668872b04b61d92029c05301720264603805b00c2017c6128c3b122e2b9a029c0590172026402d806100be30940568c070156014a04cc059015202b405582d70132026a054c059017203845ff80a91c061c4c7688e370046037454e8b59071d02a60548306813702e45ff805b00be2a2c02c809b0dea02f4389824e813702e404d40e180b203845838099813202e402e805b1809038602c8d3c8137016c02f8c2280b3026c05c80f108fa01644238155180e0a641c680e081e301642c68f830a72046c11580f1071a22640d485ca81e3018402d8c3a81c30a2405b40b98106026e3cc809b015f10f409b409b8ef60fc4235805d00c2016c02f87650f4e1d6c2958b41074e19a432040999a7a357471b407389e61eb2026c04d06ae01ca026c0730a6215f402686250d7e1a6424380f71e9206dc789404d8ae2013404c8ebd10e5026631286c90ca215c4026895d1d7a218a039c0790a62057404c8fc300063f1c0db80e500e615cc161862519121afc2ae867508460d744b8409980e63ccc10188de80e701e42988730809b06ec09482cb0a62080c2648e4900e6013404c800280e700ec16585311c9211b47e186250d7e1b2434c86510f3601cc4d8404d859614c401d8e4913b6189403c85310d7e1b2434c8651099e12d4039804d1db101ce07086c0809b3b3c1c84041859a2472019ce8b0245001600280a30866065a002c0070562001405180070866026a002c005086a04dc21a8433081604941858ed6800b001c05184330562026c02080a30866065c21a80070406399400289bb1e6e33e2002ccfd192a34040b28c5f009a303c019800519fe02e408c839f046201cc2ef8e811eea0b6440d40058a36317c67f8d01181e330c0028cfc8083001c1588433014610d400381970082026c0978125019626ea020c06316fe23e4020830b004d028e07b84350006028c0038487086e0ac421982d3166e03c4057853901062d640ab8cc918d61c4a078c437086616d422440af800e121c21b82b11ff210cc21a8351025a3b340ab86e90eb9028e1858ff8813704ac01d8858800f10d413c8103015e001c21b809b0ad20c4c308409b8a2207c2003c0af038609e400380a320d6026c09a82a70a72121413590490271026e00380a30a72121413c8cb1015e06a47938df501360f345748818814704d413c8007196202bc081843706a204fc21880f101460a241108c8e827f09e40038cb1026a02bc2d1813f01e2028e71082890146076c00186f3053d04fe003827908f2121c09a8003027e3c9c5ce82a6827f038c7b482a6826b040c0038279026a15a209cc437086616d2003c0070b3a02bc1498361024604e42188e7915b22b742f48605056a180c093829d07b603644e885fb061208745428ad103d23a4473e4139824602bc2ce8ecd0b36040c1a88139079a076c54882b4827302bc2ce8ecd02060d442b1827905ca06f44e8828901060f22057c435015d04b643f8ff8815f09e41478279025a166c2b48539020610dc5498ed70d6e04d415385bb01e2000c5ce8c170a2203e41b28167015d04d65498e2d205e131a098cdaf1b720da45e8412d885a04c40f885bb086610dc09681cd20d504b60968190826310dc3c9410384f22ca413c81030ad214dc0e287f31655040e15a813104f204d4091829d047e0a4c0818b290bd227442fd830900c239e45f881e9024e01dc748823501b239f42e283d30a9d04d611f858d0a6e07147bb4131886610d421b827909de0ad41498123053a0c242f485fb03d208d45948afb1cf20a040938f7303aa068c007412d802e05da095c1590271048613e8fa5037e3bda085cbe10aba0322043c0850aaa021a083c1b7191103ae09f8505200903a607487b10f9205d43e740e9841a0d6441740e1858e14c431681351f55037e297869908de0c8c24587f081b706f411740d582c21712069cb23024501be296806e819f0ee425e8f6c819b14d41a440458af20112064c46f067d006e00d8428818f121c19740c388c63e5a05fc01d08b902f60b58dc2817714a43f140578cea19f402b40b383ca0022057c5471a0a0d7c69b81e11ab1019e1768066814b1cc404cc43500f1025e282900281270b4c5dc407f896e19143c8407b8a7e1bfc3718d2680e330740f18b6e80df07bc1c9406ba04a2ee2034c0cb00e1019e0e9800880af105422a404b85da0022023c4eb188d0116163825b0efd00de7788a4c805b0d7401582b5077200b4004829300ca019c02c806300d230dc5e18d651b3a33640598239006e32b46d1816101b240fa01bc0a7014a0d742a8402d86ba00b2017c2b51ed900b60158c2b1c7a029415a83b880570d74015843d005d00ae0158547005900ae015826715ca37a45438be6805b362c5e981e71a6d00ae21e85371cfe39d425e8c57022e341405e400d9482123c526400980d635340068d47174e00ac676806f001201146fe85d7202e352c1f1816c801b00346338ba7009600ac676807b1a9201bc0048d4f0f12) (ReplayFast.packedGroup 6 0x145c51d407389ce080c2b8804700e600ec49b897911460a4451982731a822fb46e48b5b1c761afc35e84910c7618cc7f882950a2e07da039c09b05ba18943648651008e029c0398dcf01422612053c85b114240343dd40a182ea1cd204dc01f008e0294049c0871359011e10280a1058a254c02384f312fd011e05082c5008e25e41028953013600ec7e1809312f50286102804710da228c27988a9007618947e186bf036e1a643cd88a4808f081405084e7014e0b1443680471151029e4a9804712fd028604d8837058a233204dc2c30596216a049c6250d7e1a640db879b12f2139c466409185861f7a045c5290972041c7e140879f8e2f7c043801f086a03ea043cfc3038a0aa42938279183e069c61682b5081231c42b48e131f323ecc16784f5032a022a042c435003d01de0c780830a72100c1688ac902ce21d202dc2c118c9015e1988c1480a311f429c8083071a0cb41e7404f905604dc00f8055012501262478056807f000c00f8010807b07ac1d8403980722352009c4810026100c1e640398a5a2632019c56b0cc9000600085b8805b000407e40218a0e00b200fc00f026d005e074804d10b1003e00b800f061609e4001801f004200cc5ce8cdd139a009a019c00f0616000c13c801700660d9400f803e804309e40018021006702b4199836320450086185801f1e9e005413c8365097a114400380690e31007e13c8003056a034c15383330155005e007830b04f2000c00b801d0042007c2b184c503622bfc0d5836514c202b40508333000e099414f82ab066d007e010801d002e0c2c13c8003003e27bc1a98ddf0ad2048c18481e9047e181a00fc021061610b42b4828d017e034c09189d116a60c240f48add122e17145d8841704a200ca007c03d04f2003c0918a92801f00f418982790006003c15a8568801f00041808023003e009413c829d15260acc2fe85e90bf62d4c184891706663dcc09381e9001e40040b080d903460a242e285e7043200e40f685c102121a1a01ec0490006245c04d8049053a00f413c800305260ccc1b284ef00b602ac6fb8f6d09fa355c1248cb9179e013c0b28130809f013c0988dbb1ae20f7c39c86210c3e37f427480510209016e001804906660d94277809b053a00f413c829300b602442b484fd049201dc5348d87179607946aa407786d21c745d48bd1167605941eb8bd301ae2ecc39c81a30c3e07542748b8f018a1bd45db405b800617a418489d103d207c403b83eb01aa049a024c279054e0124091803e80930d9409180ad1fd900f604d800307c62a24055803d007f09e42b484ff054d00f600180a714d2029c1f1800301362a240558279007a00fc02d816b009202140348021098a3bcc7bf408580062a94115405b807e026c1f18003173a2a24055827900920a2417d85688093026c1f180030156012201fc09b07c6000c055803f00930a7413c805b170d00fe04280030136029c13c83e3007a00fc02486d701560aac14481c30d2a016c2188e4b08ae111425285270556069441581010e61021605383e30e8501260798bdb1852053c24484a8807f005400b8b9d02d63dfc08f847d138a12b40cc403d84f200f40b58049002a00fc5ed811e809300f40b5870307c6000c54480ab055609e471983bf075e3d24024802100d2020c55540698ad212f40e5403d87c6000c5ce8a89015609e405c8069010a00f41448f5f0ad20924043408584f20aac00183e3015602e40348b9d01c6009c01f8f4880d30f8c0018a8901560aac00b81d71c6601a41df87a5010a169c0cc40b989fa2a22042c0bf02a20212055c123061227440f485e900ee049c0b08ea90b8901de75c86d300ee1712053c0cb01a2029c054c5bf0245029e05382790006245c15340a781522a2204dc09b014e2a2415a80a984f240ba053c2790545026e50a82b5013602a42878365014e033c70340a9942a0ad4076409b942a0ad413c85131e16145203fc5290a7e01fa04cc24d1c86376c67189f8811f10942cf8fd680e701cc0b98171134d01ce3f581751021017e0e389ac80bb39d40f9851280b70f8c048405780ae0cf43478af480b318e434e86a680a714b469440018002014c16e86250d7e18ec02c40538002014c2bf85710001014e3b286bf0d56410c3ad80010d7e014c316805b00be139c7e181b70e560b0c10a852d0f4d014e00084e70c761d6c02e80530e21017602e805f05860af4139874680a7017402f82be8003000403987648003014c04787ad000210ec391400180a6023c000805d00be2b843068e9916821c52047c0010592017402d805f04b6026404782130b2204f4309864f0d81026600081710df1023e2e7864d0d810006000870a80c315b40fc40538f4e01cc029805980ba017c3ad8b410ec9014e030805f0c7e1a9457185250f461eb404b879e80031eb4039843b00020aac000805900ba018402d8c3301363352000c75b00a6016404c82d300ba018402d805f1682190c66d8c3b168e1b9c0a3814318f234240008e1d0e8d000602e805f16821904340806100021cfc2298f3f0e75000602e805f16821904340863d0c6a04a4030857900021c8c2298f3f0e3d0006139808f000202a403c849b083609d2054ce4f0f4d026602e80610e2e1d343b0873305863ac4320868108a63cfc3af405980be02a404c805900b6)) (q (ReplayFast.packedGroup 6 0x1afc34c808b1f8606dc05d8a0e802700344fb800d002609e417386250d7e1a64842808d1f8606dc26784b50ad1004e13c8013002e2f7400682e70c4a1afc35586991da615ac827834b0cca003c51083ad1e7228b4390879b074206dc28f83ab0416062a009c00d01f2189435f8699036e1e6c516400d82ba003401f8435002e009401a86250d7e1a643558279065a007429c802708063dac00780131175009e00b815d0c4a1afc34c86ab04f200fc21a800d065a00740128035175e3f1c2b58079004d00d619680230912020c0288f4101720c540174025804a10d413c8539051e2ebc041857a803b14a425c879b036e0a3c4388bae801b057401f843504f2005c31286bf0d561a64006852909721c843cd8317036e21c4426801d15763dcc153401d84f214e42bd8fc30aaa119c53b8241054d004e2b88827199628b2006c57d002e057431286bf0d3200fc0098035086a1b2432885390ad6003400e85432106009c2c888bb1fe60132013d0830d92194476984c90b8e40b463888bb1d7e263200ec03f001a100c24080170a72018c70083c6801b15f400b803f086a057431286bf0d32004c01a804b003a02040138017007e10d42be800d1c2e11ec2da8ffb1f8d003603c86250d8e1a4c006401d802e00fc21a857d02ba189435f8699002600d436386930a72018c0cd8079008211ec006c01d0f82293400684a0803b003c31286bf003a3f1a020c5390336386c1e88e17008a10142da82a900822f62031c371007d013640689731d7e268a01ac36704f214e41cb8203099204a404180b717ba0aa40268499080637bc6b7831700ee163470b8f8307160db4013828901b63c3414c822d157602c413f850d006a134c0868c70806b1d4c038803500ea178c33883f507b20ae2026c2a9010627442664013807e10d400b86250d7e1a6429c84c900ca018c3f981db002606dc4e8879b0dee1d5c3cb900d0ec63f1c75080b51bb9007607286750f5628b200bc01d002e025431286bf0d3201343cd890a809b06dc7e1401d809a005c04a84c9007e3f0c5ef80bd17de072c16782cd003a10041548c4b087e300a05ecfc305523f541524017802e0134019c439007d005e83084c90ad600fc00b84990c4a1afc21a80790189005e01f80170872236200bc017120602f483088d50c4a1b2432882df007e10d447b84c91c7608dc39a80c10dba0f7c0af86bd0d7e1a640b785710066100c38d8731017e167c007815300263dac7c08027033a242c390841d06360c9c13b8729000102f60ae80bd0c4a1b2432886bf04f203244d280df1335032606480df0445032619c8968806713247754017802e00fc21f86250d7e1a6401980c9105e404443940c98066210431283350d9103167758664802f4184264804d11b2005c39a4033a0c2189435f84c91dd600cc34c8471018a1f34808880c818b418431286bf09923bac0198471134a1b243288171092a0b8a05fc4630e6102f621f803e817714bc1d9408d811a0ad205cc2891f25019e149806714b102be01280be815716d483540a1822607ac05a8712813315942a48b16812f001c512405f82f620aa025c1bd109901161fe82fc807704dc2728a15097e12f4544401188f6003e008800f135900460558002801f003c51e803b0022025c47d80ab002210dc02582dd014200ec21d8079012e017c07584bd0a0a0b1c0228f050a7a19242818099164e3c22055c43d0021012e050893a8077028449d8a3f03a600ec47d80450a7e290201dc011015600ec050804b0b12112a055c00f147902860088061887a007a007c011015e01841b3800f1275018603088fb0ada0044030843701423c147658a190c9201e42218699080e04da030c01105ba0a4c03089ff05a610f401d80ab026e004440b80550b0e2ee2055c123189901861cb806108d600442398441146d018600884370af228641918061058225f2050c53111f501ee07284ca8023291405584e7147a02e45208a4500f6004431286bf0d3202843cd40b9948a15c405586250d7e1aac34c803b01762902055ca4500f618943648651135a23ec4ae897c814f0b0427040a1836e00ec4ff8279003e2bbc06f8a1880f7291403d80950c4a1afc34c8fc3036e1e6c520407b947a25f452286250d7e1aac31d807b11f629040f782b70006014c49d8a3f01270aa4010407b89ce2912023c32309a2032201dc0a1087a00ec00f8003008e137402740618ada14bc0308de1129a37cc2e6855f0641011e21b8003026e01ec02388a31352204c50b817100aa039c08888ef1f91011e21b8137008e024c08088090d362052049c437000604dc049886d134a263c4d54093812605c44534093826e10dc02382e10c921a6404988930e4a2292049c137086e015402382e10c96180408880e7143101ee01d8a45014e007c0498097147e24ec03d8a40814f10f4050c03b1489026e001801f0a2627c2049c03b01262912015c1b70055024e21e803b0126026c76d843302d1026e0498343088208f2049c003135a00ec0498a45086e2862049c8fb0ade3be4765403b8076011c0498ef90e61024e01f8343087e08f2039c435007d00ee01d80730c4a1b24328897d0126229c75f881680e700ec023873100e608f421f801e807701cc2738047007624dc4bc8163000638ec3f08ff101361cc421f88968137) (ReplayFast.packedGroup 6 0x5e00b800c803700bc00d800c803f005400680070a6e136c0e28073009a00f4114401b80e6014c00bc1ef0049005600380150116007401c80330ade005c0124015803a00e401f8045000e007c0128015006e017c017801b036e06ec2608080803701bc0064015804a018c03d80390ade00fc23784c30cce404c02d869d0cf20954038817b004e012c00a81c501020c8c00d841f084100562b7846f0cce19e4261869d002a3d2400980e500360102025c2550ade11bc333867909861a740db80151e92004c072810b008301040408147197901160128039008a01e41588439009d011616082d3000e01ec1588b350d9605bc605404181860254007401780ce016a003c017008201dc293803f000e012c0238011008a07142d280cd0b6a3c2c21c809a809700e40198025016a03943f78044800f01dc00186ef00e6011411f83e5038a021c025872d004e151c02681dd000e01ea021c19f045d001e7e18033004205cc0e98cf31a3a2eac1778828800b0d5c21b8433000e028c04282b1032e01d45758004800f001c21a8437010a000c28a805104ce13746bf4005800e10dc0028433015500ee6708db9089a36d2003c437086a021426e8435086e001c219878f00da236a003c437086a021405c8535068a001c26e803a800f02ec26b8287017210dc0218289038a070415a8069000d02ee21a8437060a02e621b835701ee10d40428433081601b4158819700ea33fa05ac07b02e204ea02fc1bf010215b429c8039004a018c05a802708ea017c0238dcf0082118436c40b5804a018c0418539007e02e474c80bb016a061c1158123072902d60de8083091214e405a8b5881770a647868f8f108d02e63238083091214e401c803f004a2a6c6e7825502de017c7f080db16b2009c05ac9c5051241fc02740b197a209745c740a986d204da02ac055026d003e22c800e814f116c00740a5871a003a04bc47d001d025623b800e808f1634007401b8a5e011a00ac015003502462b28b688117022c219801d08e200ca045c03308da009a044c48f2095019e0b8807a8003000403340818002295202fc00100bd013e000804e80f7000441540778002048203ac001025501ce0008a5880e3000465d406d800206d2032c00101e9018e000818080bb0004036405180020e6a026c0011a0901160008ef68083000413e403f80021eba01cc001138100de0008a128067000445f402f8002243a013c001149d00960008990804300044a5401d800228c200bc0011f49004e0008317064629540e2831d05020bfc02e400d8002296a003c4350a263b1a000c07300020d7401f4001806601e4000800d188a1cc44e189088003001c019800109ce189436286bd0d4618cc009890b002e38344624013802626346a089468027189436286a300f214b40098730802f1bfc46040138dfe2452003c03300260004003827905523f1c0728017003a00841e5800e804300fc01086250d7a372c35f86750f5610bc510401d80263f1c00b80ef00020aa4003803309122dac57f802e802f004c01f8001055200847e380e5000e139c01986250d7e19d403c856b20c619947778e591e0e1eac007858d1eb20a82009c0330026149c00e80a5007d004e00980010066005c22f84e7061d007600084e720c1005e22f84e70c4a1afc2b5848908f6003c00b86950cc9005e666803680270004273803f0c4a1b2432886bf006615ac009843500f21a54332803706d600e4631895d1081004e019857d0026245c2da851c8027004c00084e7000e0224019857d0b6a099c05485a48027000401f80330afa004c23a837d03e1004e31286bf09ce15ac03980790d5600fc377833b1ad20dfc00986650d92194400b836b003a26144698b9f0fd100764ae8736802f00fc37784e70afa14b400b88ff11ba1f4c80688d0802f1bbc29f840d08e9004e2c988df11e2255a006c4e7000301cc0008013001a20ec00b801d0e62004c0008471116d00760008a24802f3bac006c00114a600cc0098017004a189435f80010afa22dc013841b001a003c00e85b520f2385c60f401d800222dc23686250d7e15ac043801c804f005c0098001012e009600086250d7e18ec2b588b7128a11b44c482c50fda3f1200ecfc51311005e0008a468027005c009808d007e00042be86250d7e19d452987a1131200747e18fc717be0aa429981a7037a039407780ff04163db42a3850d1ce2308200ec001128a35041ae8a508027004c0198001003a189435f863b0002294c15b8906803b294c4838945012214cc03c40178002005c20c86250d921944000801d1371005e00080171372029c009401d9536004a00bcc1f000200fc00b8f39018e004c4dc800105821cc40fa8a24802f307c3128ed3000215ac00e8a01002d007601f8c1f0c4a3b4c000856b087e268400bc5c70002004c16089b8802700044c4400d8c4a1b1c34986bf0cfa19d414b40078392045a000c00d012a005c0038000801b003400084c90afa001400b400182ba00340098001003a00944b4400180261894769800d099215ac60f801d004a283c00085c70582266a000c6250d7e1a64390831b064e1e6c2b886bd001a10740d082771336189436486510d7a372c7138dcf153638ec1ef80c102be08dc3bc8000804b189435f86750d3215f4085807b0175007600680130c4a))) (q (q (ReplayFast.packedGroup 5 0xbe00a8c54805b0054232402b802a3cf2013c0151df5009600a874a804700540cb4021802a099a000c5890001007e2c38000803b005426f40178512000a003c015000d004600a8aa6801700042c48002801302c466f80a90075000e0008061000210f4004825f001600140018d8d002e000472081d9011e3852001c00904be2ee4001800b0152363c6c98a7d09f602cc6bb400984be2ee4001800b03be002400e8d8d0152004200ec25f000a002c0ef80179b261b4413140119b1e29f4035400b800213cc1698017001a003c0018cc9181600440048241001630ac27d8d92802300040018047015a027c0068d9300d610441338d8f04a600442c28dec8033074c3ee4017802e0064006848f1039006e00a82d2802f364412181af1afa005c0044019800213cc0068cc905a6302a00bc1e517810056279800080270184000400f887a0002006c43b0001002e5dc8d2b03ce35da003c141032d0006002800f000200cc16280248003005400780030b2a007401f8007004a0b0c01783ad004e005c01b800b016e1cb40118081002600047e18fc7036e03946928426800300841ad80008017005401f801d001e165401282c3005e0eb40138017006e0aa403d802104e615e4005848f0112146428081890b9205e41f783250632073c0e8802c801700540078003004a0b0c01783ad004e0aa4010803f003a165400b8037000e002c011801900ae004c04082ad06c201ca005c015001e000c01282c3005e0eb401382a90042025c01f801d0b2a005c046800b0f020204006806500fe0d74039400b802a003c01282c3005e0eb401f801d0b2a009c00b859f05e60ba4178800b00fa006c26d8a3908963f3c60a401b80f602041aa8065178e043c6c1828903ce34ba00bc08d0006122429c8c4d0106012400b800b016d005e05282468017023482482f305e2002c1448042801f007c0138079002e00742b78015000e009400d80330b2e1984321867b022a004400781131d6200847e38bdf11cd006e012801f00f2005c00e856f002a001c2cb8643003602340418c4d005600847f880a11d6100ae01f80031f860aa401a80b68037007c00d8025002a00bc006805d03de3f0c1548bdf01321b7a00dc017037e007c03c801d0ade001c31c86a5002e005400186ef0035007e1d68014802f00dc006801d002e0204003856f08de016200bc01d0ade001c01b846f0c721a9400a801f007200bc00b800300363754283802a8073001c00e856f006e11bc2cb85cd002a136c0e280731f8600847068024803f09540068007003a15bc01b846f0c721a942cb8643002a000c00f802f0036009415b80930041) (ReplayFast.packedGroup 3 0x54726848c800b003c001800d002a0044012801f02461694003854d06c200340118027000a009401a85031936392c0188032800f00340128011005200540028035000e1534048828f0be200da014c003001a008c00f8013005e00a40168a93005500b6112814c8057000c0068023004a004c017802917ba0054016854d0056052c14480ef004e24bc11381ad1f6d00ae0068015005a004c00880af03b23d6a014c00300460054141828500560d847ae802d005100de6d28da901522f22018c03102a900d625e800d002a00940098011024615342818091205d00a603e80288067002405340119c8e004200ac0151991)) (q (ReplayFast.packedGroup 2 0x4c00e80050002003410f8c3d18f632cc68584f1158204cc08e400d802600746af4009800e004c00e80171abd001e009801b1eb500160078013003601545e440038506000a000c00300020014256809c800b00d40068023000a122404b8145001e36842518008800b004c014800d002a001472080030022) (ReplayFast.packedGroup 1 0x160004002801300361234091800309b10016009801b158e048c7164001800e004c00e80050002354c00c88248003002400380210406))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26037 : (runProg 6 (evenMask 217) (s26037,get4 s26037 0) p26037).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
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
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h31 h52 h56 h63 h64 h68 h76 h84 h90 h93 h94 h99 h107 h108 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u105 := (R u108 (R u107 (R u99 Z2217 99) 107) 108)
  have u111 := (R u108 (R u107 (R u99 Z2220 99) 107) 108)
  have u123 := (R u108 (R u107 (R u99 Z2223 99) 107) 108)
  have u75 := (R u108 (R u107 (R u99 Z2224 99) 107) 108)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s26037 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4852 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5732,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2061,Z6921,Z2061,Z2061⟩,Z3434⟩,⟨⟨Z292,(R Z4998 u117 117),Z292,Z292⟩,⟨(R u121 Z1277 121),(R Z6028 u68 68),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2388 126),(R Z7150 u52 52),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3739⟩,⟨⟨Z514,(R Z5294 u117 117),Z514,Z514⟩,⟨Z1659,Z6380,Z1659,Z1659⟩,⟨(R u99 Z2658 99),(R (R Z7450 u28 28) u111 111),(R u99 Z2658 99),(R u99 Z2658 99)⟩,(R Z4068 u93 93)⟩,⟨⟨Z782,(R Z5566 u93 93),Z782,Z782⟩,⟨Z1879,(R (R Z6759 u68 68) u75 75),Z1879,Z1879⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7696 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,Z4560⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4890 u76 76) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1115,(R (R Z5771 u56 56) u120 120),Z1115,Z1115⟩,⟨(R Z2157 u44 44),(R Z6972 u28 28),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3503⟩,⟨⟨(R u71 Z322 71),Z5029,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1390 u75 75) u123 123),Z6120,(R (R Z1390 u75 75) u123 123),(R (R Z1390 u75 75) u123 123)⟩,⟨(R (R Z2477 u44 44) u64 64),(R (R Z7217 u28 28) u75 75),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3783⟩,⟨⟨Z647,(R (R Z5451 u56 56) u120 120),Z647,Z647⟩,⟨Z1726,(R Z6488 u52 52),Z1726,Z1726⟩,⟨(R Z2741 u61 61),(R Z7503 u31 31),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z4224⟩,⟨⟨(R u1 Z819 1),Z5611,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1929,(R (R Z6797 u31 31) u68 68),Z1929,Z1929⟩,⟨(R u126 Z3202 126),(R (R Z7761 u28 28) u52 52),(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R (R Z4684 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4934 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1161 71),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 Z2280 108),(R Z7029 u52 52),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3595⟩,⟨⟨(R u7 Z342 7),(R Z5208 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u62 Z1504 62),(R Z6212 u75 75),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u121 Z2542 121),Z7295,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3860⟩,⟨⟨Z679,(R (R Z5491 u56 56) u120 120),Z679,Z679⟩,⟨Z1753,(R (R Z6564 u28 28) u52 52),Z1753,Z1753⟩,⟨(R u63 Z2839 63),(R Z7586 u52 52),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4344⟩,⟨⟨(R u90 Z899 90),(R (R Z5650 u56 56) u120 120),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1966,(R (R (R Z6845 u28 28) u68 68) u111 111),Z1966,Z1966⟩,Z3323,(R (R Z4747 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4974 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1210,(R Z5918 u31 31),Z1210,Z1210⟩,⟨(R u62 Z2351 62),(R Z7073 u31 31),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3663⟩,⟨⟨(R u65 Z430 65),(R (R Z5244 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z6292,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨Z2602,(R Z7390 u52 52),Z2602,Z2602⟩,Z3883⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5529 u56 56) u93 93) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u107 (R u99 Z1805 99) 107),(R Z6713 u68 68),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7646 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4443⟩,⟨⟨(R u20 Z971 20),(R (R Z5690 u56 56) u120 120),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u71 Z2007 71),Z6890,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3376,(R (R Z4814 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4860 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1080,(R (R Z5740 u56 56) u120 120),Z1080,Z1080⟩,⟨Z2074,Z6932,Z2074,Z2074⟩,Z3446⟩,⟨⟨Z296,Z5005,Z296,Z296⟩,⟨(R u90 Z1328 90),Z6052,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u126 Z2394 126),(R Z7173 u75 75),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3754⟩,⟨⟨Z547,(R (R Z5304 u56 56) u120 120),Z547,Z547⟩,⟨(R u1 Z1678 1),Z6408,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2700,(R Z7455 u31 31),Z2700,Z2700⟩,(R Z4108 u117 117)⟩,⟨⟨Z794,(R (R (R Z5574 u56 56) u93 93) u120 120),Z794,Z794⟩,⟨Z1897,(R Z6767 u68 68),Z1897,Z1897⟩,⟨(R u108 Z3117 108),(R Z7725 u52 52),(R u108 Z3117 108),(R u108 Z3117 108)⟩,(R (R Z4580 u56 56) u120 120)⟩⟩,⟨⟨⟨Z35,(R (R Z4899 u76 76) u117 117),Z35,Z35⟩,⟨(R Z1124 u94 94),(R Z5779 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u108 Z2173 108),(R Z6980 u52 52),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3521⟩,⟨⟨(R u71 Z330 71),Z5034,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 Z1421 90),(R Z6136 u31 31),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2495,(R (R Z7249 u28 28) u75 75),Z2495,Z2495⟩,Z3801⟩,⟨⟨Z652,Z5459,Z652,Z652⟩,⟨Z1734,(R Z6500 u31 31),Z1734,Z1734⟩,⟨(R u62 Z2777 62),(R Z7520 u52 52),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R (R Z4241 u56 56) u120 120)⟩,⟨⟨(R u65 Z845 65),Z5626,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1951,(R (R Z6816 u52 52) u68 68),Z1951,Z1951⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7789 u31 31) u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,(R (R (R Z4712 u56 56) u117 117) u120 120)⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4955,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u71 Z1169 71),Z5841,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2302,(R (R Z7051 u52 52) u75 75),Z2302,Z2302⟩,Z3615⟩,⟨⟨(R u71 Z363 71),(R Z5224 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u62 Z1516 62),Z6236,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2560,Z7308,Z2560,Z2560⟩,Z3864⟩,⟨⟨Z689,(R Z5504 u117 117),Z689,Z689⟩,⟨Z1757,(R Z6580 u31 31),Z1757,Z1757⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7591 u28 28),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R (R Z4360 u56 56) u120 120)⟩,⟨⟨(R u90 Z910 90),Z5658,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1972,(R (R (R Z6854 u31 31) u52 52) u68 68),Z1972,Z1972⟩,Z3333,(R Z4771 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4980,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5968 u68 68),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u62 Z2360 62),(R Z7105 u52 52),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3677⟩,⟨⟨(R Z461 u26 26),(R (R Z5255 u56 56) u120 120),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1639,Z6308,Z1639,Z1639⟩,⟨(R Z2610 u122 122),(R Z7409 u52 52),(R Z2610 u122 122),(R Z2610 u122 122)⟩,(R Z3976 u76 76)⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5539 u56 56) u93 93) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1831,(R Z6719 u68 68),Z1831,Z1831⟩,⟨(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u123 123),(R Z7654 u31 31),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u123 123),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u123 123)⟩,Z4472⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R Z5702 u56 56) u117 117) u120 120),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u71 Z2019 71),Z6895,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3385,(R (R (R (R Z4823 u56 56) u76 76) u93 93) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4876 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1098,(R Z5748 u117 117),Z1098,Z1098⟩,⟨(R Z2081 u120 120),(R Z6937 u31 31),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3454⟩,⟨⟨(R u7 Z304 7),(R (R Z5009 u56 56) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z6068 u31 31),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u63 Z2409 63),(R Z7189 u75 75),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3760⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5419 u93 93),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z6440 u111 111),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R Z2716 u84 84),(R Z7481 u52 52),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z4195⟩,⟨⟨Z804,(R (R (R Z5584 u56 56) u93 93) u120 120),Z804,Z804⟩,⟨(R Z1920 u117 117),(R Z6779 u68 68),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z3191 62),(R (R (R Z7738 u28 28) u31 31) u111 111),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R (R Z4640 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4925,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1129,(R (R Z5786 u56 56) u120 120),Z1129,Z1129⟩,⟨(R (R Z2187 u105 105) u122 122),(R Z6993 u28 28),(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,Z3534⟩,⟨⟨Z334,(R (R Z5039 u56 56) u120 120),Z334,Z334⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z6172 u75 75),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2500,(R (R (R Z7262 u31 31) u75 75) u111 111),Z2500,Z2500⟩,Z3824⟩,⟨⟨Z657,Z5467,Z657,Z657⟩,⟨Z1741,(R Z6528 u52 52),Z1741,Z1741⟩,⟨(R u62 Z2790 62),(R (R Z7537 u31 31) u52 52),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4316 u93 93)⟩,⟨⟨(R u65 Z853 65),(R Z5634 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1955,(R (R Z6820 u31 31) u68 68),Z1955,Z1955⟩,⟨(R u126 Z3303 126),(R Z7817 u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R Z4734 u76 76)⟩⟩,⟨⟨⟨Z159,(R (R Z4963 u56 56) u120 120),Z159,Z159⟩,⟨(R u71 Z1175 71),(R (R Z5854 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2318 u61 61),Z7056,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3619⟩,⟨⟨(R u71 Z370 71),(R Z5230 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1600 u93 93),Z6248,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2585,Z7332,Z2585,Z2585⟩,Z3874⟩,⟨⟨(R Z701 u94 94),(R Z5511 u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1761,(R Z6600 u31 31),Z1761,Z1761⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7596 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4384 u93 93)⟩,⟨⟨(R u20 Z922 20),Z5664,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1976,(R (R (R Z6881 u52 52) u68 68) u111 111),Z1976,Z1976⟩,Z3351,(R Z4778 u76 76)⟩⟩,⟨⟨⟨Z269,Z4985,Z269,Z269⟩,⟨Z1235,(R Z5984 u68 68),Z1235,Z1235⟩,⟨(R u62 Z2367 62),(R (R Z7128 u28 28) u31 31),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3696⟩,⟨⟨(R u90 Z476 90),(R Z5264 u117 117),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1650,Z6332,Z1650,Z1650⟩,⟨(R Z2635 u52 52),(R Z7421 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R (R Z3996 u76 76) u93 93)⟩,⟨⟨Z770,(R Z5546 u93 93),Z770,Z770⟩,⟨(R u108 (R u99 Z1846 99) 108),(R Z6732 u68 68),(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7680 u52 52),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,Z4524⟩,⟨⟨Z1038,Z5711,Z1038,Z1038⟩,⟨Z2041,Z6900,Z2041,Z2041⟩,Z3412,(R (R Z4834 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4883 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1103,(R (R Z5765 u56 56) u120 120),Z1103,Z1103⟩,⟨(R Z2105 u43 43),Z6959,(R Z2105 u43 43),(R Z2105 u43 43)⟩,Z3471⟩,⟨⟨(R u7 Z317 7),Z5016,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1365 u28 28),Z6100,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2454,(R Z7203 u75 75),Z2454,Z2454⟩,Z3776⟩,⟨⟨Z625,(R (R Z5440 u56 56) u120 120),Z625,Z625⟩,⟨Z1717,(R Z6460 u31 31),Z1717,Z1717⟩,⟨Z2725,(R Z7492 u31 31),Z2725,Z2725⟩,Z4212⟩,⟨⟨(R Z809 u76 76),Z5602,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1925,(R (R Z6791 u52 52) u68 68),Z1925,Z1925⟩,⟨(R u126 Z3195 126),(R (R Z7746 u28 28) u52 52),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R Z4663 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4930,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1141 7),Z5821,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z7000 u28 28),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3589⟩,⟨⟨(R u7 Z338 7),(R (R Z5048 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z6188 u75 75),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u57 Z2512 57),(R (R Z7285 u52 52) u75 75),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3835⟩,⟨⟨Z670,(R Z5484 u117 117),Z670,Z670⟩,⟨Z1749,(R Z6548 u28 28),Z1749,Z1749⟩,⟨(R u126 Z2818 126),Z7567,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4332⟩,⟨⟨(R u20 Z868 20),(R (R Z5640 u56 56) u120 120),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1961,(R (R (R Z6839 u28 28) u31 31) u68 68),Z1961,Z1961⟩,⟨Z3319,(R (R Z7846 u52 52) u111 111),Z3319,Z3319⟩,(R Z4741 u76 76)⟩⟩,⟨⟨⟨Z194,(R Z4969 u93 93),Z194,Z194⟩,⟨(R u20 Z1187 20),(R (R Z5866 u56 56) u120 120),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R (R Z2344 u105 105) u111 111),Z7069,(R (R Z2344 u105 105) u111 111),(R (R Z2344 u105 105) u111 111)⟩,Z3653⟩,⟨⟨(R u1 Z398 1),Z5240,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1604 u127 127),Z6272,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2593,(R (R Z7360 u28 28) u52 52),Z2593,Z2593⟩,Z3878⟩,⟨⟨Z705,(R (R Z5517 u93 93) u117 117),Z705,Z705⟩,⟨(R u107 (R u99 Z1793 99) 107),(R Z6680 u111 111),(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨(R u57 Z2940 57),(R Z7632 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z4409 u56 56) u93 93) u120 120)⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5670,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u7 Z1987 7),Z6886,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3359,(R Z4782 u76 76)⟩⟩,⟨⟨⟨Z288,Z4991,Z288,Z288⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z6000 u68 68),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u126 Z2380 126),(R Z7139 u31 31),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3713⟩,⟨⟨(R u90 Z486 90),(R Z5288 u117 117),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1654 u94 94),Z6356,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2646,(R (R Z7444 u28 28) u31 31),Z2646,Z2646⟩,(R (R (R Z4039 u56 56) u76 76) u120 120)⟩,⟨⟨Z776,(R Z5560 u93 93),Z776,Z776⟩,⟨(R u108 (R u99 Z1852 99) 108),(R Z6737 u68 68),(R u108 (R u99 Z1852 99) 108),(R u108 (R u99 Z1852 99) 108)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7691 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R (R Z4541 u56 56) u120 120)⟩,⟨⟨Z1047,Z5725,Z1047,Z1047⟩,⟨(R Z2054 u56 56),(R (R Z6915 u52 52) u75 75),(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3424,(R Z4839 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4853 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1076,(R Z5734 u117 117),Z1076,Z1076⟩,⟨Z2067,(R Z6922 u28 28),Z2067,Z2067⟩,Z3441⟩,⟨⟨Z293,(R (R Z4999 u56 56) u120 120),Z293,Z293⟩,⟨(R u90 Z1316 90),Z6032,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u126 Z2390 126),Z7158,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3742⟩,⟨⟨(R Z515 u43 43),(R (R Z5295 u56 56) u120 120),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u1 Z1666 1),(R Z6392 u111 111),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2661 u123 123),(R (R Z7451 u28 28) u52 52),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z4080⟩,⟨⟨Z783,(R (R Z5568 u93 93) u117 117),Z783,Z783⟩,⟨Z1893,(R (R (R Z6761 u68 68) u75 75) u111 111),Z1893,Z1893⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7697 u31 31),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,Z4564⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4891 u56 56) u76 76) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1118,Z5772,Z1118,Z1118⟩,⟨(R Z2159 u44 44),(R Z6973 u31 31),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3510⟩,⟨⟨(R u71 Z324 71),Z5030,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1391 u75 75) u123 123),Z6124,(R (R Z1391 u75 75) u123 123),(R (R Z1391 u75 75) u123 123)⟩,⟨(R (R Z2480 u44 44) u64 64),(R (R Z7225 u52 52) u75 75),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3784⟩,⟨⟨(R Z649 u93 93),Z5454,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1729,Z6492,Z1729,Z1729⟩,⟨(R Z2744 u61 61),(R Z7510 u52 52),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z4227⟩,⟨⟨(R u1 Z823 1),(R Z5613 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1931,(R (R Z6804 u52 52) u68 68),Z1931,Z1931⟩,⟨(R u126 Z3207 126),(R (R Z7768 u28 28) u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R (R Z4699 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4935,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1163 71),(R Z5833 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 Z2285 108),(R Z7040 u75 75),(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3596⟩,⟨⟨(R u7 Z343 7),Z5212,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u62 Z1509 62),(R Z6216 u75 75),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u121 Z2547 121),(R Z7297 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3861⟩,⟨⟨Z680,(R Z5495 u117 117),Z680,Z680⟩,⟨Z1754,(R Z6568 u28 28),Z1754,Z1754⟩,⟨(R u63 Z2840 63),Z7587,(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z4348⟩,⟨⟨(R u90 Z907 90),Z5653,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1968,(R (R (R Z6846 u28 28) u52 52) u68 68),Z1968,Z1968⟩,Z3324,(R (R (R Z4748 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4975 u93 93) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1222,(R Z5956 u68 68),Z1222,Z1222⟩,⟨(R u62 Z2354 62),(R Z7080 u52 52),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3665⟩,⟨⟨(R (R Z436 u75 75) u105 105),Z5248,(R (R Z436 u75 75) u105 105),(R (R Z436 u75 75) u105 105)⟩,⟨(R (R Z1632 u28 28) u64 64),Z6296,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2605,Z7398,Z2605,Z2605⟩,Z3884⟩,⟨⟨(R u7 Z720 7),(R Z5535 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u107 (R u99 Z1808 99) 107),(R Z6715 u68 68),(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨(R u121 Z2958 121),(R Z7647 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4456 u117 117)⟩,⟨⟨(R u20 Z973 20),(R (R Z5695 u56 56) u120 120),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z6891 u28 28),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,Z3380,(R (R Z4819 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4862 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1082,(R Z5743 u117 117),Z1082,Z1082⟩,⟨(R Z2077 u120 120),Z6933,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3449⟩,⟨⟨Z297,Z5006,Z297,Z297⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z6056,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2396,(R Z7176 u75 75),Z2396,Z2396⟩,Z3756⟩,⟨⟨Z548,(R (R (R Z5307 u56 56) u117 117) u120 120),Z548,Z548⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z6412 u28 28),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2706,(R (R Z7459 u31 31) u52 52),Z2706,Z2706⟩,(R (R Z4111 u56 56) u120 120)⟩,⟨⟨Z798,(R (R (R Z5578 u56 56) u93 93) u120 120),Z798,Z798⟩,⟨Z1899,(R (R Z6769 u28 28) u68 68),Z1899,Z1899⟩,⟨(R (R Z3119 u122 122) u123 123),(R Z7732 u52 52),(R (R Z3119 u122 122) u123 123),(R (R Z3119 u122 122) u123 123)⟩,Z4584⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4901 u56 56) u76 76) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1126 u94 94),(R (R Z5780 u56 56) u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u108 Z2175 108),(R Z6983 u31 31),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3525⟩,⟨⟨(R u71 Z331 71),Z5036,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u90 Z1424 90),Z6148,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u108 Z2497 108),(R (R Z7252 u28 28) u75 75),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3803⟩,⟨⟨Z653,(R Z5460 u117 117),Z653,Z653⟩,⟨Z1735,Z6512,Z1735,Z1735⟩,⟨(R u62 Z2780 62),(R (R Z7522 u28 28) u31 31),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R (R Z4243 u56 56) u120 120)⟩,⟨⟨(R u65 Z847 65),(R Z5628 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1952,(R Z6817 u68 68),Z1952,Z1952⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R Z7796 u31 31) u52 52),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩,(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4956,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z5844 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2308,Z7053,Z2308,Z2308⟩,Z3616⟩,⟨⟨(R u71 Z364 71),(R Z5225 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u62 Z1520 62),Z6240,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2566,Z7309,Z2566,Z2566⟩,Z3866⟩,⟨⟨Z691,(R (R Z5506 u56 56) u120 120),Z691,Z691⟩,⟨Z1758,(R Z6584 u31 31),Z1758,Z1758⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7592 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,Z4364⟩,⟨⟨(R Z913 u84 84),(R Z5659 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1973,(R (R Z6861 u52 52) u68 68),Z1973,Z1973⟩,Z3337,(R Z4772 u76 76)⟩⟩,⟨⟨⟨Z247,Z4981,Z247,Z247⟩,⟨(R Z1232 u120 120),(R Z5972 u68 68),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u62 Z2362 62),Z7107,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3689⟩,⟨⟨Z462,Z5256,Z462,Z462⟩,⟨Z1640,(R Z6312 u28 28),Z1640,Z1640⟩,⟨(R Z2611 u122 122),Z7412,(R Z2611 u122 122),(R Z2611 u122 122)⟩,(R Z3983 u76 76)⟩,⟨⟨(R u71 Z745 71),(R Z5543 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1839 u35 35) u44 44) u52 52),(R Z6720 u68 68),(R (R (R Z1839 u35 35) u44 44) u52 52),(R (R (R Z1839 u35 35) u44 44) u52 52)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7657 u31 31) u111 111),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4501 u56 56) u120 120)⟩,⟨⟨Z1023,(R (R Z5705 u56 56) u120 120),Z1023,Z1023⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6896,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,Z3386,(R Z4830 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4877 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1100,(R (R Z5750 u56 56) u120 120),Z1100,Z1100⟩,⟨(R Z2082 u120 120),(R Z6944 u52 52),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3456⟩,⟨⟨(R u7 Z305 7),Z5013,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1341,Z6080,Z1341,Z1341⟩,⟨(R u63 Z2411 63),(R Z7191 u75 75),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3762⟩,⟨⟨Z599,(R (R Z5427 u93 93) u117 117),Z599,Z599⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6448,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z7486 u52 52) u111 111),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z4196⟩,⟨⟨(R Z805 u76 76),(R (R Z5595 u56 56) u120 120),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1921 u117 117),(R Z6780 u68 68),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 Z3192 62),(R (R (R Z7739 u28 28) u31 31) u52 52),(R u62 Z3192 62),(R u62 Z3192 62)⟩,Z4644⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4926,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1132 7),Z5817,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z6995 u28 28),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3572⟩,⟨⟨(R u7 Z335 7),Z5040,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1455,(R Z6176 u75 75),Z1455,Z1455⟩,⟨(R Z2504 u111 111),(R (R (R Z7263 u31 31) u52 52) u75 75),(R Z2504 u111 111),(R Z2504 u111 111)⟩,Z3825⟩,⟨⟨Z663,(R Z5469 u117 117),Z663,Z663⟩,⟨Z1743,Z6532,Z1743,Z1743⟩,⟨(R u62 Z2792 62),(R Z7544 u52 52),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4319⟩,⟨⟨(R u65 Z854 65),(R (R Z5635 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1956,(R (R Z6827 u52 52) u68 68),Z1956,Z1956⟩,⟨(R u126 Z3306 126),(R Z7834 u111 111),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R Z4736 u76 76)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4966 u93 93),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1177,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1177,Z1177⟩,⟨(R Z2319 u61 61),(R Z7058 u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3620⟩,⟨⟨Z387,(R (R Z5231 u93 93) u117 117),Z387,Z387⟩,⟨(R (R Z1601 u93 93) u127 127),Z6252,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2586 u52 52),(R Z7333 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3875⟩,⟨⟨(R Z702 u94 94),(R Z5513 u93 93),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1762,Z6628,Z1762,Z1762⟩,⟨(R u57 Z2935 57),(R (R Z7603 u31 31) u52 52),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4392 u93 93)⟩,⟨⟨(R u20 Z926 20),Z5665,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1977,(R (R Z6883 u52 52) u68 68),Z1977,Z1977⟩,Z3352,(R Z4779 u76 76)⟩⟩,⟨⟨⟨Z270,(R Z4987 u117 117),Z270,Z270⟩,⟨(R u57 Z1248 57),(R Z5988 u68 68),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2368 62),(R Z7132 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3706⟩,⟨⟨(R u90 Z483 90),(R (R Z5265 u56 56) u120 120),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1651,(R Z6340 u111 111),Z1651,Z1651⟩,⟨(R u99 Z2642 99),Z7422,(R u99 Z2642 99),(R u99 Z2642 99)⟩,(R (R Z4033 u76 76) u117 117)⟩,⟨⟨Z771,(R (R Z5547 u93 93) u117 117),Z771,Z771⟩,⟨(R u99 Z1847 99),(R Z6733 u68 68),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u57 Z3020 57),(R (R Z7685 u52 52) u111 111),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4528⟩,⟨⟨Z1041,Z5712,Z1041,Z1041⟩,⟨Z2048,(R Z6903 u75 75),Z2048,Z2048⟩,Z3413,(R (R (R Z4835 u56 56) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4885 u76 76) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1105,Z5766,Z1105,Z1105⟩,⟨Z2136,(R Z6961 u28 28),Z2136,Z2136⟩,Z3472⟩,⟨⟨(R u71 Z318 71),(R Z5017 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1369,(R Z6104 u75 75),Z1369,Z1369⟩,⟨Z2458,(R Z7204 u75 75),Z2458,Z2458⟩,Z3778⟩,⟨⟨Z629,Z5443,Z629,Z629⟩,⟨Z1720,Z6472,Z1720,Z1720⟩,⟨Z2726,(R Z7499 u52 52),Z2726,Z2726⟩,Z4216⟩,⟨⟨(R Z810 u76 76),(R (R Z5605 u56 56) u120 120),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1926,(R Z6794 u68 68),Z1926,Z1926⟩,⟨(R u126 Z3197 126),(R Z7754 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4668⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4931,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1145 7),(R Z5824 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z7003 u31 31),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3591⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z6192 u75 75),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u57 Z2518 57),(R (R (R Z7290 u52 52) u75 75) u111 111),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3854⟩,⟨⟨Z675,(R (R Z5485 u56 56) u120 120),Z675,Z675⟩,⟨Z1750,(R Z6549 u28 28),Z1750,Z1750⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7568 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z4339⟩,⟨⟨(R u20 Z877 20),(R (R Z5644 u56 56) u120 120),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1962,(R (R Z6840 u28 28) u68 68),Z1962,Z1962⟩,⟨Z3320,(R Z7848 u52 52),Z3320,Z3320⟩,(R Z4743 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4971 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z1193 20),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2346 u105 105),Z7070,(R Z2346 u105 105),(R Z2346 u105 105)⟩,Z3656⟩,⟨⟨(R u1 Z405 1),Z5241,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1605 u93 93) u127 127),Z6276,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2596,(R Z7364 u31 31),Z2596,Z2596⟩,Z3879⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5518 u56 56) u93 93) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u99 Z1794 99),Z6688,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u57 Z2941 57),(R Z7633 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z4411 u56 56) u93 93) u120 120)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5681,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u7 Z1992 7),Z6887,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3372,(R (R Z4809 u76 76) u117 117)⟩⟩,⟨⟨⟨Z289,Z4994,Z289,Z289⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z6008 u68 68),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u126 Z2382 126),(R (R Z7143 u31 31) u52 52),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3733⟩,⟨⟨(R Z488 u76 76),(R (R Z5289 u56 56) u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1655 u94 94),Z6360,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u99 Z2649 99),(R Z7445 u28 28),(R u99 Z2649 99),(R u99 Z2649 99)⟩,(R (R (R Z4040 u56 56) u76 76) u120 120)⟩,⟨⟨Z777,(R (R Z5562 u93 93) u117 117),Z777,Z777⟩,⟨(R u108 Z1858 108),(R (R Z6738 u28 28) u68 68),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u57 Z3033 57),(R Z7692 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4543 u56 56) u120 120)⟩,⟨⟨(R Z1072 u117 117),Z5726,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2055 u56 56),Z6918,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3425,(R Z4842 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4855 u76 76) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1077,(R (R Z5735 u56 56) u120 120),Z1077,Z1077⟩,⟨Z2069,(R Z6923 u31 31),Z2069,Z2069⟩,Z3443⟩,⟨⟨Z294,Z5000,Z294,Z294⟩,⟨(R u90 Z1317 90),Z6044,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u126 Z2391 126),(R Z7165 u52 52),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3750⟩,⟨⟨(R Z518 u43 43),(R Z5299 u117 117),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u1 Z1668 1),Z6400,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2694,(R Z7452 u28 28),Z2694,Z2694⟩,Z4092⟩,⟨⟨Z787,(R (R (R Z5569 u56 56) u93 93) u120 120),Z787,Z787⟩,⟨Z1894,(R (R (R Z6762 u52 52) u68 68) u75 75),Z1894,Z1894⟩,⟨(R u108 Z3114 108),(R (R Z7703 u31 31) u52 52),(R u108 Z3114 108),(R u108 Z3114 108)⟩,Z4568⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4895 u56 56) u76 76) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1121,(R (R Z5776 u56 56) u120 120),Z1121,Z1121⟩,⟨Z2161,Z6976,Z2161,Z2161⟩,Z3512⟩,⟨⟨(R u71 Z325 71),(R Z5032 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1392 u75 75) u123 123),Z6128,(R (R Z1392 u75 75) u123 123),(R (R Z1392 u75 75) u123 123)⟩,⟨(R u108 Z2491 108),(R Z7227 u75 75),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3789⟩,⟨⟨(R Z650 u93 93),Z5457,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1730,(R Z6496 u28 28),Z1730,Z1730⟩,⟨(R Z2745 u61 61),(R Z7512 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z4228⟩,⟨⟨(R u65 Z840 65),(R (R Z5614 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1937,(R Z6806 u68 68),Z1937,Z1937⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R Z7774 u31 31) u52 52),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,(R (R Z4700 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4952 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1165 71),(R (R Z5835 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z7042 u75 75),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,Z3613⟩,⟨⟨(R u7 Z344 7),(R (R Z5219 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u62 Z1510 62),(R (R Z6224 u75 75) u111 111),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u121 Z2548 121),(R Z7298 u31 31),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3862⟩,⟨⟨Z682,(R (R Z5496 u56 56) u120 120),Z682,Z682⟩,⟨Z1755,(R Z6572 u31 31),Z1755,Z1755⟩,⟨(R Z2848 u56 56),(R (R Z7588 u28 28) u31 31),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4356 u117 117)⟩,⟨⟨(R u90 Z908 90),Z5655,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1969,(R (R Z6847 u28 28) u68 68),Z1969,Z1969⟩,Z3326,(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4976 u56 56) u93 93) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1229 u84 84),(R Z5960 u68 68),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u62 Z2356 62),Z7084,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3666⟩,⟨⟨Z440,Z5250,Z440,Z440⟩,⟨Z1637,Z6300,Z1637,Z1637⟩,⟨(R Z2607 u122 122),Z7400,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3885⟩,⟨⟨(R u7 Z723 7),(R Z5536 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z6716 u68 68),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u121 Z2960 121),(R (R Z7650 u28 28) u52 52),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4459 u56 56) u120 120)⟩,⟨⟨(R u20 Z976 20),Z5696,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u71 Z2013 71),(R Z6892 u31 31),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3382,(R (R Z4820 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4864 u76 76) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1086,(R (R Z5744 u56 56) u120 120),Z1086,Z1086⟩,⟨Z2078,Z6934,Z2078,Z2078⟩,Z3451⟩,⟨⟨Z298,Z5007,Z298,Z298⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z6060,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2403,(R (R Z7179 u31 31) u75 75),Z2403,Z2403⟩,Z3757⟩,⟨⟨Z551,(R Z5308 u117 117),Z551,Z551⟩,⟨(R u65 Z1692 65),(R Z6416 u31 31),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7466 u52 52),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R (R Z4112 u56 56) u120 120)⟩,⟨⟨Z799,(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),Z799,Z799⟩,⟨Z1902,(R (R Z6770 u31 31) u68 68),Z1902,Z1902⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7733 u28 28) u31 31),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4624⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4922,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1127 u94 94),(R (R (R Z5783 u56 56) u117 117) u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u108 Z2177 108),Z6987,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3528⟩,⟨⟨(R u71 Z332 71),Z5037,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1427,(R Z6160 u111 111),Z1427,Z1427⟩,⟨(R u108 Z2498 108),(R (R (R Z7255 u28 28) u52 52) u75 75),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3806⟩,⟨⟨Z654,(R (R Z5461 u56 56) u120 120),Z654,Z654⟩,⟨Z1739,Z6516,Z1739,Z1739⟩,⟨(R u62 Z2781 62),(R (R Z7529 u28 28) u52 52),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z4244 u56 56) u120 120)⟩,⟨⟨(R u65 Z849 65),(R (R Z5629 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1953,(R Z6818 u68 68),Z1953,Z1953⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z7806 u52 52),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩,(R (R Z4723 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4959,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2310,Z7054,Z2310,Z2310⟩,Z3617⟩,⟨⟨(R u71 Z368 71),(R Z5227 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1584,Z6244,Z1584,Z1584⟩,⟨(R Z2581 u52 52),Z7320,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3868⟩,⟨⟨Z693,(R Z5509 u93 93),Z693,Z693⟩,⟨Z1759,(R (R Z6592 u31 31) u111 111),Z1759,Z1759⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z7594 u28 28) u111 111),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R Z4371 u93 93)⟩,⟨⟨Z917,(R (R Z5660 u56 56) u120 120),Z917,Z917⟩,⟨Z1974,(R (R Z6872 u52 52) u68 68),Z1974,Z1974⟩,Z3339,(R Z4774 u76 76)⟩⟩,⟨⟨⟨Z267,Z4983,Z267,Z267⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5976 u68 68),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u62 Z2364 62),(R Z7108 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3690⟩,⟨⟨(R Z465 u26 26),Z5260,(R Z465 u26 26),(R Z465 u26 26)⟩,⟨Z1642,(R Z6316 u31 31),Z1642,Z1642⟩,⟨(R Z2612 u122 122),(R Z7413 u28 28),(R Z2612 u122 122),(R Z2612 u122 122)⟩,(R Z3984 u76 76)⟩,⟨⟨(R (R Z754 u75 75) u111 111),(R Z5544 u93 93),(R (R Z754 u75 75) u111 111),(R (R Z754 u75 75) u111 111)⟩,⟨(R (R (R Z1842 u35 35) u44 44) u52 52),(R (R Z6721 u28 28) u68 68),(R (R (R Z1842 u35 35) u44 44) u52 52),(R (R (R Z1842 u35 35) u44 44) u52 52)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7658 u31 31) u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4503 u56 56) u120 120)⟩,⟨⟨Z1027,Z5709,Z1027,Z1027⟩,⟨Z2030,(R Z6898 u111 111),Z2030,Z2030⟩,Z3388,(R Z4831 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4879 u76 76) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1101,Z5761,Z1101,Z1101⟩,⟨(R u57 Z2089 57),(R Z6950 u31 31),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3469⟩,⟨⟨(R u7 Z308 7),Z5014,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1363 u28 28) u31 31),Z6084,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u63 Z2417 63),(R (R Z7192 u28 28) u75 75),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3763⟩,⟨⟨Z609,(R (R (R Z5428 u56 56) u93 93) u120 120),Z609,Z609⟩,⟨(R u65 Z1704 65),Z6452,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7489,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R Z4199 u93 93)⟩,⟨⟨(R Z806 u76 76),Z5600,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1923 u117 117),(R Z6782 u68 68),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 Z3193 62),(R Z7742 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩,Z4652⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4927,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1135 7),(R Z5819 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z6996 u28 28),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3575⟩,⟨⟨(R u7 Z336 7),(R Z5043 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1464,(R Z6180 u75 75),Z1464,Z1464⟩,⟨Z2507,(R (R Z7270 u52 52) u75 75),Z2507,Z2507⟩,Z3830⟩,⟨⟨Z667,(R (R Z5470 u56 56) u120 120),Z667,Z667⟩,⟨Z1744,(R (R Z6533 u28 28) u31 31),Z1744,Z1744⟩,⟨(R u126 Z2815 126),(R Z7559 u52 52),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4324⟩,⟨⟨(R u65 Z856 65),Z5636,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1957,(R (R Z6829 u28 28) u68 68),Z1957,Z1957⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7835 u52 52),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩,(R (R Z4737 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4967 u93 93),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1182,(R (R Z5860 u56 56) u120 120),Z1182,Z1182⟩,⟨(R Z2320 u61 61),(R Z7059 u31 31),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3633⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5232 u56 56) u93 93) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z6256 u28 28),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2589,(R Z7356 u28 28),Z2589,Z2589⟩,Z3876⟩,⟨⟨(R Z703 u94 94),(R Z5515 u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1763,(R Z6664 u111 111),Z1763,Z1763⟩,⟨(R u57 Z2937 57),(R Z7610 u52 52),(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R Z4396 u93 93)⟩,⟨⟨Z943,Z5666,Z943,Z943⟩,⟨(R u7 Z1981 7),(R Z6884 u75 75),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3353,(R (R Z4780 u76 76) u117 117)⟩⟩,⟨⟨⟨Z272,(R (R Z4988 u56 56) u120 120),Z272,Z272⟩,⟨(R u57 Z1253 57),(R (R Z5992 u28 28) u68 68),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2370,(R (R Z7135 u28 28) u52 52),Z2370,Z2370⟩,Z3708⟩,⟨⟨Z484,Z5272,Z484,Z484⟩,⟨Z1652,Z6348,Z1652,Z1652⟩,⟨Z2643,(R Z7434 u28 28),Z2643,Z2643⟩,(R (R Z4035 u76 76) u117 117)⟩,⟨⟨Z774,(R (R (R Z5548 u56 56) u93 93) u120 120),Z774,Z774⟩,⟨(R u108 (R u99 Z1849 99) 108),(R Z6734 u68 68),(R u108 (R u99 Z1849 99) 108),(R u108 (R u99 Z1849 99) 108)⟩,⟨(R u57 Z3022 57),(R Z7687 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4532⟩,⟨⟨Z1044,(R Z5713 u117 117),Z1044,Z1044⟩,⟨Z2052,(R Z6905 u75 75),Z2052,Z2052⟩,Z3415,(R Z4836 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4886 u56 56) u76 76) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1108,Z5768,Z1108,Z1108⟩,⟨Z2141,(R Z6969 u52 52),Z2141,Z2141⟩,Z3475⟩,⟨⟨(R u71 Z320 71),(R (R Z5018 u56 56) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1372,Z6108,Z1372,Z1372⟩,⟨Z2463,(R (R Z7205 u28 28) u75 75),Z2463,Z2463⟩,Z3780⟩,⟨⟨Z632,Z5448,Z632,Z632⟩,⟨Z1723,Z6476,Z1723,Z1723⟩,⟨Z2735,Z7500,Z2735,Z2735⟩,Z4221⟩,⟨⟨Z811,Z5609,Z811,Z811⟩,⟨Z1927,(R Z6795 u68 68),Z1927,Z1927⟩,⟨(R u126 Z3198 126),(R (R Z7757 u28 28) u52 52),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R Z4681 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4932,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1148 7),(R (R Z5825 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R (R Z7007 u31 31) u52 52),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3593⟩,⟨⟨(R u7 Z340 7),(R Z5052 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1472 u61 61),(R (R Z6196 u28 28) u75 75),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u121 Z2535 121),Z7293,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3858⟩,⟨⟨Z676,Z5488,Z676,Z676⟩,⟨Z1751,(R Z6552 u28 28),Z1751,Z1751⟩,⟨Z2825,(R Z7569 u31 31),Z2825,Z2825⟩,Z4340⟩,⟨⟨(R u90 Z895 90),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1963,(R (R Z6842 u28 28) u68 68),Z1963,Z1963⟩,⟨Z3321,(R (R Z7852 u52 52) u111 111),Z3321,Z3321⟩,(R Z4744 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4972 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z1194 20),(R Z5886 u75 75),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R (R Z2347 u105 105) u111 111),Z7071,(R (R Z2347 u105 105) u111 111),(R (R Z2347 u105 105) u111 111)⟩,Z3658⟩,⟨⟨(R u65 Z418 65),Z5242,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1606,(R Z6284 u111 111),Z1606,Z1606⟩,⟨Z2598,(R (R Z7367 u31 31) u111 111),Z2598,Z2598⟩,Z3880⟩,⟨⟨(R u7 Z710 7),(R Z5522 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u107 (R u99 Z1799 99) 107),(R Z6708 u111 111),(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨(R u57 Z2945 57),(R Z7634 u31 31),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4412 u56 56) u93 93) u120 120)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5683 u117 117),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u7 Z1993 7),Z6888,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3373,(R (R (R Z4810 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨Z290,Z4995,Z290,Z290⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z6020 u68 68) u111 111),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u126 Z2384 126),Z7146,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3735⟩,⟨⟨Z496,Z5292,Z496,Z496⟩,⟨(R Z1656 u94 94),(R Z6364 u28 28),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u99 Z2651 99),(R Z7447 u28 28),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z4056⟩,⟨⟨Z779,(R (R (R Z5563 u56 56) u93 93) u120 120),Z779,Z779⟩,⟨(R u108 Z1861 108),(R (R Z6746 u52 52) u68 68),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z3071,(R (R Z7694 u28 28) u111 111),Z3071,Z3071⟩,(R (R Z4544 u56 56) u120 120)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z5728 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2057,Z6919,Z2057,Z2057⟩,Z3427,(R (R (R Z4846 u56 56) u76 76) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4856 u56 56) u76 76) u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1079,(R Z5739 u117 117),Z1079,Z1079⟩,⟨Z2071,Z6926,Z2071,Z2071⟩,Z3445⟩,⟨⟨Z295,Z5002,Z295,Z295⟩,⟨(R u90 Z1322 90),Z6048,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u126 Z2393 126),(R (R Z7170 u52 52) u111 111),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3752⟩,⟨⟨(R Z519 u43 43),(R (R Z5300 u56 56) u120 120),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u1 Z1677 1),Z6404,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2695,(R Z7453 u31 31),Z2695,Z2695⟩,Z4100⟩,⟨⟨Z788,(R (R Z5573 u93 93) u117 117),Z788,Z788⟩,⟨Z1895,(R Z6764 u68 68),Z1895,Z1895⟩,⟨(R u108 Z3116 108),(R Z7710 u52 52),(R u108 Z3116 108),(R u108 Z3116 108)⟩,(R Z4576 u117 117)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1123 u94 94),Z5777,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2162 u44 44),(R Z6979 u111 111),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3519⟩,⟨⟨(R u71 Z326 71),(R (R Z5033 u56 56) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1393 u75 75) u123 123),(R Z6132 u28 28),(R (R Z1393 u75 75) u123 123),(R (R Z1393 u75 75) u123 123)⟩,⟨(R u108 Z2493 108),(R (R (R Z7248 u28 28) u31 31) u75 75),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3792⟩,⟨⟨(R Z651 u93 93),Z5458,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1732,(R Z6497 u31 31),Z1732,Z1732⟩,⟨Z2772,(R Z7513 u31 31),Z2772,Z2772⟩,(R Z4240 u117 117)⟩,⟨⟨(R u65 Z843 65),Z5625,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1948,(R (R Z6808 u28 28) u68 68),Z1948,Z1948⟩,⟨(R u63 Z3228 63),(R (R Z7785 u31 31) u52 52),(R u63 Z3228 63),(R u63 Z3228 63)⟩,(R (R (R Z4711 u56 56) u117 117) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4954,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1167 71),(R (R Z5840 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2295,(R Z7048 u75 75),Z2295,Z2295⟩,Z3614⟩,⟨⟨(R u71 Z362 71),(R Z5223 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u62 Z1515 62),(R Z6232 u75 75),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2556 u117 117),(R Z7305 u52 52),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3863⟩,⟨⟨Z683,(R (R (R Z5503 u56 56) u117 117) u120 120),Z683,Z683⟩,⟨Z1756,(R Z6577 u31 31),Z1756,Z1756⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7589 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R (R Z4359 u56 56) u120 120)⟩,⟨⟨Z909,Z5657,Z909,Z909⟩,⟨Z1971,(R (R Z6848 u31 31) u68 68),Z1971,Z1971⟩,Z3327,(R (R Z4770 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4979,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5964 u68 68) u75 75),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u62 Z2358 62),(R Z7097 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3670⟩,⟨⟨Z453,(R Z5254 u117 117),Z453,Z453⟩,⟨Z1638,Z6304,Z1638,Z1638⟩,⟨(R Z2608 u122 122),(R Z7401 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3886⟩,⟨⟨(R u71 Z733 71),(R (R Z5538 u93 93) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1818,(R Z6717 u68 68),Z1818,Z1818⟩,⟨(R u121 Z2962 121),(R Z7651 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4460 u56 56) u120 120)⟩,⟨⟨(R u20 Z982 20),(R (R Z5699 u56 56) u120 120),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6893,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,Z3384,(R (R (R Z4822 u76 76) u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4865 u56 56) u76 76) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1088,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1088,Z1088⟩,⟨(R Z2079 u120 120),(R Z6936 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3452⟩,⟨⟨(R u7 Z302 7),(R Z5008 u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z6064 u28 28),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u63 Z2404 63),(R (R Z7186 u52 52) u75 75),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3759⟩,⟨⟨Z557,(R (R Z5310 u56 56) u120 120),Z557,Z557⟩,⟨(R u65 Z1695 65),Z6428,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7477 u52 52),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z4116⟩,⟨⟨Z800,(R (R Z5582 u93 93) u117 117),Z800,Z800⟩,⟨Z1919,(R (R Z6777 u52 52) u68 68),Z1919,Z1919⟩,⟨(R u62 Z3189 62),(R (R Z7736 u28 28) u31 31),(R u62 Z3189 62),(R u62 Z3189 62)⟩,(R Z4636 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4924,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1128 u94 94),(R Z5784 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2180,(R Z6990 u52 52),Z2180,Z2180⟩,Z3531⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z5038 u117 117),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u90 Z1433 90),Z6168,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u108 Z2499 108),(R (R Z7256 u28 28) u75 75),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3823⟩,⟨⟨Z656,Z5466,Z656,Z656⟩,⟨Z1740,(R Z6524 u111 111),Z1740,Z1740⟩,⟨(R u62 Z2789 62),(R Z7531 u31 31),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z4248⟩,⟨⟨(R u65 Z851 65),Z5632,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1954,(R (R Z6819 u28 28) u68 68),Z1954,Z1954⟩,⟨(R u126 Z3302 126),(R (R Z7815 u52 52) u111 111),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R (R Z4724 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4960,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1174 71),(R (R Z5850 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2316 u61 61),Z7055,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3618⟩,⟨⟨(R u71 Z369 71),(R Z5229 u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1585,Z6245,Z1585,Z1585⟩,⟨(R Z2582 u52 52),(R Z7322 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3873⟩,⟨⟨(R Z699 u94 94),(R Z5510 u93 93),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1760,(R (R Z6596 u31 31) u52 52),Z1760,Z1760⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z7595 u28 28) u52 52),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4380 u93 93)⟩,⟨⟨(R u20 Z919 20),Z5661,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1975,(R (R Z6876 u52 52) u68 68),Z1975,Z1975⟩,Z3341,(R Z4777 u76 76)⟩⟩,⟨⟨⟨Z268,Z4984,Z268,Z268⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5980 u68 68),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u62 Z2365 62),(R Z7126 u52 52),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3691⟩,⟨⟨(R u90 Z472 90),Z5262,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1649,Z6328,Z1649,Z1649⟩,⟨Z2613,Z7418,Z2613,Z2613⟩,(R Z3992 u76 76)⟩,⟨⟨Z758,(R Z5545 u93 93),Z758,Z758⟩,⟨(R u99 Z1845 99),(R (R Z6729 u52 52) u68 68),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7665 u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4516⟩,⟨⟨Z1032,Z5710,Z1032,Z1032⟩,⟨Z2032,(R Z6899 u52 52),Z2032,Z2032⟩,Z3390,(R Z4832 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4880 u56 56) u76 76) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1102,Z5762,Z1102,Z1102⟩,⟨(R u57 Z2093 57),(R Z6957 u52 52),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3470⟩,⟨⟨(R u7 Z314 7),Z5015,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z6092 u111 111),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R Z2423 u43 43),(R (R Z7200 u52 52) u75 75),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3775⟩,⟨⟨Z621,(R Z5439 u117 117),Z621,Z621⟩,⟨Z1712,(R Z6456 u28 28),Z1712,Z1712⟩,⟨Z2723,(R Z7491 u28 28),Z2723,Z2723⟩,Z4203⟩,⟨⟨(R Z807 u76 76),Z5601,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1924,(R (R Z6783 u28 28) u68 68),Z1924,Z1924⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7743 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,(R Z4660 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4929,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1139 7),(R (R Z5820 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R (R Z6999 u28 28) u52 52),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3579⟩,⟨⟨(R u7 Z337 7),(R (R Z5044 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z6184 u75 75),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u57 Z2509 57),(R (R Z7281 u52 52) u75 75),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3833⟩,⟨⟨Z669,Z5482,Z669,Z669⟩,⟨Z1746,(R (R Z6536 u28 28) u31 31),Z1746,Z1746⟩,⟨(R u126 Z2816 126),(R Z7566 u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4328⟩,⟨⟨Z864,(R Z5639 u117 117),Z864,Z864⟩,⟨Z1959,(R (R Z6837 u52 52) u68 68),Z1959,Z1959⟩,⟨Z3318,(R (R Z7840 u52 52) u111 111),Z3318,Z3318⟩,(R Z4738 u76 76)⟩⟩,⟨⟨⟨Z163,(R Z4968 u93 93),Z163,Z163⟩,⟨(R u20 Z1183 20),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R (R Z2342 u105 105) u111 111),Z7068,(R (R Z2342 u105 105) u111 111),(R (R Z2342 u105 105) u111 111)⟩,Z3635⟩,⟨⟨(R u1 Z392 1),Z5237,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z6260 u31 31),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2590,(R Z7357 u28 28),Z2590,Z2590⟩,Z3877⟩,⟨⟨(R Z704 u94 94),(R Z5516 u93 93),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1764,Z6672,Z1764,Z1764⟩,⟨(R u57 Z2939 57),(R Z7625 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4408 u93 93) u117 117)⟩,⟨⟨Z958,(R (R Z5669 u56 56) u120 120),Z958,Z958⟩,⟨(R u7 Z1986 7),Z6885,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3355,(R (R (R Z4781 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨Z287,Z4989,Z287,Z287⟩,⟨(R u57 Z1254 57),(R (R Z5996 u31 31) u68 68),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u126 Z2377 126),(R Z7137 u31 31),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3710⟩,⟨⟨(R u90 Z485 90),(R (R Z5274 u56 56) u120 120),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R Z1653 u94 94),Z6352,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u99 Z2645 99),(R Z7442 u52 52),(R u99 Z2645 99),(R u99 Z2645 99)⟩,(R (R Z4036 u76 76) u117 117)⟩,⟨⟨Z775,(R Z5559 u93 93),Z775,Z775⟩,⟨(R u99 Z1850 99),(R Z6735 u68 68),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7688 u28 28) u31 31),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4540 u117 117)⟩,⟨⟨Z1046,(R (R Z5714 u56 56) u120 120),Z1046,Z1046⟩,⟨(R Z2053 u56 56),(R Z6906 u75 75),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3422,(R Z4838 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4887 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1114,(R Z5770 u117 117),Z1114,Z1114⟩,⟨Z2145,Z6971,Z2145,Z2145⟩,Z3501⟩,⟨⟨(R u71 Z321 71),Z5019,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1389 u123 123),Z6112,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R (R Z2475 u44 44) u64 64),(R (R Z7213 u52 52) u75 75),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3782⟩,⟨⟨(R Z646 u93 93),(R Z5450 u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1724,(R Z6484 u111 111),Z1724,Z1724⟩,⟨(R Z2740 u61 61),Z7501,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z4223⟩,⟨⟨(R u1 Z817 1),Z5610,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1928,(R (R Z6796 u28 28) u68 68),Z1928,Z1928⟩,⟨(R u126 Z3201 126),(R (R Z7760 u28 28) u111 111),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R (R Z4683 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4933 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1158 71),(R (R Z5829 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z2279 108),(R Z7014 u52 52),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3594⟩,⟨⟨(R u7 Z341 7),(R (R Z5054 u56 56) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z6200 u31 31) u75 75),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u121 Z2541 121),Z7294,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3859⟩,⟨⟨Z678,(R Z5490 u117 117),Z678,Z678⟩,⟨Z1752,(R (R Z6560 u28 28) u111 111),Z1752,Z1752⟩,⟨(R u63 Z2836 63),(R Z7578 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4343⟩,⟨⟨Z897,(R Z5648 u117 117),Z897,Z897⟩,⟨Z1965,(R (R Z6843 u28 28) u68 68),Z1965,Z1965⟩,Z3322,(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4973 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z1199 20),Z5890,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2348,(R Z7072 u28 28),Z2348,Z2348⟩,Z3661⟩,⟨⟨(R u65 Z421 65),(R Z5243 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z6288 u52 52),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨Z2599,(R Z7375 u52 52),Z2599,Z2599⟩,Z3881⟩,⟨⟨(R u7 Z714 7),(R Z5524 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u107 (R u99 Z1802 99) 107),(R Z6712 u52 52),(R u107 (R u99 Z1802 99) 107),(R u107 (R u99 Z1802 99) 107)⟩,⟨(R u57 Z2946 57),(R Z7641 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4439⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z5684 u56 56) u120 120),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u7 Z1997 7),Z6889,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3375,(R (R Z4813 u76 76) u93 93)⟩⟩,⟨⟨⟨Z291,Z4996,Z291,Z291⟩,⟨(R u121 Z1276 121),(R (R Z6024 u52 52) u68 68),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2386 126),Z7147,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3737⟩,⟨⟨Z499,Z5293,Z499,Z499⟩,⟨(R Z1658 u94 94),(R Z6368 u31 31),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u99 Z2655 99),(R Z7448 u28 28),(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z4064⟩,⟨⟨Z780,(R Z5564 u93 93),Z780,Z780⟩,⟨Z1871,(R (R Z6753 u68 68) u75 75),Z1871,Z1871⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R Z7695 u28 28) u52 52),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,Z4548⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R (R Z5729 u56 56) u120 120),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2058,Z6920,Z2058,Z2058⟩,Z3430,(R Z4847 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26037 ok26037)
