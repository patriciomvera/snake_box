import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s25073 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1116978477548388380) (lf 286725) (lf 286725)) (node (lf 7046832169) (lf 1117024657037197402) (lf 7046832169) (lf 7046832169)) (node (lf 9003002018649834406036) (lf 6272568601973985820684) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3227927)) (node (node (lf 1269899) (lf 954855486690852904) (lf 1269899) (lf 1269899)) (node (lf 12282388627) (lf 1130493676758532122) (lf 12282388627) (lf 12282388627)) (node (lf 14832738461) (lf 7453367393773962166294) (lf 14832738461) (lf 14832738461)) (lf 3359067)) (node (node (lf 1220629) (lf 1116987273641803820) (lf 1220629) (lf 1220629)) (node (lf 954875284410613892) (lf 5460866824533992112136) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1908841) (lf 7674737355146901635140) (lf 1908841) (lf 1908841)) (lf 774711497837576203)) (node (node (lf 1843345) (lf 9150503894947532996662) (lf 1843345) (lf 1843345)) (node (lf 8707854109071898132620) (lf 7674593206973476683784) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2023635) (lf 1117004866834595916))) (node (node (node (lf 1335435) (lf 9150666010240467468316) (lf 1335435) (lf 1335435)) (node (lf 90067113590792198824411146) (lf 1130494775062216712) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119311441649815) (lf 7674755338759085572108) (lf 119311441649815) (lf 119311441649815)) (lf 3195179)) (node (node (lf 7526974222789667537028) (lf 1080956277062664232) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12282290327) (lf 1130525563267301412) (lf 12282290327) (lf 12282290327)) (node (lf 123160269340878) (lf 6272640672762163413028) (lf 123160269340878) (lf 123160269340878)) (lf 3539301)) (node (node (lf 954862087519248516) (lf 1008905279020417076) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 7047094343) (lf 6124985639985762959368) (lf 7047094343) (lf 7047094343)) (node (lf 136355549880488) (lf 8191327260602071187536) (lf 136355549880488) (lf 136355549880488)) (lf 92368305684520)) (node (node (lf 1351717) (lf 136347495645242) (lf 1351717) (lf 1351717)) (node (lf 14966989007) (lf 936823494652854280) (lf 14966989007) (lf 14966989007)) (lf 991351) (lf 1117015862219309152))) (node (node (node (lf 11074084997) (lf 7896017203845363302440) (lf 11074084997) (lf 11074084997)) (node (lf 130303739125925) (lf 1130494775330652172) (lf 130303739125925) (lf 130303739125925)) (node (lf 6510288983) (lf 909808493555744788) (lf 6510288983) (lf 6510288983)) (lf 3359035)) (node (node (lf 1695889) (lf 7822239236948668891180) (lf 1695889) (lf 1695889)) (node (lf 1414163272303001626) (lf 1130522265135022122) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 6778806339) (lf 7969876235535350530084) (lf 6778806339) (lf 6778806339)) (lf 3359091)) (node (node (lf 188425) (lf 954862084163272756) (lf 188425) (lf 188425)) (node (lf 12101532535097922191368) (lf 7305586267904576503816) (lf 12101532535097922191368) (lf 12101532535097922191368)) (lf 16175194319) (lf 819754097288069172)) (node (node (lf 774711505958748292) (lf 1117004865827799116) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 132506252353743) (lf 8560181037701221892104) (lf 132506252353743) (lf 132506252353743)) (lf 1121531563521933528) (lf 756690506419077148))) (node (node (node (lf 1630343) (lf 92365017006120) (lf 1630343) (lf 1630343)) (node (lf 16040452267) (lf 1130514567077117972) (lf 16040452267) (lf 16040452267)) (node (lf 136903762043093) (lf 6272631657866327261206) (lf 136903762043093) (lf 136903762043093)) (lf 3244363)) (node (node (lf 14026940557) (lf 8855392013067104190508) (lf 14026940557) (lf 14026940557)) (node (lf 14161584323) (lf 1130522267014070342) (lf 14161584323) (lf 14161584323)) (node (lf 16040927399) (lf 7969930279830390702118) (lf 16040927399) (lf 16040927399)) (lf 3506557)) (node (node (lf 10403070090) (lf 8855446060660679245876) (lf 10403070090) (lf 10403070090)) (node (lf 44535388921925) (lf 6125057697579801018376) (lf 44535388921925) (lf 44535388921925)) (lf 132507124957392) (lf 1008906381149601846)) (node (node (lf 26940786663461) (lf 1080981565830021206) (lf 26940786663461) (lf 26940786663461)) (node (lf 14295916691) (lf 8781695088973470040072) (lf 14295916691) (lf 14295916691)) (lf 3195139) (lf 8264952078723155656732)))) (node (node (node (node (lf 286739) (lf 8265096193911231774748) (lf 286739) (lf 286739)) (node (lf 128104447402149) (lf 1117015860944126048) (lf 128104447402149) (lf 128104447402149)) (node (lf 1761367) (lf 7674521151578461880332) (lf 1761367) (lf 1761367)) (lf 3277083)) (node (node (lf 42333143965709) (lf 8265105207707556298792) (lf 42333143965709) (lf 42333143965709)) (node (lf 3557072917) (lf 1130511268944838682) (lf 3557072917) (lf 3557072917)) (node (lf 53332690034719) (lf 8560172038198548529174) (lf 53332690034719) (lf 53332690034719)) (lf 3162463)) (node (node (lf 46732801187861) (lf 7822239241346715402292) (lf 46732801187861) (lf 46732801187861)) (node (lf 116561924366468) (lf 6124949611188743929864) (lf 116561924366468) (lf 116561924366468)) (node (lf 8121032805) (lf 7969930296323065118788) (lf 8121032805) (lf 8121032805)) (lf 819747500218302504)) (node (node (lf 2885984291) (lf 9150548930943806783542) (lf 2885984291) (lf 2885984291)) (node (lf 5436465227) (lf 8781397851398063046664) (lf 5436465227) (lf 5436465227)) (lf 2056371) (lf 1080980467862077524))) (node (node (node (lf 1597603) (lf 7822194198753371848744) (lf 1597603) (lf 1597603)) (node (lf 95669055742090) (lf 1130512367248523272) (lf 95669055742090) (lf 95669055742090)) (node (lf 135804653068487) (lf 7231799298206673846292) (lf 135804653068487) (lf 135804653068487)) (lf 3178801)) (node (node (lf 253969) (lf 9150666016837537234984) (lf 253969) (lf 253969)) (node (lf 8120623157) (lf 1130511269750145062) (lf 8120623157) (lf 8120623157)) (node (lf 1585320401457315920) (lf 8191102056431446442020) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3441003)) (node (node (lf 3691241495) (lf 1116991671687921716) (lf 3691241495) (lf 3691241495)) (node (lf 7047012361) (lf 7305577260705321746440) (lf 7047012361) (lf 7047012361)) (lf 1630363545429098538) (lf 92368305733672)) (node (node (lf 55528894341157) (lf 131948912394298) (lf 55528894341157) (lf 55528894341157)) (node (lf 16040714443) (lf 1071931485487235080) (lf 16040714443) (lf 16040714443)) (lf 974903) (lf 136348770959460))) (node (node (node (lf 13221601413) (lf 810740299017388072) (lf 13221601413) (lf 13221601413)) (node (lf 129753983303820) (lf 1130517865075179532) (lf 129753983303820) (lf 129753983303820)) (node (lf 8120901719) (lf 7453367392674450538516) (lf 8120901719) (lf 8120901719)) (lf 3350935)) (node (node (lf 1695879) (lf 9150404810258172526636) (lf 1695879) (lf 1695879)) (node (lf 4094124061) (lf 138001997414448) (lf 4094124061) (lf 4094124061)) (node (lf 55531981545509) (lf 765703199339659302) (lf 55531981545509) (lf 55531981545509)) (lf 3408249)) (node (node (lf 729109) (lf 8265105214304626065460) (lf 729109) (lf 729109)) (node (lf 58829979639883) (lf 8191029983444245594120) (lf 58829979639883) (lf 58829979639883)) (lf 62129856913489) (lf 963869285364187188)) (node (node (lf 1368103) (lf 9150548947436481200212) (lf 1368103) (lf 1368103)) (node (lf 132506252353681) (lf 8191264170624869285896) (lf 132506252353681) (lf 132506252353681)) (lf 136905574121688) (lf 7822194192156302082076))) (node (node (node (lf 335881) (lf 1080956277062320168) (lf 335881) (lf 335881)) (node (lf 62125695672361) (lf 1130525562193559572) (lf 62125695672361) (lf 62125695672361)) (node (lf 1117015867454570708) (lf 7674593214670058078230) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3391821)) (node (node (lf 1204243) (lf 963864884968865836) (lf 1204243) (lf 1204243)) (node (lf 15235342531) (lf 1130517869235929162) (lf 15235342531) (lf 15235342531)) (node (lf 16040878247) (lf 1044928579018031146) (lf 16040878247) (lf 16040878247)) (lf 3408255)) (node (node (lf 1279055281468375052) (lf 1116991671688265780) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1495239061920104516) (lf 7305649318299359805448) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 974947) (lf 1116992772206690358)) (node (node (lf 3288670247) (lf 9150593984532266614870) (lf 3288670247) (lf 3288670247)) (node (lf 12544308436063486623812) (lf 6124985642184786214924) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3416479) (lf 9150395794262824747036)))) (node (node (node (node (lf 1138821) (lf 8265105201110486532124) (lf 1138821) (lf 1138821)) (node (lf 127554691580068) (lf 1117024657037197412) (lf 127554691580068) (lf 127554691580068)) (node (lf 65426780905495) (lf 7674584201973245181964) (lf 65426780905495) (lf 65426780905495)) (lf 3195173)) (node (node (lf 81000833945388945089052676) (lf 92365688356904) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 134152566751380) (lf 1130522264061280282) (lf 134152566751380) (lf 134152566751380)) (node (lf 6376087639) (lf 7674755344256643710998) (lf 6376087639) (lf 6376087639)) (lf 3440993)) (node (node (lf 99516339626117) (lf 819754094939258932) (lf 99516339626117) (lf 99516339626117)) (node (lf 14430036163) (lf 7305541231908302716936) (lf 14430036163) (lf 14430036163)) (node (lf 66528037642281) (lf 8781695121958818873412) (lf 66528037642281) (lf 66528037642281)) (lf 954855489308098600)) (node (node (lf 12013838499) (lf 1080963973644058678) (lf 12013838499) (lf 12013838499)) (node (lf 5302214727) (lf 7674611221371986198536) (lf 5302214727) (lf 5302214727)) (lf 9224480056518695862450) (lf 1117010364392734806))) (node (node (node (lf 2483101701) (lf 774711501595705384) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 1130525561388253192) (lf 26941055131685) (lf 26941055131685)) (node (lf 9076798002144061571222) (lf 7969669061156398088212) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3326257)) (node (node (lf 647175) (lf 7822230229749414133804) (lf 647175) (lf 647175)) (node (lf 434217) (lf 1130522264866586662) (lf 434217) (lf 434217)) (node (lf 15101321433) (lf 7969759141945038684196) (lf 15101321433) (lf 15101321433)) (lf 3285391)) (node (node (lf 118209782145171) (lf 918833286741590068) (lf 118209782145171) (lf 118209782145171)) (node (lf 7047159877) (lf 8191020976244990836744) (lf 7047159877) (lf 7047159877)) (lf 15906480301) (lf 810742500255236140)) (node (node (lf 99517145063587) (lf 8855392030659290234956) (lf 99517145063587) (lf 99517145063587)) (node (lf 1712209) (lf 7969876220142187741192) (lf 1712209) (lf 1712209)) (lf 16712130743) (lf 1117024658312331376))) (node (node (node (lf 7231862348606289805445) (lf 7822239234749645635624) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288719403) (lf 1130485979774369812) (lf 3288719403) (lf 3288719403)) (node (lf 8120901717) (lf 8560172037099036901396) (lf 8120901717) (lf 8120901717)) (lf 3260743)) (node (node (lf 1140957193) (lf 1008900880973905964) (lf 1140957193) (lf 1140957193)) (node (lf 1499311) (lf 138003608223792) (lf 1499311) (lf 1499311)) (node (lf 107598678058756990325784612) (lf 1071947978161651750) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3506553)) (node (node (lf 50029859676187) (lf 9150548929844295155764) (lf 50029859676187) (lf 50029859676187)) (node (lf 99740291233317385788735498) (lf 6125012661583527231496) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1657386792259289136) (lf 98965107064884)) (node (node (lf 10846928735012479320070) (lf 9150593983432754987092) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1080987069898670224) (lf 8191291192222633558024) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 2007277) (lf 774704904928591900))) (node (node (node (lf 92368171745412) (lf 8265060171711282511912) (lf 92368171745412) (lf 92368171745412)) (node (lf 11216124826914795126800) (lf 1130494776001740822) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232909840411) (lf 7969759134248457289750) (lf 52232909840411) (lf 52232909840411)) (lf 3424597)) (node (node (lf 10403094675) (lf 94565114265644) (lf 10403094675) (lf 10403094675)) (node (lf 1613893) (lf 1130534361910591562) (lf 1613893) (lf 1613893)) (node (lf 16040648871) (lf 7674737340853250474026) (lf 16040648871) (lf 16040648871)) (lf 810733703893778460)) (node (node (lf 14832345237) (lf 954863182198292534) (lf 14832345237) (lf 14832345237)) (node (lf 130306155323589) (lf 8191093033839028895752) (lf 130306155323589) (lf 130306155323589)) (lf 679987) (lf 136348502523962)) (node (node (lf 7046766631) (lf 123152013983834) (lf 7046766631) (lf 7046766631)) (node (lf 119311307530437) (lf 7305577262904345001996) (lf 119311307530437) (lf 119311307530437)) (lf 3178765) (lf 8264961085922410414108)))) (node (node (node (node (lf 1204359) (lf 8855446047466539712540) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 1130484879457419272) (lf 1400875) (lf 1400875)) (node (lf 119311441748119) (lf 7969759128750899150860) (lf 119311441748119) (lf 119311441748119)) (lf 3227943)) (node (node (lf 95118293049477) (lf 1008898682219397160) (lf 95118293049477) (lf 95118293049477)) (node (lf 3691307031) (lf 1130496975964553252) (lf 3691307031) (lf 3691307031)) (node (lf 123710025162959) (lf 8781587010278994346006) (lf 123710025162959) (lf 123710025162959)) (lf 3391845)) (node (node (lf 810733704834072708) (lf 918833285130829876) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 5973270597) (lf 8190984947447971807240) (lf 5973270597) (lf 5973270597)) (node (lf 16712081641) (lf 8560262136579375169606) (lf 16712081641) (lf 16712081641)) (lf 92368305602600)) (node (node (lf 15235080355) (lf 9150666024534118629430) (lf 15235080355) (lf 15235080355)) (node (lf 7449731143) (lf 8781415865796572561416) (lf 7449731143) (lf 7449731143)) (lf 958517) (lf 136348502523994))) (node (node (node (lf 2483200005) (lf 6715425583125804515368) (lf 2483200005) (lf 2483200005)) (node (lf 26941055082509) (lf 1130484879725854732) (lf 26941055082509) (lf 26941055082509)) (node (lf 1777753) (lf 8191093040436098662420) (lf 1777753) (lf 1777753)) (lf 3522869)) (node (node (lf 81605370723245044590002182) (lf 810742497637990444) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1405189058061565992) (lf 138000118186026) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 15101272273) (lf 999889283538354212) (lf 15101272273) (lf 15101272273)) (lf 3441009)) (node (node (lf 117659959222406) (lf 7896161325630509187124) (lf 117659959222406) (lf 117659959222406)) (node (lf 5973352457) (lf 6124994647185017716744) (lf 5973352457) (lf 5973352457)) (lf 7584211023) (lf 94567328940076)) (node (node (lf 99517145063557) (lf 1117004865827717196) (lf 99517145063557) (lf 99517145063557)) (node (lf 7584096337) (lf 7453376393276635529224) (lf 7584096337) (lf 7584096337)) (lf 2039929) (lf 7822176177757792567324))) (node (node (node (lf 581639) (lf 819747498272145448) (lf 581639) (lf 581639)) (node (lf 7449468971) (lf 1130496974890811412) (lf 7449468971) (lf 7449468971)) (node (lf 794713) (lf 8560262109091584475156) (lf 794713) (lf 794713)) (lf 3424585)) (node (node (lf 5435957257) (lf 1116987273641410604) (lf 5435957257) (lf 5435957257)) (node (lf 5033730115) (lf 1130517868833275972) (lf 5033730115) (lf 5033730115)) (node (lf 15638225095) (lf 8191237165519779430438) (lf 15638225095) (lf 15638225095)) (lf 3391869)) (node (node (lf 85232590831888008332066826) (lf 1080962874132348980) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 113263389532298) (lf 7453178234893030866952) (lf 113263389532298) (lf 113263389532298)) (lf 132507057856721) (lf 1116991672695062580)) (node (node (lf 12282306727) (lf 1117009263874359380) (lf 12282306727) (lf 12282306727)) (node (lf 6107603027) (lf 8560262102494514708488) (lf 6107603027) (lf 6107603027)) (lf 25636552814) (lf 810733698726395932))) (node (node (node (lf 221195) (lf 9150503887250951602216) (lf 221195) (lf 221195)) (node (lf 12282405043) (lf 1130514567211335702) (lf 12282405043) (lf 12282405043)) (node (lf 15101305037) (lf 972859988790083606) (lf 15101305037) (lf 15101305037)) (lf 3359063)) (node (node (lf 12013723795) (lf 9150593961442522431532) (lf 12013723795) (lf 12013723795)) (node (lf 55531042086981) (lf 1130531064315183192) (lf 55531042086981) (lf 55531042086981)) (node (lf 1071984269831225510) (lf 972885277557686320) (lf 1071984269831225510) (lf 1071984269831225510)) (lf 1008892087766876188)) (node (node (lf 6375596059) (lf 1116992771199549494) (lf 6375596059) (lf 6375596059)) (node (lf 130305886822541) (lf 747672308155727880) (lf 130305886822541) (lf 130305886822541)) (lf 2007251) (lf 112159246549068)) (node (node (lf 57727649128485) (lf 131948912345178) (lf 57727649128485) (lf 57727649128485)) (node (lf 121510599237781) (lf 8191020978444014092300) (lf 121510599237781) (lf 121510599237781)) (lf 3244303) (lf 1008892084880883740))))) (node (node (node (node (node (lf 286727) (lf 8265060165114212745244) (lf 286727) (lf 286727)) (node (lf 57727649128457) (lf 123152416669792) (lf 57727649128457) (lf 57727649128457)) (node (lf 9002984002601856041108) (lf 675616913140924428) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3277079)) (node (node (lf 1400971) (lf 954855487093506088) (lf 1400971) (lf 1400971)) (node (lf 1482805) (lf 1130494776270176282) (lf 1482805) (lf 1482805)) (node (lf 1826911) (lf 7674728322658879438870) (lf 1826911) (lf 1826911)) (lf 3391835)) (node (node (lf 3557007381) (lf 9150666019036560490540) (lf 3557007381) (lf 3557007381)) (node (lf 112163408068740) (lf 5534653800828964536328) (lf 112163408068740) (lf 112163408068740)) (node (lf 66528037642341) (lf 7969885260326791331908) (lf 66528037642341) (lf 66528037642341)) (lf 774711504212951080)) (node (node (lf 15033663632) (lf 8265096208204882935862) (lf 15033663632) (lf 15033663632)) (node (lf 8707854107422429315212) (lf 7969741112153366380552) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2023603) (lf 1117004867103031372))) (node (node (node (lf 1597579) (lf 6641602578033813061672) (lf 1597579) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 1130496974085505032) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 135804250415255) (lf 8781559983183671934988) (lf 135804250415255) (lf 135804250415255)) (lf 3244331)) (node (node (lf 7527046280383705464964) (lf 1116985074618499112) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16577388695) (lf 1130534359360454692) (lf 16577388695) (lf 16577388695)) (node (lf 14967029966) (lf 747687701318516772) (lf 14967029966) (lf 14967029966)) (lf 3342697)) (node (node (lf 1237015) (lf 98962757861428) (lf 1237015) (lf 1237015)) (node (lf 5436399625) (lf 6272559592575707807752) (lf 5436399625) (lf 5436399625)) (node (lf 61030076604459) (lf 8560262142076933308496) (lf 61030076604459) (lf 61030076604459)) (lf 92366090600455)) (node (node (lf 29140078370853) (lf 1117015860944044090) (lf 29140078370853) (lf 29140078370853)) (node (lf 16040730831) (lf 972852292208689160) (lf 16040730831) (lf 16040730831)) (lf 8121147479) (lf 131950455947364))) (node (node (node (lf 13221568645) (lf 810740297943646248) (lf 13221568645) (lf 13221568645)) (node (lf 130303739076749) (lf 1130496974353940492) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526963769431) (lf 972858889278455828) (lf 66526963769431) (lf 66526963769431)) (lf 3391803)) (node (node (lf 1433739) (lf 819749696221659180) (lf 1433739) (lf 1433739)) (node (lf 11584825526706189451290) (lf 1130525563669954602) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6778806307) (lf 7674737337554715590692) (lf 6778806307) (lf 6778806307)) (lf 3391859)) (node (node (lf 5972877321) (lf 8855392017465150701620) (lf 5972877321) (lf 5972877321)) (node (lf 12101532535098593280008) (lf 7453160220494521352200) (lf 12101532535098593280008) (lf 12101532535098593280008)) (lf 16175194287) (lf 98965375107124)) (node (node (lf 810740302977712260) (lf 9150666036628746534988) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 132506252353741) (lf 8781541966586139164680) (lf 132506252353741) (lf 132506252353741)) (lf 136905708437736) (lf 9150341751067296202780))) (node (node (node (lf 1122313) (lf 1008898681950650408) (lf 1122313) (lf 1122313)) (node (lf 1433767) (lf 1130517865612050452) (lf 1433767) (lf 1433767)) (node (lf 136904298930391) (lf 738672805482364950) (lf 136904298930391) (lf 136904298930391)) (lf 3260747)) (node (node (lf 1187977) (lf 9150539918246993887276) (lf 1187977) (lf 1187977)) (node (lf 15235326147) (lf 1130525565549002822) (lf 15235326147) (lf 15235326147)) (node (lf 16577798343) (lf 8191291208715307974694) (lf 16577798343) (lf 16577798343)) (lf 3539325)) (node (node (lf 1286173) (lf 9150593965840568942644) (lf 1286173) (lf 1286173)) (node (lf 44535388921869) (lf 6272631650169745866760) (lf 44535388921869) (lf 44535388921869)) (lf 132506990739664) (lf 100064618643510)) (node (node (lf 2751782949) (lf 1117010363385856086) (lf 2751782949) (lf 2751782949)) (node (lf 14430134467) (lf 5534689831825006821388) (lf 14430134467) (lf 14430134467)) (lf 3219847) (lf 810733701544968220)))) (node (node (node (node (lf 548899) (lf 954848889621086236) (lf 548899) (lf 548899)) (node (lf 128104447402121) (lf 9150666047623862812768) (lf 128104447402121) (lf 128104447402121)) (node (lf 52232775721031) (lf 7969669056758351577100) (lf 52232775721031) (lf 52232775721031)) (lf 3490077)) (node (node (lf 42333143932933) (lf 963862685945610280) (lf 42333143932933) (lf 42333143932933)) (node (lf 93091568025196665124454420) (lf 1130512368456482842) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510338135) (lf 7674737329858134196246) (lf 6510338135) (lf 6510338135)) (lf 3318163)) (node (node (lf 99516339626131) (lf 7896026217641687826484) (lf 99516339626131) (lf 99516339626131)) (node (lf 1630279) (lf 6272523563778688778248) (lf 1630279) (lf 1630279)) (node (lf 66527500738601) (lf 8560226106682844512324) (lf 66527500738601) (lf 66527500738601)) (lf 92368305340456)) (node (node (lf 2886000675) (lf 100062672404534) (lf 2886000675) (lf 2886000675)) (node (lf 5436465223) (lf 765686706665242632) (lf 5436465223) (lf 5436465223)) (lf 1859795) (lf 1117009265149542484))) (node (node (node (lf 7158066364012550996100) (lf 7895981175048344272936) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 94569476931722) (lf 1130514566271811592) (lf 94569476931722) (lf 94569476931722)) (node (lf 122609976533143) (lf 7305586274501646270484) (lf 122609976533143) (lf 122609976533143)) (lf 3211569)) (node (node (lf 647185) (lf 6715425585324827770924) (lf 647185) (lf 647185)) (node (lf 450601) (lf 1130512369261789222) (lf 450601) (lf 450601)) (node (lf 193520556818520) (lf 8560036937906308562980) (lf 193520556818520) (lf 193520556818520)) (lf 3457387)) (node (node (lf 5838725143) (lf 7822338320538517733428) (lf 5838725143) (lf 5838725143)) (node (lf 5973352517) (lf 7453151213295266594824) (lf 5973352517) (lf 5973352517)) (lf 1630361895557480490) (lf 1080956278874701864)) (node (node (lf 88253503491431971867082756) (lf 136347495776314) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14966972615) (lf 7305793433487435923464) (lf 14966972615) (lf 14966972615)) (lf 7986667575) (lf 131948912394247))) (node (node (node (lf 11074183301) (lf 8855247895680004816936) (lf 11074183301) (lf 11074183301)) (node (lf 1062944631225090188) (lf 1130525561656688652) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6510288981) (lf 7674728321559367811092) (lf 6510288981) (lf 6510288981)) (lf 3547567)) (node (node (lf 1695919) (lf 954857684640153644) (lf 1695919) (lf 1695919)) (node (lf 4094074925) (lf 138002265882672) (lf 4094074925) (lf 4094074925)) (node (lf 57731139018789) (lf 909818389160394790) (lf 57731139018789) (lf 57731139018789)) (lf 3424633)) (node (node (lf 729097) (lf 963869283015376948) (lf 729097) (lf 729097)) (node (lf 99739700883462732043010058) (lf 8559964864919107715080) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 62129856913457) (lf 1008905281637974068)) (node (node (lf 88858040197222780681601030) (lf 1008922871475208276) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1080987069898670284) (lf 8560199052099731406856) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 25502318652) (lf 774704903854850076))) (node (node (node (lf 756683911430455428) (lf 1116985074618155048) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 62125695672337) (lf 1130534358286712852) (lf 62125695672337) (lf 62125695672337)) (node (lf 136354006221012) (lf 765694403246637078) (lf 136354006221012) (lf 136354006221012)) (lf 3342673)) (node (node (lf 1812111379) (lf 963864885371519020) (lf 1812111379) (lf 1812111379)) (node (lf 14161633475) (lf 1130522267282505802) (lf 14161633475) (lf 14161633475)) (node (lf 15235342503) (lf 7305793452179133595690) (lf 15235342503) (lf 15235342503)) (lf 3441023)) (node (node (lf 10537361557) (lf 1080962874132480052) (lf 10537361557) (lf 10537361557)) (node (lf 114912724082885) (lf 7453223270889304653832) (lf 114912724082885) (lf 114912724082885)) (lf 974931) (lf 1116992772475125814)) (node (node (lf 26940786663433) (lf 1080981565830103126) (lf 26940786663433) (lf 26940786663433)) (node (lf 12544308436063486623764) (lf 6272559594774731063308) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3482023) (lf 819740897981153308)))) (node (node (node (node (lf 1204357) (lf 9150548916650155622428) (lf 1204357) (lf 1204357)) (node (lf 1044928033423917192) (lf 1117024657037197418) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 103367511432038939215151126) (lf 7969732107153134878732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227941)) (node (node (lf 81000834017446539126980612) (lf 92366091010088) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1098977826827436180) (lf 1130525562596212762) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6376087631) (lf 7969930271034297679894) (lf 6376087631) (lf 6376087631)) (lf 3490145)) (node (node (lf 117108525670533) (lf 819754095341912116) (lf 117108525670533) (lf 117108525670533)) (node (lf 14430101703) (lf 7453115184498247565320) (lf 14430101703) (lf 14430101703)) (node (lf 7584161833) (lf 7969930297422576746566) (lf 7584161833) (lf 7584161833)) (lf 963862688294420520)) (node (node (lf 15235063971) (lf 1116992771199893558) (lf 15235063971) (lf 15235063971)) (node (lf 6375989323) (lf 7969759126551875895304) (lf 6375989323) (lf 6375989323)) (lf 991349) (lf 1117010364661170262))) (node (node (node (lf 1409392645) (lf 774711501998358568) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131661) (lf 1130531058946473992) (lf 26941055131661) (lf 26941055131661)) (node (lf 9076770979996205891734) (lf 8781325800401094754324) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3375413)) (node (node (lf 385055) (lf 7896017206044386557996) (lf 385055) (lf 385055)) (node (lf 8120606761) (lf 1130525563401519142) (lf 8120606761) (lf 8120606761)) (node (lf 15101321425) (lf 8560054952304818077732) (lf 15101321425) (lf 15101321425)) (lf 3342703)) (node (node (lf 100065692762246) (lf 918833287144243252) (lf 100065692762246) (lf 100065692762246)) (node (lf 5973254153) (lf 8559955857719852957704) (lf 5973254153) (lf 5973254153)) (lf 131957301805228) (lf 94567328596012)) (node (node (lf 99517413499043) (lf 9150539935839179931724) (lf 99517413499043) (lf 99517413499043)) (node (lf 6510223437) (lf 8191237149027105013768) (lf 6510223437) (lf 6510223437)) (lf 2023639) (lf 6346436651858344083484))) (node (node (node (lf 73735) (lf 7896026211044618059816) (lf 73735) (lf 73735)) (node (lf 3288719399) (lf 1130488178797658132) (lf 3288719399) (lf 3288719399)) (node (lf 729173) (lf 7674737328758622568468) (lf 729173) (lf 729173)) (lf 3293511)) (node (node (lf 3288473613) (lf 94564711350316) (lf 3288473613) (lf 3288473613)) (node (lf 1491118) (lf 138004279394352) (lf 1491118) (lf 1491118)) (node (lf 13134604253569890156580) (lf 7305793449980110340134) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3187075)) (node (node (lf 50031738724379) (lf 1008905279020679220) (lf 50031738724379) (lf 50031738724379)) (node (lf 113813212455107) (lf 6272586614173472079880) (lf 113813212455107) (lf 113813212455107)) (lf 132507192107241) (lf 98963160465419)) (node (node (lf 100616656707747) (lf 1080980466318475348) (lf 100616656707747) (lf 100616656707747)) (node (lf 1080987069898653840) (lf 8560226073697495678984) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 1941725) (lf 8855211860285916020764))) (node (node (node (lf 92368641532038) (lf 918826689671823400) (lf 92368641532038) (lf 92368641532038)) (node (lf 11216124826914795094032) (lf 1130496975025029142) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1558297154224275530) (lf 8560054944608236683286) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3473749)) (node (node (lf 12013707411) (lf 1116987273641672748) (lf 12013707411) (lf 12013707411)) (node (lf 5704884293) (lf 1130525566220091472) (lf 5704884293) (lf 5704884293)) (node (lf 16577519783) (lf 8781650071668893925418) (lf 16577519783) (lf 16577519783)) (lf 810733704162213916)) (node (node (lf 14832345229) (lf 1008906378532044854) (lf 14832345229) (lf 14832345229)) (node (lf 114912724033677) (lf 8560027915313891016712) (lf 114912724033677) (lf 114912724033677)) (lf 13651122103079349665842) (lf 136348770959418)) (node (node (lf 57727112241161) (lf 123152416637018) (lf 57727112241161) (lf 57727112241161)) (node (lf 119311307530389) (lf 7453151215494289850380) (lf 119311307530389) (lf 119311307530389)) (lf 3195149) (lf 9150404801462079504412)))) (node (node (node (node (lf 1335431) (lf 9150593952646429409308) (lf 1335431) (lf 1335431)) (node (lf 58827831877675) (lf 1130485978969063432) (lf 58827831877675) (lf 58827831877675)) (node (lf 122610110881991) (lf 8560054939110678544396) (lf 122610110881991) (lf 122610110881991)) (lf 3309863)) (node (node (lf 112710479093893) (lf 1008898682622050344) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282388647) (lf 137999715532836) (lf 12282388647) (lf 12282388647)) (node (lf 123160269340878) (lf 8191327228716233981974) (lf 123160269340878) (lf 123160269340878)) (lf 3424613)) (node (node (lf 954848892909928580) (lf 954862082686664756) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7047012421) (lf 5534689829625983565832) (lf 7047012421) (lf 7047012421)) (node (lf 16175145129) (lf 8191291228506517274698) (lf 16175145129) (lf 16175145129)) (lf 1008898684568207400)) (node (node (lf 12013887651) (lf 1117004865827602490) (lf 12013887651) (lf 12013887651)) (node (lf 7449862223) (lf 882780298319101960) (lf 7449862223) (lf 7449862223)) (lf 2040053) (lf 136348770959450))) (node (node (node (lf 4630683653) (lf 810740295796162600) (lf 4630683653) (lf 4630683653)) (node (lf 11068316686594672508964) (lf 1130485979237498892) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 5973401685) (lf 7969741118750436147220) (lf 5973401685) (lf 5973401685)) (lf 3178809)) (node (node (lf 1187979) (lf 810742498040643628) (lf 1187979) (lf 1187979)) (node (lf 33539064422427) (lf 1130512369530224682) (lf 33539064422427) (lf 33539064422427)) (node (lf 1013431976714764496) (lf 1044925280483147812) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3457393)) (node (node (lf 1543675913) (lf 954862083089530932) (lf 1543675913) (lf 1543675913)) (node (lf 7047094281) (lf 6272568599774962565128) (lf 7047094281) (lf 7047094281)) (lf 7584210991) (lf 94567328989228)) (node (node (lf 99517413499013) (lf 1008918473428697164) (lf 99517413499013) (lf 99517413499013)) (node (lf 101553901350691461298487312) (lf 7674737322161552801800) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 8121032793) (lf 756690505345335324))) (node (node (node (lf 1122439) (lf 8855256902879259574312) (lf 1122439) (lf 1122439)) (node (lf 7449468967) (lf 137998641790996) (lf 7449468967) (lf 7449468967)) (node (lf 8120967257) (lf 8781623037976501747732) (lf 8120967257) (lf 8120967257)) (lf 3457353)) (node (node (lf 5436219409) (lf 8265060173910305767468) (lf 5436219409) (lf 5436219409)) (node (lf 5033746499) (lf 1130525565414785092) (lf 5033746499) (lf 5033746499)) (node (lf 15638225063) (lf 7674737338654227218470) (lf 15638225063) (lf 15638225063)) (lf 3416479)) (node (node (lf 85232590957989897410068490) (lf 1116991671688183860) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 112163810721930) (lf 7969687068957837836296) (lf 112163810721930) (lf 112163810721930)) (lf 1085498367919587536) (lf 1116991672963498036)) (node (node (lf 12282290339) (lf 9150666041026793046100) (lf 12282290339) (lf 12282290339)) (node (lf 6107619411) (lf 8781623031379431981064) (lf 6107619411) (lf 6107619411)) (lf 25636552798) (lf 7527082315773431414812))) (node (node (node (lf 352267) (lf 7896161319033439420456) (lf 352267) (lf 352267)) (node (lf 12148170915) (lf 1130517865746268182) (lf 12148170915) (lf 12148170915)) (node (lf 15101304989) (lf 1044917583901753366) (lf 15101304989) (lf 15101304989)) (lf 3408215)) (node (node (lf 14161207443) (lf 94565114347564) (lf 14161207443) (lf 14161207443)) (node (lf 117111747289283) (lf 1130534362850115672) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108013066850189478) (lf 936857579513495600) (lf 1108013066850189478) (lf 1108013066850189478)) (lf 1116978478555529244)) (node (node (lf 6375596055) (lf 7822338321638029361206) (lf 6375596055) (lf 6375596055)) (node (lf 8707854109071898132676) (lf 7231871349203642138632) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2007219) (lf 112159514984524)) (node (node (lf 2751766537) (lf 136347495727194) (lf 2751766537) (lf 2751766537)) (node (lf 119311307415701) (lf 8559955859918876213260) (lf 119311307415701) (lf 119311307415701)) (lf 3293455) (lf 85768618328092))))) (node (node (node (node (node (lf 286731) (lf 9150503880653881835548) (lf 286731) (lf 286731)) (node (lf 7046766601) (lf 1117015860944076896) (lf 7046766601) (lf 7046766601)) (node (lf 9003002017000365523092) (lf 7231799293808627335180) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162395)) (node (node (lf 1663115) (lf 8855392010868080934952) (lf 1663115) (lf 1663115)) (node (lf 4094074917) (lf 1130496975293464602) (lf 4094074917) (lf 4094074917)) (node (lf 53332690034775) (lf 7969876227838769135638) (lf 53332690034775) (lf 53332690034775)) (lf 3473755)) (node (node (lf 5704491029) (lf 819754092120686644) (lf 5704491029) (lf 5704491029)) (node (lf 116561454579844) (lf 5682227753418909384712) (lf 116561454579844) (lf 116561454579844)) (node (lf 7584161893) (lf 8560181070686570725444) (lf 7584161893) (lf 7584161893)) (lf 810740300963545128)) (node (node (lf 1335331) (lf 8855392018564662329398) (lf 1335331) (lf 1335331)) (node (lf 8707854109071898083468) (lf 8191102041038283653128) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2056419) (lf 1008922873824018516))) (node (node (node (lf 1335443) (lf 6715389554328785485864) (lf 1335443) (lf 1335443)) (node (lf 90068884532267569981440010) (lf 137997836484616) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 122609976631447) (lf 8781587004781436207116) (lf 122609976631447) (lf 122609976631447)) (lf 3457325)) (node (node (lf 7527046286980976582794) (lf 1080956277062713384) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1107986125593821334) (lf 1130496976098770982) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1843297) (lf 7453232293481722200100) (lf 1843297) (lf 1843297)) (lf 3359083)) (node (node (lf 3691175955) (lf 98963160514612) (lf 3691175955) (lf 3691175955)) (node (lf 7047159879) (lf 666607514862911496) (lf 7047159879) (lf 7047159879)) (node (lf 58830516477995) (lf 8781650092559614853200) (lf 58830516477995) (lf 58830516477995)) (lf 92368037298216)) (node (node (lf 55528357437477) (lf 131948912345146) (lf 55528357437477) (lf 55528357437477)) (node (lf 13893198023) (lf 999873890375565320) (lf 13893198023) (lf 13893198023)) (lf 8121147447) (lf 131950724382820))) (node (node (node (lf 10000375941) (lf 8264952085320225423400) (lf 10000375941) (lf 10000375941)) (node (lf 95119165653132) (lf 137998104920076) (lf 95119165653132) (lf 95119165653132)) (node (lf 6510288983) (lf 1071938082557001748) (lf 6510288983) (lf 6510288983)) (lf 3440955)) (node (node (lf 1695883) (lf 819749696892747820) (lf 1695883) (lf 1695883)) (node (lf 4094124085) (lf 1130531061228175402) (lf 4094124085) (lf 4094124085)) (node (lf 1859779) (lf 8560262117887677497380) (lf 1859779) (lf 1859779)) (lf 3252619)) (node (node (lf 729111) (lf 9150539922645040398388) (lf 729111) (lf 729111)) (node (lf 1663051) (lf 7674521149379438624776) (lf 1663051) (lf 1663051)) (lf 131957436039342) (lf 954862086109429812)) (node (node (lf 810742502000967812) (lf 8265105231896812109908) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 123709085556881) (lf 7674755336560062316552) (lf 123709085556881) (lf 123709085556881)) (lf 136905708437720) (lf 6641602571436743295004))) (node (node (node (lf 73733) (lf 92365688094760) (lf 73733) (lf 73733)) (node (lf 16040452263) (lf 1103500665894404116) (lf 16040452263) (lf 16040452263)) (node (lf 136904298930389) (lf 8560027923010472411158) (lf 136904298930389) (lf 136904298930389)) (lf 3293515)) (node (node (lf 14026940553) (lf 963864884297777196) (lf 14026940553) (lf 14026940553)) (node (lf 13624729795) (lf 1130531063107223622) (lf 13624729795) (lf 13624729795)) (node (lf 15637995687) (lf 8560262118987189125158) (lf 15637995687) (lf 15637995687)) (lf 3359103)) (node (node (lf 15944730714125) (lf 98963160858676) (lf 15944730714125) (lf 15944730714125)) (node (lf 42336231399437) (lf 738665108900970504) (lf 42336231399437) (lf 42336231399437)) (lf 974965) (lf 100064618692662)) (node (node (lf 22542605918217) (lf 1008923970986836054) (lf 22542605918217) (lf 22542605918217)) (node (lf 14430134419) (lf 5682263784414951669772) (lf 14430134419) (lf 14430134419)) (lf 3252619) (lf 810733701947621404)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855392004271011168284) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447385737) (lf 131948912394340) (lf 128104447385737) (lf 128104447385737)) (node (lf 48934106488855) (lf 8559964867118130970636) (lf 48934106488855) (lf 48934106488855)) (lf 3522845)) (node (node (lf 42334217805837) (lf 8855401018067335692328) (lf 42334217805837) (lf 42334217805837)) (node (lf 99517816152213) (lf 1130514567479771162) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510338127) (lf 7969885235038023893014) (lf 6510338127) (lf 6510338127)) (lf 3375457)) (node (node (lf 117108525670547) (lf 819754094268170292) (lf 117108525670547) (lf 117108525670547)) (node (lf 12027664488512300269574) (lf 630578717843881992) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7047258153) (lf 8560262135479863541828) (lf 7047258153) (lf 7047258153)) (lf 918826692289069096)) (node (node (lf 11208532131) (lf 1116992771199811638) (lf 11208532131) (lf 11208532131)) (node (lf 6376005711) (lf 7231889363602151653384) (lf 6376005711) (lf 6376005711)) (lf 1859763) (lf 117656804606038))) (node (node (node (lf 1089541) (lf 774711500924616744) (lf 1089541) (lf 1089541)) (node (lf 95668988559498) (lf 1130517864806744072) (lf 95668988559498) (lf 95668988559498)) (node (lf 9076798002144061571270) (lf 7453160227091591118868) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3244337)) (node (node (lf 253963) (lf 810742494819418156) (lf 253963) (lf 253963)) (node (lf 8120623145) (lf 1130514568285077542) (lf 8120623145) (lf 8120623145)) (node (lf 193520556769360) (lf 8781397866791225835556) (lf 193520556769360) (lf 193520556769360)) (lf 3162479)) (node (node (lf 5838921751) (lf 7896125296833490157620) (lf 5838921751) (lf 5838921751)) (node (lf 7047094341) (lf 7674512142180183867400) (lf 7047094341) (lf 7047094341)) (lf 16175177933) (lf 1116985075625295912)) (node (node (lf 88255274378863047984037892) (lf 1117024657037197370) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16040714439) (lf 7453367386077380771848) (lf 16040714439) (lf 16040714439)) (lf 2040055) (lf 136348770959466))) (node (node (node (lf 13221666949) (lf 9150395800859894513704) (lf 13221666949) (lf 13221666949)) (node (lf 129753983254668) (lf 1130531059214909452) (lf 129753983254668) (lf 129753983254668)) (node (lf 66526963769429) (lf 7969876226739257507860) (lf 66526963769429) (lf 66526963769429)) (lf 3211591)) (node (node (lf 927837190414745734) (lf 963864884029112364) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 4094074909) (lf 138002668585008) (lf 4094074909) (lf 4094074909)) (node (lf 13134604255219359170628) (lf 972868784883105830) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3449251)) (node (node (lf 1269787) (lf 963869283418030132) (lf 1269787) (lf 1269787)) (node (lf 99740291179273090748661770) (lf 8781325793804024987656) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 62129856716849) (lf 98965375451188)) (node (node (lf 10846892702916925472774) (lf 1008922871877861460) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1008921229322190992) (lf 8781559980984648679432) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2056429) (lf 8264916049926136627228))) (node (node (node (lf 79174032212100) (lf 7822338313941447966760) (lf 79174032212100) (lf 79174032212100)) (node (lf 11215841098488869093392) (lf 1130488178931875862) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 136354476007638) (lf 7231889371298733047830) (lf 136354476007638) (lf 136354476007638)) (lf 3375445)) (node (node (lf 1812127763) (lf 9150548925446248644652) (lf 1812127763) (lf 1812127763)) (node (lf 15235375299) (lf 1130525565817438282) (lf 15235375299) (lf 15235375299)) (node (lf 16577847495) (lf 7674728333653995716650) (lf 16577847495) (lf 16577847495)) (lf 3473791)) (node (node (lf 10537361549) (lf 1116991671688314932) (lf 10537361549) (lf 10537361549)) (node (lf 130306155323595) (lf 7674584199774221926408) (lf 130306155323595) (lf 130306155323595)) (lf 811091) (lf 9328951354)) (node (node (lf 57727649128487) (lf 1117010363385938006) (lf 57727649128487) (lf 57727649128487)) (node (lf 12544308434414017740820) (lf 666609713886167052) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3514795) (lf 7527091322972686172188)))) (node (node (node (node (lf 1335429) (lf 1008892085149630492) (lf 1335429) (lf 1335429)) (node (lf 127554691580040) (lf 138004682154094) (lf 127554691580040) (lf 127554691580040)) (node (lf 122610110882003) (lf 8560027917512914272268) (lf 122610110882003) (lf 122610110882003)) (lf 3162407)) (node (node (lf 95118293082253) (lf 1080956277062582312) (lf 95118293082253) (lf 95118293082253)) (node (lf 134152566636692) (lf 1130534358689366042) (lf 134152566636692) (lf 134152566636692)) (node (lf 6376087583) (lf 8191291199919214952470) (lf 6376087583) (lf 6376087583)) (lf 3514795)) (node (node (lf 117110136348821) (lf 8855256909476329340980) (lf 117110136348821) (lf 117110136348821)) (node (lf 963883583311200390) (lf 7674476113383164837896) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8121032745) (lf 8560226107782356140102) (lf 8121032745) (lf 8121032745)) (lf 963862688562855976)) (node (node (lf 11476983971) (lf 1080963973644107830) (lf 11476983971) (lf 11476983971)) (node (lf 7449731147) (lf 8191120055436793167880) (lf 7449731147) (lf 7449731147)) (lf 958565) (lf 7114276871))) (node (node (node (lf 2483134469) (lf 8855211866882985787432) (lf 2483134469) (lf 2483134469)) (node (lf 33538124898341) (lf 1130534357481406472) (lf 33538124898341) (lf 33538124898341)) (node (lf 9076798002144061472918) (lf 738671705970737172) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3424565)) (node (node (lf 647199) (lf 810742496966901804) (lf 647199) (lf 647199)) (node (lf 991285) (lf 1130531060959739942) (lf 991285) (lf 991285)) (node (lf 15101305049) (lf 936838887815643172) (lf 15101305049) (lf 15101305049)) (lf 3375473)) (node (node (lf 117657878806662) (lf 8855355988668131672116) (lf 117657878806662) (lf 117657878806662)) (node (lf 7046995977) (lf 5682272789415183171592) (lf 7046995977) (lf 7046995977)) (lf 1957999) (lf 94564040146951)) (node (node (lf 99517413531813) (lf 963882476483821644) (lf 99517413531813) (lf 99517413531813)) (node (lf 7583965261) (lf 8560172030501967134728) (lf 7583965261) (lf 7583965261)) (lf 2023607) (lf 6641584557038233780252))) (node (node (node (lf 188423) (lf 8264961092519480180776) (lf 188423) (lf 188423)) (node (lf 7449485359) (lf 1130493676355878932) (lf 7449485359) (lf 7449485359)) (node (lf 8120901717) (lf 7674755343157132083220) (lf 8120901717) (lf 8120901717)) (lf 3342663)) (node (node (lf 5435957261) (lf 94565114003500) (lf 5435957261) (lf 5435957261)) (node (lf 1597507) (lf 138004682096688) (lf 1597507) (lf 1597507)) (node (lf 13134604255219358924836) (lf 7674728331454972461094) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3219847)) (node (node (lf 50031738740763) (lf 98962758123572) (lf 50031738740763) (lf 50031738740763)) (node (lf 927853687049044106) (lf 693629112627183624) (lf 927853687049044106) (lf 927853687049044106)) (lf 132507192107217) (lf 98965375500340)) (node (node (lf 11342766243) (lf 1117009263874310228) (lf 11342766243) (lf 11342766243)) (node (lf 1728595) (lf 8781587002582412951560) (lf 1728595) (lf 1728595)) (lf 137455329968348) (lf 9150359765465805717532))) (node (node (node (lf 1138699) (lf 918826690074476584) (lf 1138699) (lf 1138699)) (node (lf 3959857203) (lf 137998776008726) (lf 3959857203) (lf 3959857203)) (node (lf 1558297154224275482) (lf 882787994900496406) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3490133)) (node (node (lf 14161191059) (lf 1008900881242652716) (lf 14161191059) (lf 14161191059)) (node (lf 6778626117) (lf 1130531063778312272) (lf 6778626117) (lf 6778626117)) (node (lf 1108016365787955398) (lf 891820483057057840) (lf 1108016365787955398) (lf 1108016365787955398)) (lf 954848891969896476)) (node (node (lf 990878240020267148) (lf 100062269489206) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 121510062301325) (lf 8781388844198808289288) (lf 121510062301325) (lf 121510062301325)) (lf 2023669) (lf 954875280248963148)) (node (node (lf 3288670245) (lf 1080987063388209242) (lf 3288670245) (lf 3288670245)) (node (lf 117112149942421) (lf 7674512144379207122956) (lf 117112149942421) (lf 117112149942421)) (lf 3162383) (lf 918820090991296540)))) (node (node (node (node (lf 1597575) (lf 1116978477548732444) (lf 1597575) (lf 1597575)) (node (lf 58827831894059) (lf 1130488177992351752) (lf 58827831894059) (lf 58827831894059)) (node (lf 122610110881943) (lf 972854491231944716) (lf 122610110881943) (lf 122610110881943)) (lf 3326247)) (node (node (lf 112711552966797) (lf 8855446054063609479208) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388631) (lf 1130512369127571492) (lf 12282388631) (lf 12282388631)) (node (lf 15034212566) (lf 8560262110191096102934) (lf 15034212566) (lf 15034212566)) (lf 3457381)) (node (node (lf 954862087519248530) (lf 963869282075623476) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4765294601) (lf 5682263782215928414216) (lf 4765294601) (lf 4765294601)) (node (lf 16712016041) (lf 8781587038866296668234) (lf 16712016041) (lf 16712016041)) (lf 1008898684836642856)) (node (node (lf 15235113123) (lf 1080980466318344250) (lf 15235113123) (lf 15235113123)) (node (lf 14027448523) (lf 891787497708060680) (lf 14027448523) (lf 14027448523)) (lf 2007253) (lf 123154362826848))) (node (node (node (lf 9463472261) (lf 7527082322370501181480) (lf 9463472261) (lf 9463472261)) (node (lf 11068316684945203691532) (lf 1130488178260787212) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 66526426882133) (lf 765693303735009300) (lf 66526426882133) (lf 66526426882133)) (lf 3211577)) (node (node (lf 1187975) (lf 8855247897879028072492) (lf 1187975) (lf 1187975)) (node (lf 32439015923739) (lf 1130514568553513002) (lf 32439015923739) (lf 32439015923739)) (node (lf 1859683) (lf 7305793448880598712356) (lf 1859683) (lf 1859683)) (lf 3482023)) (node (node (lf 188437) (lf 8265096207105371308084) (lf 188437) (lf 188437)) (node (lf 7047159817) (lf 675614714117668872) (lf 7047159817) (lf 7047159817)) (lf 7449960527) (lf 1080958477897957420)) (node (node (lf 6641602578041397330052) (lf 9150593979034708475980) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 123709085573325) (lf 7969885227341442498568) (lf 123709085573325) (lf 123709085573325)) (lf 13872496543863466164312) (lf 8264898035527627112476))) (node (node (node (lf 1237127) (lf 9150404808059149271080) (lf 1237127) (lf 1237127)) (node (lf 11745452199) (lf 1103489670777962516) (lf 11745452199) (lf 11745452199)) (node (lf 991321) (lf 6272586621870053474326) (lf 991321) (lf 991321)) (lf 3490121)) (node (node (lf 9731940489) (lf 918828888695078956) (lf 9731940489) (lf 9731940489)) (node (lf 13356277955) (lf 1130514570432561222) (lf 13356277955) (lf 13356277955)) (node (lf 16577847529) (lf 7969885243834116915238) (lf 16577847529) (lf 16577847529)) (lf 3441021)) (node (node (lf 10470252682) (lf 1008905279289163828) (lf 10470252682) (lf 10470252682)) (node (lf 113263322349706) (lf 8191047997842755108872) (lf 113263322349706) (lf 113263322349706)) (lf 132507124990184) (lf 954863185621057590)) (node (node (lf 6715398561535624495238) (lf 117654455795798) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14430150867) (lf 8560289124092278980616) (lf 14430150867) (lf 14430150867)) (lf 25636487262) (lf 7822230220953321111580))) (node (node (node (lf 614411) (lf 954855486019764264) (lf 614411) (lf 614411)) (node (lf 12148170899) (lf 1130525562327777302) (lf 12148170899) (lf 12148170899)) (node (lf 14832804045) (lf 1071939182068629526) (lf 14832804045) (lf 14832804045)) (lf 3424599)) (node (node (lf 12013756563) (lf 1080958476085919788) (lf 12013756563) (lf 12013756563)) (node (lf 117111747289221) (lf 1130531064717836382) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108016365787725990) (lf 1044953867785797680) (lf 1108016365787725990) (lf 1108016365787725990)) (lf 1116978478823964700)) (node (node (lf 1286289) (lf 918834386253217846) (lf 1286289) (lf 1286289)) (node (lf 8117504253868195217548) (lf 7305658325498614562824) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2056439) (lf 112159515033676)) (node (node (lf 57727112224777) (lf 131948912394330) (lf 57727112224777) (lf 57727112224777)) (node (lf 121510330671253) (lf 8781316788803793485836) (lf 121510330671253) (lf 121510330671253)) (lf 3326223) (lf 85769020981276))))) (node (node (node (node (node (lf 548875) (lf 7896161312436369653788) (lf 548875) (lf 548875)) (node (lf 92919941079177) (lf 1080987063388291168) (lf 92919941079177) (lf 92919941079177)) (node (lf 9003002018649834291348) (lf 7453160222693544607756) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3195163)) (node (node (lf 1155085) (lf 9150539916047970631720) (lf 1155085) (lf 1155085)) (node (lf 4094074901) (lf 137999044444186) (lf 4094074901) (lf 4094074901)) (node (lf 6510338139) (lf 8191237156723686408214) (lf 6510338139) (lf 6510338139)) (lf 3490139)) (node (node (lf 5704687637) (lf 7527091336166825705524) (lf 5704687637) (lf 5704687637)) (node (lf 954875284410613892) (lf 6051162634893771505672) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129454227497) (lf 8560199085085080240196) (lf 62129454227497) (lf 62129454227497)) (lf 810740301231980584)) (node (node (lf 2617548835) (lf 9150539923744552026166) (lf 2617548835) (lf 2617548835)) (node (lf 1695823) (lf 8560036922513145774088) (lf 1695823) (lf 1695823)) (lf 2056403) (lf 116557293060180))) (node (node (node (lf 1597587) (lf 774711498777133096) (lf 1597587) (lf 1597587)) (node (lf 783720904639398026) (lf 1130511267736879112) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 118211661586583) (lf 6272568606372032331796) (lf 118211661586583) (lf 118211661586583)) (lf 3522861)) (node (node (lf 139275) (lf 1116985074618548264) (lf 139275) (lf 139275)) (node (lf 450613) (lf 137999849750566) (lf 450613) (lf 450613)) (node (lf 53332690018385) (lf 7969741127546529169444) (lf 53332690018385) (lf 53332690018385)) (lf 3391851)) (node (node (lf 5838659603) (lf 1080962874132086836) (lf 5838659603) (lf 5838659603)) (node (lf 5973270537) (lf 7231790284410349322248) (lf 5973270537) (lf 5973270537)) (node (lf 1630363545429098570) (lf 8560289168072744091736) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 92366090600459)) (node (node (lf 55528894308389) (lf 136347495727162) (lf 55528894308389) (lf 55528894308389)) (node (lf 14966972619) (lf 1044909887320358920) (lf 14966972619) (lf 14966972619)) (lf 974935) (lf 136348502524004))) (node (node (node (lf 11074117765) (lf 810740298614734888) (lf 11074117765) (lf 11074117765)) (node (lf 129753983303844) (lf 1130514566540247052) (lf 129753983303844) (lf 129753983303844)) (node (lf 729175) (lf 7305793440084505690132) (lf 729175) (lf 729175)) (lf 3506491)) (node (node (lf 1433735) (lf 819749697295401004) (lf 1433735) (lf 1433735)) (node (lf 4094124077) (lf 1130534359763107882) (lf 4094124077) (lf 4094124077)) (node (lf 1859747) (lf 8781650068370359042084) (lf 1859747) (lf 1859747)) (lf 3375481)) (node (node (lf 172041) (lf 963869282344288308) (lf 172041) (lf 172041)) (node (lf 58829979623499) (lf 7969669054559328321544) (lf 58829979623499) (lf 58829979623499)) (lf 1974385) (lf 954862086377865268)) (node (node (lf 810742502202318980) (lf 963886875604074580) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 132505178579089) (lf 7969903241739952013320) (lf 132505178579089) (lf 132505178579089)) (lf 1121531563521933528) (lf 774704901707366428))) (node (node (node (lf 139273) (lf 92366090747944) (lf 139273) (lf 139273)) (node (lf 1958063) (lf 1130522263658627092) (lf 1958063) (lf 1958063)) (node (lf 123159866687700) (lf 7231871356900223533078) (lf 123159866687700) (lf 123159866687700)) (lf 3342667)) (node (node (lf 1712273) (lf 8265105209906579554348) (lf 1712273) (lf 1712273)) (node (lf 14161600707) (lf 1130534361642156102) (lf 14161600707) (lf 14161600707)) (node (lf 16040878279) (lf 972870983906361386) (lf 16040878279) (lf 16040878279)) (lf 3383707)) (node (node (lf 1279055281468424212) (lf 1080962874132430900) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 44535388872717) (lf 7231862342004387381256) (lf 44535388872717) (lf 44535388872717)) (lf 958563) (lf 1080963975187660854)) (node (node (lf 57727112241189) (lf 8855446079352376918102) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734814781461) (lf 6051198665889813790732) (lf 46734814781461) (lf 46734814781461)) (lf 3318163) (lf 8855247889082935050268)))) (node (node (node (node (lf 1106053) (lf 9150539909450900865052) (lf 1106053) (lf 1106053)) (node (lf 92919873962120) (lf 136347495776356) (lf 92919873962120) (lf 92919873962120)) (node (lf 52232641372183) (lf 6272586616372495335436) (lf 52232641372183) (lf 52232641372183)) (lf 3178789)) (node (node (lf 80999653353768227677749252) (lf 9150548923247225389096) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 134152566751396) (lf 1130517866014703642) (lf 134152566751396) (lf 134152566751396)) (node (lf 6510338079) (lf 8191246163922941165590) (lf 6510338079) (lf 6510338079)) (lf 3408225)) (node (node (lf 117110136283283) (lf 8264961099116549947444) (lf 117110136283283) (lf 117110136283283)) (node (lf 13893165251) (lf 7231754255613330292744) (lf 13893165251) (lf 13893165251)) (node (lf 8121098345) (lf 8781623064364780814404) (lf 8121098345) (lf 8121098345)) (lf 954855489039663144)) (node (node (lf 11476967587) (lf 9150593966940080570422) (lf 11476967587) (lf 11476967587)) (node (lf 7449747535) (lf 7453250292487068925960) (lf 7449747535) (lf 7449747535)) (lf 1728691) (lf 1080981567373705302))) (node (node (node (lf 872488965) (lf 8264916056523206393896) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 1130522262853320712) (lf 1417261) (lf 1417261)) (node (lf 8191327264458147414166) (lf 7674521155976508391444) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3309873)) (node (node (lf 253959) (lf 7527082324569524437036) (lf 253959) (lf 253959)) (node (lf 991287) (lf 1130517866820010022) (lf 991287) (lf 991287)) (node (lf 123710025179345) (lf 7674611236765148987428) (lf 123710025179345) (lf 123710025179345)) (lf 3244399)) (node (node (lf 84023517546408279781031942) (lf 8265060178308352278580) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 5436383241) (lf 7969660047360073564168) (lf 5436383241) (lf 5436383241)) (lf 16175177901) (lf 1116985075893731368)) (node (node (lf 95119098552483) (lf 8265096220299510841420) (lf 95119098552483) (lf 95119098552483)) (node (lf 16040845519) (lf 7674728314962298044424) (lf 16040845519) (lf 16040845519)) (lf 16712130775) (lf 1117024658043895920))) (node (node (node (lf 13221798021) (lf 7527091329569755938856) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 1130534357749841932) (lf 1433647) (lf 1433647)) (node (lf 6510288981) (lf 8191237155624174780436) (lf 6510288981) (lf 6510288981)) (lf 3227975)) (node (node (lf 1187857) (lf 94564040261676) (lf 1187857) (lf 1187857)) (node (lf 4094009373) (lf 138003205521456) (lf 4094009373) (lf 4094009373)) (node (lf 13134604255219359170596) (lf 1044926379994775590) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3473785)) (node (node (lf 32437673631771) (lf 8855401024664405458996) (lf 32437673631771) (lf 32437673631771)) (node (lf 99740291233317385855918090) (lf 6051225685288554807304) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1657386792662138960) (lf 98963160465415)) (node (node (lf 10846928735012546469894) (lf 8855446078252865290324) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1080978823360118928) (lf 7969930263337716285448) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 2056413) (lf 774704904525938716))) (node (node (node (lf 756683911430455428) (lf 7896125290236420390952) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 91882494582086001678942224) (lf 1130493676490096662) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 136354476007636) (lf 7674611229068567592982) (lf 136354476007636) (lf 136354476007636)) (lf 3391829)) (node (node (lf 10134659219) (lf 94564711612460) (lf 10134659219) (lf 10134659219)) (node (lf 8338874188302428700867) (lf 1130531063375659082) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16577847463) (lf 8560172049193664806954) (lf 16577847463) (lf 16577847463)) (lf 3506559)) (node (node (lf 10537312397) (lf 9150666023434607001652) (lf 10537312397) (lf 10537312397)) (node (lf 114912724082829) (lf 7969732104954111623176) (lf 114912724082829) (lf 114912724082829)) (lf 811059) (lf 9329000506)) (node (node (lf 2751782921) (lf 9150666042126304673878) (lf 2751782921) (lf 2751782921)) (node (lf 12544308436063486509076) (lf 7231790286609372577804) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3383707) (lf 7822239228152575868956)))) (node (node (node (node (lf 1597573) (lf 1008892085552283676) (lf 1597573) (lf 1597573)) (node (lf 127554691563656) (lf 1130480481410842632) (lf 127554691563656) (lf 127554691563656)) (node (lf 119311441748167) (lf 7453250294686092181516) (lf 119311441748167) (lf 119311441748167)) (lf 3211559)) (node (node (lf 112711552868493) (lf 1116985074618417192) (lf 112711552868493) (lf 112711552868493)) (node (lf 1499191) (lf 1130494776941264932) (lf 1499191) (lf 1499191)) (node (lf 105784551419033653416149022) (lf 8560226081394077073430) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3375461)) (node (node (lf 117110136283269) (lf 9150404814656219037748) (lf 117110136283269) (lf 117110136283269)) (node (lf 5436399685) (lf 7969624018563054534664) (lf 5436399685) (lf 5436399685)) (node (lf 13282196226605860028456) (lf 8191327255104513048646) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 92368037167144)) (node (node (lf 12013854883) (lf 1116992771199942710) (lf 12013854883) (lf 12013854883)) (node (lf 6375989319) (lf 8560054936911655288840) (lf 6375989319) (lf 6375989319)) (lf 958549) (lf 9329000538))) (node (node (node (lf 4630618117) (lf 9150359772062875484200) (lf 4630618117) (lf 4630618117)) (node (lf 24741897609229) (lf 1103463281961631756) (lf 24741897609229) (lf 24741897609229)) (node (lf 9076798001593970114710) (lf 7969732111551181389844) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3473717)) (node (node (lf 647215) (lf 8264952087519248678956) (lf 647215) (lf 647215)) (node (lf 991273) (lf 1130534359494672422) (lf 991273) (lf 991273)) (node (lf 15101305041) (lf 972867685371478052) (lf 15101305041) (lf 15101305041)) (lf 3408241)) (node (node (lf 963870385950048390) (lf 9150503893848021368884) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 7047159889) (lf 6051207670890045292552) (lf 7047159889) (lf 7047159889)) (lf 7584211051) (lf 94567060422700)) (node (node (lf 95119098552453) (lf 9150548943038434689100) (lf 95119098552453) (lf 95119098552453)) (node (lf 62128917192781) (lf 8781532959386884407304) (lf 62128917192781) (lf 62128917192781)) (lf 16577650871) (lf 756690503197851676))) (node (node (node (lf 319495) (lf 819747497869492264) (lf 319495) (lf 319495)) (node (lf 3154468903) (lf 1130494775867523092) (lf 3154468903) (lf 3154468903)) (node (lf 8120967257) (lf 7969930269934786052116) (lf 8120967257) (lf 8120967257)) (lf 3408201)) (node (node (lf 3288473609) (lf 1080958476085575724) (lf 3288473609) (lf 3288473609)) (node (lf 4765294659) (lf 1130512371275055172) (lf 4765294659) (lf 4765294659)) (node (lf 16040927459) (lf 7969876236634862157862) (lf 16040927459) (lf 16040927459)) (lf 3375485)) (node (node (lf 85231410240267290920763402) (lf 98963160776756) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 927853687049044106) (lf 7305604282303086018568) (lf 927853687049044106) (lf 927853687049044106)) (lf 132507192074449) (lf 1080962875944468532)) (node (node (lf 11745435815) (lf 1080980466318524500) (lf 11745435815) (lf 11745435815)) (node (lf 5839167571) (lf 8191327221019652587528) (lf 5839167571) (lf 5839167571)) (lf 210014640652382) (lf 6715425576528734748700))) (node (node (node (lf 106507) (lf 8855355982071061905448) (lf 106507) (lf 106507)) (node (lf 3959873587) (lf 1130512368188047382) (lf 3959873587) (lf 3959873587)) (node (lf 15101305045) (lf 909809593067372566) (lf 15101305045) (lf 15101305045)) (lf 3539285)) (node (node (lf 10403111059) (lf 8855446056262632734764) (lf 10403111059) (lf 10403111059)) (node (lf 6778691653) (lf 1130534362313244752) (lf 6778691653) (lf 6778691653)) (node (lf 1108016365787955366) (lf 936856480001851440) (lf 1108016365787955366) (lf 1108016365787955366)) (lf 954848892238331932)) (node (node (lf 2080595991) (lf 100062672142390) (lf 2080595991) (lf 2080595991)) (node (lf 121509793800333) (lf 6272640657369000624136) (lf 121509793800333) (lf 121509793800333)) (lf 2056437) (lf 954875280517398604)) (node (node (lf 26940786647049) (lf 1117015860944044122) (lf 26940786647049) (lf 26940786647049)) (node (lf 121510599237829) (lf 7969660049559096819724) (lf 121510599237829) (lf 121510599237829)) (lf 3211535) (lf 954848888547131420)))) (node (node (node (node (lf 1204363) (lf 1116978477548781596) (lf 1204363) (lf 1204363)) (node (lf 58827831861283) (lf 1130493675550572552) (lf 58827831861283) (lf 58827831861283)) (node (lf 135804250415303) (lf 1044912086343614476) (lf 135804250415303) (lf 135804250415303)) (lf 3162411)) (node (node (lf 6346382602072256233604) (lf 9150593959243499175976) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 100617327796375) (lf 1130514568150859812) (lf 100617327796375) (lf 100617327796375)) (node (lf 15034212558) (lf 999883785980215322) (lf 15034212558) (lf 15034212558)) (lf 3506533)) (node (node (lf 954862087049461892) (lf 98962086772788) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 5973352519) (lf 6051198663690790535176) (lf 5973352519) (lf 5973352519)) (node (lf 136905372803241) (lf 8781650089261079969866) (lf 136905372803241) (lf 136905372803241)) (lf 92368037249064)) (node (node (lf 8338730055520019054755) (lf 1117009263874179130) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027448519) (lf 909801896485978120) (lf 14027448519) (lf 14027448519)) (lf 2007221) (lf 1117015861950873696))) (node (node (node (lf 10000343173) (lf 7822230227550390878248) (lf 10000343173) (lf 10000343173)) (node (lf 95119232770189) (lf 1130493675819008012) (lf 95119232770189) (lf 95119232770189)) (node (lf 5973401685) (lf 7969759133148945661972) (lf 5973401685) (lf 5973401685)) (lf 3227961)) (node (node (lf 1433745) (lf 9150395803058917769260) (lf 1433745) (lf 1433745)) (node (lf 1414163272303001642) (lf 1130517867088445482) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 7181475939) (lf 7674728330355460833316) (lf 7181475939) (lf 7181475939)) (lf 3506545)) (node (node (lf 5972877333) (lf 954862083760619572) (lf 5972877333) (lf 5972877333)) (node (lf 12101532535098593296452) (lf 7231799291609604079624) (lf 12101532535098593296452) (lf 12101532535098593296452)) (lf 13503521126143666798638) (lf 1116987274916986924)) (node (node (lf 810742502202319010) (lf 1080976068271964236) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 132505178595533) (lf 8191246156226359771144) (lf 132505178595533) (lf 132505178595533)) (lf 136905775456473) (lf 756690506016423964))) (node (node (node (lf 1368199) (lf 954855485616898088) (lf 1368199) (lf 1368199)) (node (lf 1433771) (lf 1130511268542185492) (lf 1433771) (lf 1433771)) (node (lf 123709622509781) (lf 7231817313704694988822) (lf 123709622509781) (lf 123709622509781)) (lf 3195211)) (node (node (lf 1187981) (lf 9150503889449974857772) (lf 1187981) (lf 1187981)) (node (lf 13624713411) (lf 1130517868967493702) (lf 13624713411) (lf 13624713411)) (node (lf 16040927431) (lf 8191246172719034187814) (lf 16040927431) (lf 16040927431)) (lf 3473789)) (node (node (lf 85772310036618) (lf 1008905279691817012) (lf 85772310036618) (lf 85772310036618)) (node (lf 1679437) (lf 8781343808202534502408) (lf 1679437) (lf 1679437)) (lf 132507124990160) (lf 963870384875814966)) (node (node (lf 1384489) (lf 117654858448982) (lf 1384489) (lf 1384489)) (node (lf 14295916739) (lf 8781650052977196253192) (lf 14295916739) (lf 14295916739)) (lf 3187075) (lf 7896017197248293535772))) (node (node (node (lf 1155211) (lf 8265096200508301541416) (lf 1155211) (lf 1155211)) (node (lf 12282388643) (lf 1130534358420930582) (lf 12282388643) (lf 12282388643)) (node (lf 14832803997) (lf 7305793441184017317910) (lf 14832803997) (lf 14832803997)) (lf 3490135)) (node (node (lf 7748434236364146507923) (lf 1116987273641754668) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 116561924366530) (lf 1130534363252768862) (lf 116561924366530) (lf 116561924366530)) (node (lf 1108016365385072806) (lf 1071978764487606320) (lf 1108016365385072806) (lf 1108016365385072806)) (lf 774711497837576199)) (node (node (lf 1843357) (lf 918834386655871030) (lf 1843357) (lf 1843357)) (node (lf 8707800064226900869260) (lf 7453232278088559411208) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2023651) (lf 1080976070084001868)) (node (node (lf 3288670217) (lf 136347495776346) (lf 3288670217) (lf 3288670217)) (node (lf 9003002018649834406084) (lf 6051207673089068548108) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3162391) (lf 1080949679992553500))))))
set_option maxRecDepth 524288 in
private def p25073 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x363c56340af815e16242be8a7f0bfe00e413182d1156e0a644614039838e00e456341c78106071a01cc039015a01ec4668aff1b1e093c1318ab715aa015c46e4d8f85a60a5c1508ab700ae062c12b81cb0c2a177c3148ad51b1e09b2466c07b007202b46ea88cd05a60a5c1508ab700ae062c12b81cb0c3217942fc80b91b1f033c02e8ad51adb034c06b8a4f146a285601e806c919b375406180cb049e098c6f08ab715aa2a5402b8ddf08e2376406988cd15e123ae1b78358919b0d6457b836f149d00e601c8aff14fe015405688cd049e097c56a8ac700f623766ec8d4515ed233605785890afa17fe16982bb83b20a92074c0851ad900e653f8055015a16242bb8dd509220aec03e8471152a02040b081c70026009407480f1158e29ac46682d3052e04bc14885ff038a177c551860f03120a2401c81aa919b02040ae80ad049e2b546ef80d302da293a36bc1cb0bdf179c30d42bb890e124424188dd142a161c2be8af1010a36240e38437158e239c46688eb097e149c35285ef0dae0aec6f28a9485770aec2e54d6b84c60a923e5c6e90d4f1b6c35340af8f9620cc4138703038e2b1c10e80ae8f971c0c413882d0f6605746b542218c3602e42f385fa838f097c11440af8dfe1c0441680ad02fe2b544178dd9090e2bdc6a28afe815b02bc05980ad152a05dc53f81c7044237a41698629052e0a842ef8ab715aa18540e58de70f96061456387031b1d071e0568a9502ee29fc02e88dd03be37b40e3813305422adc0f181ef154628d40258dca838f077c2c485771bd60a440dfc1bf002a071a6f5c5890aee37aa6f6c1df02ee29fc2c485770026009407781c11bd72a8c14981a7116a055445640ad815a02a4040815d02c205ac0b1816d002603dc5358a4f14fe00cc04785f30bc618ac6f481df027601c451a4de9816602a41368ad49bc702046f047cb83be08841698297016602b4054826d0c5218ac2ef85e30c2a17cc3e580c50452378c5638aff07420e9c57b8af11bce2adc1508a7f02ee2a540ae816b02da29ac52783630066024a6f3c0b3015e2bee0c581ca8f971f2c54a817702f229fc57f84a31a8a10742158af715f60c7c57347cb810237946f1849f15fd088606180cb04c6097c6f18ab715aa2b1c57f818b093e02cc05680a91bca09b454a86290bbe187c0bf822102aa053c3e54de582fe05726f1c17b02f229fc54a8de181ee05826efc26d1bbb02e46edc6290da617d26ecc0db04da18a42ef85f501720e241c58dd29baf011404f4dd5872e0e4c6e9cae71b122bc2063c0c705a5374605f82d29b9f017c131818d03b901c602d80708d770fec08f45eb8bd61aea697c5a10bb234bc2de4dcd8b0a15f40ec84f69b97038c0354dc9810205826b5c153152923a61d584ba91bb35ac46e88ff0b42176437285ef0d8e23a422e8afa91df16242be82a491d316842c2857d087216f428084f703b2145441848dd91ba23a457f84b10afa15dc2e248e991de15f42bb849111d2118c2e24d6b9ad6372447f48dd91de23d42438aff11ba032c24f4dc985a6098c56a8ab70b0a15f427b851d03d220c21e9c4570772143c1e948dd91ba0b4a6e3c59d08c217120ccc197033216422f6c5ed0da135ae15788c491f716742ea48dd91ea120c47d88ff0b42370c37285ef0d1a1b1c22b85bd08ae120c25483b10a02143c1d988fd11ba35ac2b14dc582a6059a6e1c5a10bb537062de85930bd21b226dbc59f1b6d36fe2f78dbd8dae172a6ddc3b91b731b642544db784f20a4247dc8fb1b6b16c46d24db189561b6634785e98bd21b642e548fb91ea120c21c88fb1b6217746d9c6e50bde1a342554db18b62166c29b88fd0a32170a2e0c59b0b8136be0c8802a9b57166c1ee84611b5536b62d485da9b5704542004da98cde1b6c3474da787b20faa6d2c59b0b8919c636686709b470e846d0c0e70199367e0348447168d36762cd85190b5a170a6cdc66d1b331b9c34045c18a3217026cbc66d0cf31b9c33c46358d9a18d26cac12d08251a462eb854f0dca1b9c35a43d38b7a12a436586cd0d210f2e1e580c107a5364e2cb843b07ae0fa2180c013004e0c026c8c083031e363e12f82269b1b016c10680709b1711e40c14d89810a0e94172835c9b0f167c1474d8581de04626c1cd83179e0c845de4d838ca22f4c1928bba9b03046401281c29aff09bc6bec6150da618a26bdc0c10305194619b831f1781180e32886b10c0535e626c84e30b2135de06280c9005535d62ca84d51ae7172c34d86cd0db906460c881930b2135c603083a5062935be0428a311adb0e9c1ae4d6b8a5a14c447e4d69875e03326b3c479070135962bf858b0861358e1c483ba9ac3038c0c14d5f81c6357602d806c9ab735146a646898da61a226acc0ef0235355e23c83849aab14c42ea45c98b3617226a9c4b307420f426a8c5210b5a171221ac05b041a01ba217c4350b0210ba6a7c4b70ba9353651584711461352e2d9843086ab021416f83549a930e7c1e84d4780b603940374d4589660e8424f4d4380b60394036435586d60e741aa4d41873e0c5269fc4810ba934f61a384730b961a0469dc6e70dad34e613082289a6f1b2434cc6db0d3134d62c385791a6714c4698c4790ba934be3638d2d8dce1b92695c3df07c200aa694c48507b611ca2dec5930b7926f61da83b91379) (q (ReplayFast.packedGroup 6 0xd345664dfd8856128a6f5c18b04b6015c0ef8a558bf2179430c81cc91df0e9c0638dd1148a03fc06a80d1159a289416980cb0b9e17342c2857d09ee13fc28d8d89079e0e0c021806c874f03fc01c83a7159a2a9c46e81c71572062c12d81df00ae0a5c0e586190bca17e430b85e30cbe16242be88ef14aa0a92567c3950732296e5658d89159129566f18a8700ba23740e38ab9148a01dc6a280e715a20e6c05c80d1144a293416880cd0022350a526c39b073a0e7c5658ac90a460b6c238835091df23bc6f18a8702f2351456843a7954e23740e38ab90316096c0ef8057052e072c30c85e50bf2291403b80d5071e02e44778de3150e05e4568834d80ee0e3c30b85e30cbe277c1d383ab15962b24291836305b60d324efc49f094612c42158acf063e2b2207fc0ff114b098c358c1d905a509c601f8d5e800701ec11980d3000505ae6c48ae281ff03fc46e81c704c6017c0b582d3054229cc0a08a2301c604f4035803f14b105ae52d803901fe23740e3826300be173416982a10d6228ec0b58231147e09c42af8a490a9a277c50b81ff114a086c43449df81c62952138c141142e01046a3416b80aa096403d816b04e229240738a4d03fe277c50b4a4d8e0620cc0668523073a291a4efc20103ea293451f8435808210d2138c0db071e09c20b5c177147a1cd40b5813d14711ac612c807b00be173411980d30d621ab43818833105a277c29b8495106a29f46d1855e8d5b017c35681f501c629bc52ac04100dd277e41986ff0a7a377a358c0d30466096403d805f00aa1ac40a681771bd607fc0fa89df01ce038c6ff838f1459277e119807b13be033400880850e76148c0358a2a93bf05dc02a8387027a29544ef839f1bfd2956035803f00822952358c0d300be379c6f581ff0d62287454080e3008237f26f5c5cd0e0620cc29b853d106a000c2af8da31bed379e2c485771b921cd40b58013004a058c0be829100d606f46f580d3006a379c047c08f04da17cc6fdc6d50c55296e13182d3054229d409e814114b628946fac03f00e12a8e0428a63873a0332300c60114531b142fc420783fe080451940ff84c6037c07f804700fe2a8c02f803905a60334150816d14c608bc6f0820703be37ec6fe8a291bea29d2514c1df070e017c2c2857d145213d41cf806f0d5a01540ff8dfe9453077c02f84e500de1ab40ff89df80aa0e1c2c3857d1452288c6ff839d0742356c51584371462148c20789de9bff095455b8a2d04e302e42a685fb04e2179e2f3862e9bfb077c54381ff00de28726fdc1df1be601bc35681771bf307fc50e46ad83fe286a103c3870b9a081c05480b31be237cc13686290bbe1ab46fb8d45074e157c6fc817714f629e42a68523135205544fe4df9951e2a342a685230a7d37de6f48a9302f629b26f4c17702f229f2103cde914ea37dc1038dec9bef017c6fac06f1bdb05045124de99bc20e1c2c2857d0006036c06b8de914462afc21a839f09e937a60ec80d700be01bc50e8ab7073a356c51585231125000e12a826d1bbe18a4001805500b2177c5398a770c3e3624111852314f1378603c807b15092ade06d80d71459298e0c680470b1215dc6eb8291038903fe131807f1546017c01c85cd0b1215dc1238de105a60a8414780df019a05b46f48dd7156e37b46fa82890b12161c07f8a5b14a2294c12a817714c537d60ec882294c701e41c380551bbe036c06b813d00fe161c2c28a1914c600f41ce839f014635dc1b982ee9be72a1c0bb8a749be32a140bb8a72956f17341238dd71be22adc6f64df194ea04f452d4dd780fe05bc6eb4ab780fe08c45398ab7013e01145354ded8b9a091c03f8a6f1bda027c0b78dea9bdf197c1a64ded808a37ae09e8a549bd337ac01e8de88d6307d454346098d6218226f5c1df00be037c0358de99bce2a6c0ff8a1e9bcf07d40fd8a249bc3076c5274ab782de29ae09e8a58949f098c16940398b9a00e4527807f14d6233413182471547065411648cd94d62a8c55b81e314d62a8c55b818700ae00e411785cd119a02a40598ad5048e097c1698a35852e3762466cad514d62adc527807f007208bc2e6824704be08b400a80251b922a5403c88cd14fe036c06b8af71a8628d2466c25f149e01fc116801b119a0e1c0664a7f84a6015c6ef4a6b949e05b454a8a6b052e00e456a8de1146a035c029823f158e094403d807f119a08bc16880af03fe379c06685df070e18546ef8afb02ee2adc1508a7e82db05b439a4de783fe035c6f2c62904d929ae527803915aa378451a80d700a608fc5638251045e031c1698263156e07fc0c5826d0c52177c30a81cb053229fc09980ef028e29aa6f0ca4f008e016c466806c9bb309b46be81ca9b1f016c0354d6d8daa181a527c03911bb1734467c249049a020c12f88c2919b00e42e680bb017e037c124824d1187063c1164039838e2b1c01c8ad50466293c06f81c7158e2b5401c8233149e01fc1188aa3008e02bc04f816f14d6011c0a3806d14691cde36a85f68daf1b5c2fd473581020572057c5890afa017402f82a5018d02b60778132807300e40ef80ad037e2a8c0fa8ad4815b00e40ef85890aee0a3c148804b0382063455b81e915a900e60e38ac70072233c478821d0e6e1cd4056807b015e02fc56a8dd915ee351457f8dd51ada377a057c0af038e) (ReplayFast.packedGroup 6 0x16142be899501fe055c2be8589054a374405780570bc623c401c80a704aa077c53c86210532062c0e586150bbe18a411082550a6e09ca50ac6e70c81178e2f188f102ae03fc2c2857d132a18867058abc8bc723c40ab8039014e09540ef80ff0b1215f403d82a51ba2285453c8aad00aa062c14c8afb0c2e178c3108223045e08cc5238dd7027a298250ac0ff13e715f42c289959b1213fa4c5c18b0c3f088c30f85df1bc909be3108dfb04dd23c670a8039072a055c05381df01fe16242be82a51ba2380c06180cb04be2654539852311e2000c51d816d14da2854117823114de011c04f817f093e29f423889f313152856291825503be1e524f9c5890aee05bc14882a712ad23c601c815701fe380c12f899514e6148c06580a713e61cd40b6817f11ba28ec24f823314fa125447849f3815200e40ab80ff1c06097c4ca8a730a4638541ca807d014e09540ef85cd14da37dc6a2855f13e629ea4cac0ff02ae380c12f80cb0afa16241528e15014e00e42e68a1502ee05ec14c8a691be237dc2918d450abe2a3c2a6899494d3372439a80f102fe127c09e8a6893e715344f94a1581fe055c701825f0afa16241528e1500ae00e41ca834500fa029c12a81df0532050470d8a151446148c0018afb1316285c30c816d0bca28742fc8d5b156e02e250ace0304be15f42c482a51ba202bc1ca81df0b9a08341238a1504e229ac2918003118e28fe1188a3e9c3716142be84f69c2b00e40ab80a701fe16242c2857d14e2382c5528523054a38540a08a21041a13da6ffc17702f62a0c5598dff0e69385655285cd0b1215dc1238a97051e08c445d82a7118d382e12f8e038b1215f415282d28be71b542f94ddd9bba09ba6f7c0db01a62abc4758a4093e7062c02b89fd13e6177c69dc62904e528a614b8afa8d8315cc2e58d3b0d8127ce2fa861f0172055411247ab8bb61e5e2e58d3b0dc91b7669686968c0f2b7c6fe8af286e735cc267423f8dba172a0abcde30072029c12a81df01fe384c6c48dfd02ae08fc5528ac3150a2af41cd826b80fa0dcc02b8dfd158605e41358dde86e7017406780d701a6288c50a8a4284d737f4561847102f201f402b8de3045e002405c80cf01ae034c5118a431c0e3822004c22f00fa015c2fb85f90bc61794303865f0c32073c0e682970012002c6e882d302b20d2c061816306be02340528a42847f020c12f8229047e237402e803d1c15055e7098dfd1bc600e4053825503be03fc0ab826b0a461e54541837315651e5603d805703160d3411186170d5f1b543104373807203fc0ef80a71c26055c1358523072a086403d82550b9a16142be817908e21e5447884f70a3a091c0da89ff041a255c6ef879700ba033c55b839f05520334168898a84d701ec6fe8d891bc601745468aad15da05e41cd8a7f019e088606b80d314562854523415780f637f46c48de304aa077c11782310466055c2a3854d04d60dcc5468aad15da05e402b834d07360882247ca290c310dce0ef83950a460dcc24780571c2a1e52247c1df072a148c1b9807b1c0601fc24785e50c320d345578a9701c20e7c02386af07a1123e03f85f9017205e4247849515022a3c4f9804701c21abe0bf809e86e701ec5258aa115662bcc03f804700ae0384051834d06be0dcc30b8adb0bc60b646f741579bfa378c12a81df02ae0e54291853f0d5e179430c87ab1566386602b834c8f57077c2e687ab1c2f146c2ae47ab8f5627f41a68e1588e22a0a0abc233046208bc03d8dfd1b12378c12a8a47151a2ab454f8aed00ae0d34023839b02f2185c30c85e30bca181c2fc86af017214fc06d821b02ae2ba26fec3ab1bf9055e03f8d891bc62a34070839f013e37f40b18aed02f2055c0758dd714c1384e07f8e118b0a15f427f4e0f955a28ac1a680d71afd380e03d8a41147a292c701834c9c1b17d436985f0847f020c12f8229047e2372705c0dd00d9382603f803d013d381e02e806d0b9e00f401f817491d70e744754e05872a0e6456e4e038c3205e42f28e018bf202e211fc07f04be08a411f820e8c9f1b143274a4d9bc60b4c14b82730c52177c2fa86150172073c5264ded8c361a2c3294deb80ae01645554a4d82aa2a0a1d3c18504590d360c581cc814f03fc01c834d074e033c6f5805d142a2a9c7018ab90316378c54380cf014e096c02b81df144a03645668d45041e2b440238a4d0bc6185c0e64a4d80fe2b3c310865f149a23ac565852308e2088c1a7822f06be028a475c07f11d537ae53a8ded069a0e9c067805b1429277e16d840f06190e9e1a6807f01fe2a9c01c8e011c062ae470280cb13be0e9c6f549df8316096c02b81df039a378c5438acf04b6015c30c85e50bf202e40bc8ad11a8a277c5664e0581fe2a9c01c834d1c062ae40c5807f1c022b3c12d805703be16242c2857d05a60a5c05780df054a072c0668de30c322a1c2f285f9017205e456883ab09fd380e03f825f045208fc11680150036037c036820e9c0301e403d8a871572372412f8025045937ae53a8acf04b6015c0ef80b90bf2179430c829900ae072c57d8185157223be12f822c874f05b46f9434d80722b3c07f8aa704b6015c0ef88dd148a071c03b8ab9074e23bc6f580b905a6032c1a68a751be605ec39a8ad11bff05fc24f434d8316096c02b8de3150e05e456881cd1a8a))) (q (ReplayFast.packedGroup 6 0x2a4454ac5850afa099c25382d3054213ea548c15508e20c2c1cb8a9104ce173403c815508e20e5c36b808507520d642e7835d05be0e1402e8a7e8daf014c574826701b20b4c14b82a1155a095c0c581ef0dae02e2548c05d14f20e8c5298abd010a0d64133854515030f1c0664a7980ba173c2e68a79010a0ea41ac835d05be099c1c28a7f81be033253cc079157a2ba4041825f032a08a406c8aad045e07bc53f8aca94db03841264a5581060984116802907520d72529c3a30b0a15f4041819504c215142ab84fa94a313c456445fd8bfa02e2526ca7d08e229e2525ca61072a2b1a524ca6108e22b0a360c5c50d822a52521c52306a128f620780a694333814573839115e1262e2fa80b8918702e46ed827291072b4c26f8ac882d705ac576483586ba2b8c16f831d15b51cde0f28724839f1b0c0e7472781ae09ca392ca5501711b0e6be82728ae71b6c36185728e470e6c6ea448f891e073a37fc00d01721cdc2f046cb95362ae404188c28d07017420e81348c87063c12446139c1a02e22f6c083032915de36d864280d701ac5438df90aee294c03581df1be91716034806a832b065412e822c8aef04042bb806b056201ac0ef8751028e287407180728aef15dc2c48290815b017405644938bda19d2147c5770b1229ac6e4816d0522009400988dd03790576374813f8db61a0a035c06b051e184c3928141027a20d2035c28f0c26224c392872902c2057400980f102fe05f444d806b090e124c2558143027e2862249c4870d1e1a4c36d86950d061bbc23a856b0bb50e9e36686ca851f184c2e288490b1215dc148828f0096040443388930e4e1c9439187290dca29ac0778dcb150e04cc09a8a1d052e0b44150814b01ae2a0c5488253074e107430d8a93092a1a2c24986818bf602e22e2c6130e5217145368161002603c452881471abe286a2e2c2830c26224c2bb857d1bc60ad44c588a70cda171437386ff0d02220c08383d914a611d4077811d090e05fc44d498b8b32184c44985770afa0ad445385c508721bfc44181071b4d1bfe309889308ca118444d849d0dfd20d65298a1d007e372a372ca6d14d6294233fc67f0d2a1bba337c6db0cdd1ac62e680cd0a8a038428d8562874f015c57d81cb074e2a12309c8350bfe2a1c3588a8304a6015c30988dd00fe000c37280af01be0b4c066829707520e8c5468a8f00fa036c4c5826d150a18b411686c5030a18640e5479584ae1e52473c5cd0786157a41ac22f038e17fc5428a87046208cc5408a3d008e190452981471abe2872419c5a70916176a415c6e505a51c0601e80dd1ab91bfe2438a928dcb099c00145ff9bc616242be800304ce17fa320c0df1bad18066df8640894f099c1d185570a890af637386e51b8501be0e385770b1216142be85cd0c260af401c80ff04aa129c413882d10661c0437f86010a6e14f427b84ff106e20d46c485930b42157c41884bf00de20ac3608a6b1bc60a9441282a90522208a415c1551bba035c6ad46c1950a148c546406f905a209c05785cf0aee16242c380e3086a01bc147803f0086208c20282c504ea20a41ec86c0894f0af407f861310550af630982bd094e20ae0f481f503fe2a5c51086ad808201c2332cd4d1439129e0e3857d0b12099c16982bd054a378c6f0873d0c2602bc413882d0e061bfc2538545019a151c067817d030229343d9849f0926054c54944a7870e0ea41d183af092a377c06d8af315d211c4547449582aa125454942bd84ce0b4c30980af038e0a8429a85770afa13c427085c30a4a0af435685250cca081c2c3857d086e15dc2e1853510560e8c25388f3092223b2253c6650402173c5728af51a5e103c21c84a70976239a415c0e30b9a151406685630022351a15ec8370b2616842ec86e90db61a0c36182bc8a4b17346a283af0ac6151215ec701106620b4413857d0b0e10dc415849114fa2b0c12882bd152605b46f38a4a857b0f6c0a982bd0f6615cc0bf85251a5220ba332c20115f9184e001826705a6071c358800304ce02bc2c4857d052e0a9430984df042a0844071804100d9184e6f18de10e7a077c6f58613019e02ac06980db1486363406283a907460ebc55b8aaf14922a3c5798ae915be2bec01e80a305b611c430d835f0d1619941a54d8d8b0a15f42a2851b09f5290e5218abf00fe34ee1d180cc8e7b09441298aa48c2737ac6f181df0b0a15f4136862d0d8a184c30c873d1a762bec27d80e303be083454b818900da09c40168a57051206aa69dcdeb03be073c552473d83be09b431686c50c3237ac6f08215039e37ac5418aab14421cf42a38545070e0ebc6ef817915651cf61918aaf01ce155c1d1873d01992a661d7849e8d63000c13386b082af0e5c1c9815694df03747044a6b81e2372251fc26704a6015c53f83870a8a151c6bf834c8bbf177c51f8a4294d301046c64a61957a362455d45e580ae095405c85f90bca18641a64a418106097c114822f14fd28ee02b81ce91e302e4475c48f15f5188636286188c0316142be883309ee146429b88348bc707840f58a1e8bbf08e41198a9884430e541cc8157955a362455540a780aa02e4300812e800703fc01c81df014e055c4788221155a3624555839914e201546f782551c06032c12f8dff154a000c03d8a41017223ac2fa8aaf0bbe153469d422181fe) (q (ReplayFast.packedGroup 6 0x3fc46680030e6e179407f88cd1c2219541d885cd0abe01e40a68053154e17dc05c81791be637f456845f780a617dc2fc86d50d8a197c30c860f1572020c12f822d05a61b2c0c2829703ca072a307cd891596025c03c8523069e0ed44fe45e586460ec413382d30c1e178415085e48c1f183c41a81cf0e7a094c0a88aaa906b099c169829700f2014c1d783ad15562b8c0f5825302f2290405c88eb1575183e56483ad02a213c40e7860f15711cde2a681ff1129195639b88cc8c47032c062822d045206141178dd88c1f095c553460787460eb456f45f5875e0e8c57945e5875a050453b45258c462b0a247c48f01710d761c3849f14322b7c1aa84af15ae0ccc57043598c9a05ae36a865e81b302141ac40a7871a0e240b54097812e036404b80a704c603fc2708524814f029c1ae8097090617d46a28079155e2b3456f860703d636240bb8ae9072a17945208abe8beb029c1ae8097106a00e46a28aaf159a094c0e740a7906a029c07f83b10bc317342fa40a787620d7404b8835094610242e6860f00720e3c2af8737000638446fe841b1c06097c053854d0bc205dc0aa8a7103d621a22f0c38f00f2178419c81eb0bca2b02053c079029a2a9c6f98a7501da0a64053460f87620d7441a85cd0c1e093c2a285630a02137c44182531555183e41a83b106ba073e02985cd04ce0b4c2a282970a8e158c28084df11062aac0f581ce86bb20d41ae80ff0616025c24f84a30afa17342c382650a8a13842b184af152a10ca1aec30b0b0a15f427f83230616025c41a849f13e619541c8831d0c1e02141ae826705be151454e8ad893e716142be824f0a8a13ec2ab8aaf04a62b3232ac3230616025c41a84a30812014c2c2857d04ce15142a384fb0aae27cc5578acd061a07ac32a82730c9218c24f9c2d505b62ba4478c08506b920d604b83af0756384a39bc25504b62a9a06cc0d701b2351456646bb86163842358c5cd07620e3c6e985f584ca17d42a246078c0e29ea307c32706462bac2578ae88beb13842b145e1955637f41d58a710946106c0a18ab0801b020c2fb86d50bc217d4369860f00f2014c114822d045e00540128185031e2a5c01881f7001a06ac0758283064e0c7452b8ab10d762aa224ac49515ba2aec1c48a5315bd1256185839107162af45298ae882a31734130854509be29242b1409782a2025c6c48ae3063a0c8c56d835515e5025e0a8809701ae2b4204bc09702a22bfc57683950c462b0c291849501fe2aca24ac09702a22bfc3118ac300f20534568800303d6179424a88668c47014c041819504be071c559822d05a608bc12d8185031e0a5c55081e503961854369862904da2b420a8c09701fe025c4f9815084b3186412d82d3052e07bc51d415188e2025c391817900f22bc40a88259157a098c39b86b084b3097c0a8c09708e22bc43118abd04b21c8c0bc807900a6054439b80b882a3025c2388af10c462af412c85f90d8a1864169829702a203fc5564623812e11c4578872302f201e4311873781ae2b2a358caad159618be0f585e48c47014c0418195045a2ab40c2818f04b61cdc54f415180a607bc57d4097812e05440428d89075220d21a6c08507520d7400e834994da15120a8c26702a20e8c04b8aed11e201e403185450aae2b445248afd04062b0c1a48de900ba0b4c07382a1019a0854385434984a2080c06b805306522b8c2788ab303160d34392861906921b14311822482a3099c04b8aed15e60e2406c80530c5e15142a3815115861ac40598de905a60a5c1508ad115661b5e0f582731afa2bea358c09715da0e2406c807900a60c8c57184f109be2acc57e8257031607cc39241518a8a151c04b8af301b223c403c80530b9a020c0ca8229045a2acc117801b031e033455081e515a2158c12682531bba146c04a81510f6d18be04b8af3075a0c8c57140d181ae0344522409784ce11c40bc807900a6025c1d185450a8e155c5248a9d157a2b2c57780d704a2080c139862d0c5e1b1434586190bf60d3405c8aad072e13c456e40978b9e173453e8a4d0dae02146c4835906ba00a400e801705be03341c280970d6207045488323063a2b6236bca4d0a8a29f4238817900f21b5c540c5cd0ac613847014a4d94fa11c40bc8079070e0eb41d48add0dae2ba41698a4d01b20a5c076840f014e09445654a7d88e205e403c8a7d14aa2afc1918a6094fb2ba455e80d9071a020c0ca8aad159607ac5204a49810608b400d8a4894db02145408358949317340418229045a03340c78a6c91e323c4524814114f929261338a490746151454d8a9d810a0d641ae83c7003a033254dca49074615142ab847111e22bbc70184f106522b72524c2670b9a292404283a906b2173c1ae82df070a007453f4a91953a2b2453cc23100dd29264788141149923c60aa805300ba292413382d3052e0a8455981ef11e20e8c2a2854715222b42478c1ef04ce0b4c14b80530b9e173457980d911e229e457648f195e601e41c48a9b1586095c4784a9b95e60e2403c8a4115a12926029847104ce0b4c14b82a114920e8c54a84a70a8a36245778547155a07cc5658a9181ae094c0e74a4980ba099c238815500f2173c2e68a490dae29e604283a906b20d7406682df01be0e1236bcae9071a1b5a524ca9108e2055453c8a49071a29545744a918616) (ReplayFast.packedGroup 6 0x5620adc07902b50c3602c830c83a3015c0e841cd80ae0732097c055025d0d2e03e834a869f01f41a7409180ee0242145c59905150fbe2cb83ee87db165c1f643eb8b2e0faa112c07b04490d4603e835087d3165c1f444d58b2a1352266c5950999133e2ca84ce8cfb1b3433e46598d9a1962349c6cd0d3519a636d86688c7f1b1431f464b8da6262a31cc64b0c71189e32586268c1b192c306468b8d2a1a4a343c6950d0d19d634a86748cbb1a5432e460b8d2a182a335c6bd0d55196e35e865a8ccf1af434e465f8dce1a92324c6490d65195632486a28c5f192433546118daa18422e5c6e30b95189637085ca8c471b7c2e5461b81ba00f46c7461988fe36aa30ac5af1b8d184e0308d408c1f03946a4460781ce354a051c07f01450a4e2cf829283bb017c0ee4357810a0d5a1adc08506b508b6041822c844f020c1134229810608a2115c083045510062ce84008273017409c407380b601ca050c07f0141027e03f809e814b01fc052413780ba04da09ac05d0269101e2ce84068807167420143ff8b3a0ffa202c59d08090a462cf8290852b167c14a45c38b36170a2e3c59b0b8d057e040815e862b018418a40a78716029a2e0c5ad0b8118161728d708bff039421a45fb8086357a2fcc009146117de0048a2e8beb002451645f1801228aa2f2c009144d177e0048a248b8b0024511453d80122882292c009143d0d760048a1a869b002450b434980122872147c009146508860b7822084d7099c69d42598d7a1892110c0df00fe028404f8d33030504ce02e8132840f14c412341cf8082357a0cac4b907a10586258818282af07a40f78b9e82a3122c47240d18c92199a05cc5f10da6181205bc02700260c12059c18d038102a60418d38812f0f6c69e4093881e26d2036c61301250036066801100d9002600681950011003600485ed001a05b446e809700de17fc14785de812f002407f800d0102098c02f873505a605f406683af054202e453a817b15a10036004826305a60a842f680b91bee073c04b400981a202a40408161004a23bc05480090b8a02cc01c815102da2374037800d0a4608cc52340b39bc6099c70140a9817202a4059800900a62a0c54381eb016e020c0e3825f045a08bc1698185146902de00480b9015202cc04b8a8504ce0b4c14b84950a8e02dc2a240b98172055c0cac19501fd055e05c80d19b1216142be815709fd02e605c814104c60b4c1508009028e1b9205cc0b901a2035c0048a86817316242be80b9049e0b4c1038de30549081e0048a8304a62a1a05cc2070012171405c853d007102e61038387017202040b080191bc6099c2a280cd01ce2a02103c0b9040e097c110807b00fa2af2110c0090b8a02e4103825f04ce054401c800d0a4618bc55642079bc6380a05cc009150e2a3454180b907260e245498d45151d02e60f58009151a01f402980b9148217e404b8a850d8a099c30c8a2905a5073e1d78d450bc1065602f83a904ca0d242f041579b1200241d488f1004e0b7c6e48a89063a2a2a0a8cacb1572148c56a413b896210ca068c16d01a102de1d183ad151e0c8c545409780121b02006cde314e602040b080f102762962004c067012e00241c380b702a200e407f800304d60d741cc82210c1e292c0f5800c82a300241c381cf012e018c13382d30a8a0a5c2a38151032a129c1a6815700be07640738d45019a0964103871882af02dc6a28259092a055c559449580a61b5a12ccacb07262b420cac1cf001205441c382670a8a02d404b80790b9a2b342f08563155e146c0f58a3f10c2086c449415184ce0e1c12c8151032a0d3455e83931a8a2b0a1aec0090e46073c57b8af307320e541ae8d8915d109ae5678ad482a30e1c52a8151092909665668ab904c22922004c0970bca17d401c80ff0006195400481ff001b014c03185850afa2184449821b0a4614dc4ca8e0e801317d407f8655000600e42f281cf012e01e40a680530b0a15f40ca800d0c1e2a940f588930a6e13fc1858a6104d637c405c80091bb900360e785e5032a17d407f8655007201e402983a1001a02e40bc8524801b032c1698297039e17940ca839f0bea03fc32a80390bf21b1412c85f7001a2aaa2fbc05303d6188a12cc2591549065655f825f032917d62f281cf012e018c13382d30bee09442fd85f50746129c303805f03b2081c38c8da08c0f099c0e782d30bca17dc12885fb0bea0e8c2a28547094e01e40298d45156a2acc1018179118517d614b8079155e0a842f08a7b0c0e17d40768177147917ee2f285f704a2099c1698297039e01e402981eb15f6186c30a868b0da617ec31480b904e605e42a385f50a8917de13385e5039e06541d184a70c1e2b142fb84f106522aea2fbc5e5039e099c0ca83a30c1e129c5628203069a2af4169829700f2053402985850afa2a946a284fb0e7a123c1358df6832b0b4c14b8053157e020c0ca81c7045a2abc117818503d6094c6ec400d81960e7400682db155917960e78097159a179456a80ff00062a9c2fb8ac914b60e7c3078ab90a4607bc449460f84be29222fbc0ff0d7517960e78acd00f2014c1d184a704ce2b4c52482d315720a5c2f28a51154e35140f9825715a205e424745e586162a540a08a74839f0ec42f28387016e0e2c1c783891ba61ac40e745e58762025c2e685e50abe)))) (q (q (ReplayFast.packedGroup 6 0x1c243878d5b0e3d1e2602e805b0f121d9c3d18d5b85ee0a6459f4d538a320aac6a6c3b90ecd04a66a68c3c824b04a409286fe9a9b0cbc00e800f060a0504030805d1a930c8c63f4d47987a017c02e8d47065e05046948c669a8f017c02d806116fa34a418b8b7a9a530074007830497bb30f402d85c31a52323c191832117b9323e030805d00b62efc0a08c8e988316bc2e146ef8dde30f4030805b18822f5c1918d168ddf30f46208da500ba018421785b10dde0ce466f46ef8ebe0c7c3774d418b62308269ec5af1a6534e60f081e5174534ce030805d07ba10ca694c0c90b5e128266fc06100ba016c5eb8b49081a2efa668c54509f930f661e8ac49883032452084a0987b30f4064849e987b310402d85f90b36032405e8c3d079a23bc64ac0c9017a0f44622c52d079930f602e805b1879310602d85f90b36017423385af0b8630f405e80c907a20f3434e86e6987b32540a08bd08ddf018402f805d191e0a6466f46c18bb61b043774c2d8b62170a5d3c1e1174d3096007801b0a620712611cc23054e0aac3824c238e120ac43a04c2180be017413c82a49813094c3594725884204d205cc0d502f205942388725017203aa57fc18715fb096c0e64afb808601c2075c0eb02ca05620ccc19903b9056e238815a95ef01540bd868090170f8c3a2c2ed0b21074612b81d08d0f167c6aa46478c8e1a1c23a46f58dea040c083880a8deb1f8c082893e8de31d1437881070de91d1608281030e892bd602e8135003e0332579c3dd15e316dc2c84aef85ee1f2e25f84cc8d0b0bd428484cc8baf121c342856d0ad6149c3e585d68d0b121c342847295db16842de4aeb88961414269c2f714790f9e2b683e709a52ba62db842c948b14dc25f8a450a4d11ce243847295cf12fc34b865f0a4d2b960a584ac95c714c404e824895c31a4c35c4adf80fe020c56ec1b504892b6e6ae820e95b3148c6684ad7820a2aaa56ac2a70eb52b462cb827703392b3e05d8182959b14642e14acb876a153a564cac918120d846024ac986c60d946414ac78b5a170a1dbc3b71b71290e5218aac958b16b46d24ac388c62902558c47915612b0669685d8957f19d41f44abd89020e0255dc0c305a52ac62968ab095730c141c14ab78cce18da552c07f01062a9255ac47708be28c2559cab3034606a43904ab38e0e06943a64ab1810a01fc1e18380955f12fc2674aad889e1bde1ec83ea8de71bcc08281030e8d1bce37981070ded2aae1eb843f07d52aa62d5812d087e04142098d9707d519de31c8676954f135c2c84aa58a5e0922550c66b0a512a7e3cb85d8833b0b1c0ce450b8a16140c3954a9d8a12370254dc3d107012a5e24983ea952b031405d83d095270f64516ca2d047d21b652183e88c03220417a886c833b086c300419b833606742c8435987220b6c186835906a12a4625884a0951f0e5416d830c8c9701f41c9864a95172a2c5d381ef199d2a2e10081e903fe2e1a15ec2bd0d8d29ee02e8a7a951312fc2694a8785e60bdc3bc4a8386c60d845f74a818bd61b3a53fcc41188a148c61e4a7d97ee050c5f1415d82ba11d253dc061085d29de07380df17e926d64da8c25072a308253ac471069529ce19c832f190926d61c489b494e3148c6164a6d8106097c06640fd81fa3722530cb4d0a462d0a52dc04f0055296626285b50b21088e12881890462088a342c6870dde1a1433585370a4e15a42eb4a5794ae2964426850712d129662888503108d295e4b7884b0a16259a529c699099d29462458db31065293623b85d4824311dc1ff411d8242004c08e4a4b8a6e1762524c0f102bd291e1ff85811b49291626686930d510c262cb8a4307dd0bfe17f80170611290e33a8624948316bc6d24a3f890e12aa51ec66f0d3213342b683e8946b16dc21b4a3387ba100a518c3dd080128be2cf85d48c8b19c43224a2d8ce20faa306c60d0b9528ae0da89de9453044c2024a27822a0a4a113c2750585063e0c78226944b045414a4a23897e14aa510c25f05a5001602b86530c9e17bc70080050399287e03f8a7e943b0124050460381b223c416f8d56825f015420786a50c0604ba01ec03d0141286e2988382943303f40af44ed837e070413d829084df08c40c4826e89cf139c276859091f711f447d4a1788fe17524fec2e905ce16424f9c47906f5277e13c8d86936b0e3c611499582e617524c5c0111ab923be23e85d491d7046c09080f31b0d23962048134919b03bc09b48c38d9a0c1244ac13300263572300c601057d220e16e831485470a8c14e85908a97094c2a5853e906b099c6b4473784ea0afa392c36701211c8e23e84008e330e7c1e646e78ab21752372c02906051b8e0c881c08dc3166c2ea46df84a6152c6bf81cc8db7042c0d8802a8daf0fec182461f83220712137c25104de088a047c2dd06090006119825100f6023c000861e8dab01046c746d381ce060a366c2e305c21642365c04704860de405146c584861752360c68b09511af607383cc8d7701046ae4221808a088230fc2510c3d023e03b808e80db01dc03646b380ae1c92247c057091d1ac601f8d5c892b094c24a46ab80fa290a352c39313bd1a8e2808d828d3b12046c5469b80963602332c0090cc91a566f18e068ca30ce432844d18b2a1342269c59509a5072e02b81ca844701ec111415980f2) (q (ReplayFast.packedGroup 6 0x3ae651e8eb78cae0d0a75ac69f0cba0d0a759c6cd060539962258e649c7b165471e4e2b9c561352758c2f91cc5099613281989d5f1afc2544ead87c61642755c34505e20dea6c9cd9908e91afe34586be8147028c024c04902e9124e2d184931b253aa61798d92955b041c55640a382ea037c0514ea79b1210b2752c44b131d365e0568d4a9b1b36344b1844b1289363622b84511279260e2288982953701fc04280bb018a2a6a21dc43b0896116c6cb89c888773634228843a9b1b36344e24ea3862a13e221dc43b13d13a8602d805f04293a7e157890e9d3b122c24389469d37116c22489489d33143c4b54e9788da0ffa74ac08100fe05d271cce3907053a4e177802a9d230a9c3b44e8f854e263a2ebc3470bad3a362808ac69d1713ec27b8e89875a0c52743c5370b4e1762742c5370a4e15a42ec4e838a3a170a740c1a9059635d2239c3d908e539fe28785091419231e15788c69cfb14b43704e7b85961f424eec48713b920be0d481a7105d15be31a856f051539e62da84c70b2139de248848713d139d616682cb0f9d39ce1d984a89ce334dc2de4e6f835220b24f2c49113c939b615389809cd716cc2c84235846a37c2734c52f0abd399e1eb8e6585ee398e5778abf957e1a7a730c44b05ee0fa272ec39d1cb9397e1ec886c94470be451e4235897e2bb436486990d4e133c11a8a229cbb0f0c06c4e5b811a05a2704ce09047d027e06f809e9c3f165c70f4e5588f23952724ce490d3d38b621c8e2c9397115c4e54e598b6a0a92436c59710d9377e2cb8ddf0c493896712828a9bbf19d46ef4e578b62393a721c59708a2390a72ac3c30975394e2da8acc9ca3142457747458b06170a175c2eb0e89393e28f85c29c9b011c0504e4b81c20282724c67507dd391e2378ae89c0f0e7470347ed85521fb2722c3d71459390e2848df09c83122c6d84e3f85ca0e941ab4811887a20423d5c4870f5538f625f83729bb7376c2174e3b8b6613fa71cc8f1073a0e1271bc02711e1277624589dc945311f417e8a289c6b164c2ca89689c67005c0e14e319b9205d2717c3e3005537ce0138017023d354e6f98d529c5b16cc2164e2b8cea1a7a714c50f0b79389e4af848707a538962b883ea9c47039c1e84e2187521512706ce0d15d9387e22a8df09c3b202c4784e1b87721b6270cc6a71c2b1adc2a74e13890e36c26cdc5c30b9216bc23346a387ca1642328c6a30ca111ce2398d9b07d1384607782a49c1f0f940988a349c1b0bdc51e86c89c17282424389fe8d5312fc29586a91c131a4c5774e078752157a113c2c5044d381617b8d929bff19d43688aec9bfb0c5427f4dfb8a6e34ba6fcc5930b2e25126fbc2c5059a1fe26f9c2c5059a1ff26f8c5e90d922bb26f7c7e70592249a6e2c6c90b791fde16282cd0fed36fe13085449adf248c16487e29aa7249416487e48db706e436d412f82f604ba36fc1ed0dbd00060698000892b035c24a4bdd87622f7268cc2c91b892e9e1948ba695e7354c68c45d78a6e175a0adc17902b52aa62ce8af28d570f5c55446a5872a1aaa02cc0590d492a361c48dbe8f1312043c44a85801235ba52ac07900fa2a346c4807b150a17b452a8e109a7b118469e4cf1809e0c0a676ccf119da0c745c84deb808e07126f4c30307fd379e13080cc9bcb0b2c6f0c1a90479377e0838aaa948f174c5234ddb95d202b26ecc51d158d375e17a84d49bab0bd42664dd3804a004c0e14dcb8b1e0a920e8c18b03a12a2617c8a889b8f11dc2004d4d82922c6a04bc491012d2f7619180b88d472f74351465197ba2f4c3288bd897bb35345ee40dd8a26143c451403d81ba00f26e1c4c7005536fe16c8361069536ae07180729b4f012404f4da1965e05046184d97887e11146c6c44913a1362e0218d5c9aff01746bf831d0646320a682c47d08092f4618b8bd0987b061c61e46d98db212b205cc0b9065e0cd468a40b99a020cec682403b807602e26c1c46f08da360623e83dd080935c61298d709aff017402d8b3f1afb0c5c5a24ba786422e9a540ca810a9d35c612b8b8a8d13156429044978d12125a249c4930b7935a62c78583086d321618e8c849ab70c941988baa9a333464681833d1a09346619983351a31354e18e8329064e34326a6c32706460ca46914d4783161aca699c2571c311e1606480bd06e21e141e74c8f8c2218aa63fcbc106322ed261ec1e1181129e653c85c4950f0fec6944787978a0d9458a4775950e1dd417a878697bb2f7419c833b1a312f76689833d1a292e9e18d8bae970f162c2bf84328f472e9c5c3479d8b3e34fa27ec5b31a6513e627e857f09f11e26298809d07091e1600e800f0a5a0c0a377cd4d0ec1134614484d0825330f4030805d00b6006400781291a821bbc08f8d290ece051c3c28317027a2d023c2c05d00b604f459f476780c21d9c191832f188d1d9e030805b16520c5c59346ef8dde30f406484610942323c02e805b06460c5c5a48bb3027a0fec59841298dde30f4030805d02521d9c191832f028e050461583fb18fd1d9e377812908c22f7461e878507721e743c485190ecd1e2609687888f3b14643c747898dde1184064805d00b612845a447858ec20aac28e871a82532f7402e805b003a003c6a38129060a1e243b087851ab61e723c4c01d001e30f41828d5300ba016c1dc87890a3e) (ReplayFast.packedGroup 6 0x17661e189f28acf098c0ee426184c208b22b2c5650cd6149c74285670f2d159637686230aca17627abc1d904213d562cb85e8800305940004f539ea6228c28288a89ea7144c2868a109ea31ea439f81a90eb53d3e13385449e9b16745264f4b804a04627a4c02306053d1e5df847117713d16119825104d93d0639a834898570c8c6154e35802638d279cc2770581303e03d8079181d38d601383029bff03dc09a4ae1807e3612359c1bf0166002e13c804b0521001e003800b0d652296380820e903714bc12344ab890a12aa40cc04f03891d163a28d86902f131418884fa887b0f5c21e8dff07d520562ca8dc10ad20dca3fcc1151b6d10c62c78583086117162cf85c48fe314dc70a8aae8f7b0ed417a854f15c2133237cc7bd0fe21be428d88a504211be63de86f91bb21fe2401c45d0b791fe640d8819102a168440b8537100614c43e687f91baf1ba452547f98d4e14a410d87f89007206440b85371036205428185a11006292c37486ed0d321a9c2f58e348fe33ce440a850908ba168440a81a11582205a37cc7bd0fe21be46eb88190da6157a6ebc7bd102a06846eb8537102d375e6ec881b0a063d1a69bc50305ee114426a8d371c511be629a881503423d046ec881b0b421be47a288188df3376440d85a10a36150c37c871b0ac615741d18535019a17641e386e910061a647a08dd69e8f16847a2c5d90dd21bac3768699074e17ac26a85bd0656153a3f8c7bd1bb2206c7a287e113be0abc3f84f459bb20ad440d4f438a6a34ba7a0c5091e73376440d4ea7897e199c3358f39099d386670c852681d303a47534f3f809e3062550c59515413cf616486d89a3b0e4c1c6839b1a39298e04080e714c518c6317863084bb020c12e80cc9d23017c02d800f0036071410748ef8a5a23ba71ac54f1c6a1f2a66fc2a70ebd1e363c68128888b1e34222812908d911163c681291d221e3406484a10e36017466f84450282326a748c749056a1e42610c31d1a151e3638d848b090e1e32063c5b5018d1e7e74887588ec316dc610474b80be01742bfc58d0afe0a9238dc71b0f3e0abc15a87611e6a1d2a79dc51d18591c6e79d8dd90e353cee79d82ab0ec13cee15b879f1a820ac43a54a97952e16f279cc529034208641234f378a5e157279ac5b5184138d61b08ef08c0703642968e5d0c05171e2d785c69437027450d4ded8b3238d2092c0ef0269015602a812486ff16546d8437d86fe174c1be4a8f951e37b451d4f338b2a17a2798c10514590c0602683010235171e23185c69e5f06d46c3447582a611d2796c27d052134ee0738d3a9e570b242f442bd857a2bb2794c2b5056e20fa6d6c4871b593c7e03f808507053c5e5798bb11e2e2f62785cd5d042d39de09882a49a2f349c68b832917ad2a2e7818f0a89df13bc2c849f78b6a13ea4c1c9831515278e73b89e313ed3ab605e80c90799339e1f182ee99cb16dc7564cb1998a2f640f28ce4983b16242ea45c584f2296211dc21b047506f602581bc869b177c2e2834c8d4716cc3514c19810a3c7a609cc1319ce307411b8cb69827304c11882391831304e6098233196129e62ef8a790a493c9e27c8d490c093a8e6a48ea28b8b071c03782330b893c9615582b1122d36866d08147027a2d1a791c06917613c8624f8ae89e3f0b7c01548d185960b144684737858a1cda78ec25f045929e60e38a789e37017407d8e2f026d3c662028df98b1e0a424c1c457130533ee2cc8df895e309e45784cf7974233dc18e8cfa9e2f0c6c5de4f15910e112c44f4f138b6a3c0c2c84f1185ba3c1a787c2a51e1b03ec2c84f0b8b6e1a8a784c10b00553c1e13d827d00553c0e13f8f028847108c20c85909dfb117477e4f05890e23ca781c28100553c061d083cc9dff0ecc25649e38916278a77ec45308b2274277dc3b306853be62db83e505021642752c47f1a5600ac0868400957b027455e4a8b9d4a261a100ca8b040a08040f88b7881e703cc07a85909dbf168476f4a1b8902286a77bc3b305e6112c68446918a6e1a424e3c453138d272622989c89deb359c301835301d13b9e00f8ee69a9316cc27b49c7888e271a4e4c4471391320e6418d49167d1a1625f86848a5708641a2852a86f30de40ba4ef38b063692778c4bf0a4d3bbe10a86bb042136562488d949ddb16845604a9d8b422a72775c5b509ed3ba67678d869b2b0f6c6ca4ee78022047c74a4ee58a661752771c903035225ba770c66709a9385634c8e149b27364c6de4edf8b4e16a44c44e6385ee14147314a9f8a6e2a7a1e2c3c5077a033276ec2af056a244276dc50514153b662d985911b8713146e14ed79cf200aa76ac2fb08093b4e02783030052070233fc67f08253b462b8847491830abc4604e5195da1b2434c8e509d9f06c40dc802a8b97172c31c810705152a2617c8e4915113b361f18a58958316f469b8aae8d6b2b0435a4ecb8a0a0bdc2298e6282bb169c1ed849102ba176a737c1a71cdd3b2609984329d8f197434f4ec588c228c26d9cdb30bb51b7636e8aae9cfb120473e4ec38a021722760c4591b613aee29b8eba93c3121c24589e09ae716546b94ebf8a6e14a20a8c48702a114a625f85289d7b04d4152423d835208f475e8aae9ae735cc3e54ebd8c4e1a8275bc2f715d601a41dc8eb69d770ee42828aeb1c292a8631184bf1541))) (q (q (ReplayFast.packedGroup 6 0x12261d2839f07560e1c26f8bfd17da096c071843517ce061c0e4805717e601f45fc8bf503d2036c2a685fb17de2a0c36a81cb0c2e1874310816b0c5e380454684891ac51b5614b80e317d20a6444a8be280f701ec0c58c3d18122f9c0ef81eb0daa2c023d2cd5d16011e8653e8b008f370a845f1478386522fea3abc0f91e191d0e0998be2881b1024207840c895f0c8c1938bf5095e2fda329c6cd14b5144606083171b162fba206c13717c507865f6875701c6362c5f7840d00822f9c0f08be9041601ca0f0c1e10a22194c2f78afe881b1024206878317c51036207840d17f20e843a14783826a004c3abcd430e8718245fa440d881210342078bf715222fe2399c5fb0e651826304832316011cce18d8bee83130b640c48bee8e6301ec6a346df83da07840f58bfb17ce2c0436f85ff17e91b7e1908bfb064629a4580436b86d62fba36bc5231b122fca331c3a500c229b45f5818b0dbe08c45f38e3f06d62fbc19a86bb160119361d5806109be2fec03a82671b4603345fa80e306762c02306c14117c5182618b85fb17dd144616b8399061904ee09d843689bb1374553450b8a162ec41918d088a170c5c18e8bce8997361c6db849b8096046a20fc41f082e1642212c425046e08c4601442597fe08cc6314385870a0144240811c83fb07f43e481070f8907f60818105116107e65418c4a83cf079c62a836517e9079e1b3836117e506260218d8e82ef06240f38177084a06240f3817716c9079e0c481f903fa079c5bc442583da2d82208c323062e2ed2205c2f712210c1e1ee8e6a843f0454102421d843a1d0c1638730840b11fc74a408b87b204141f54075840a022c03a821f056a01d210fc7570a061d3210ec2c505961cca102c0110042022c55281c500ea140410285150a121c82102c0bb00223c2a045cabb0116277c0088021038202ec28081d91ddd058e3068d18811701d45528adf01161c8428887a48117142c03ace8d0f363a340b186fd00ea1e843b9820501161cfc55d82c71b6e040408a821c81173a3456f8aa5011508763c5859714850816746875b1d1a01d43b982c50b321e842438ec082c701d405d8163030501d603a80c50046140410285c7062908167b38ab10f06081439f80830f5a021403f817f0dfa02343cd8347182e086c3b94205954a3d9a101c5311a7d05662c1858d09e901d6280807500c6056455d81f383b2085205cc501065202e20acce8d02b10746062846508c2126a0bbc1f3040607f4651415b80fe00440418021038609120acc075040a1cba097cb0b025e2c1c1188b0c825f08cc11b8b6480eb01d405d898a81db2f9c2658bee81d7298459d408996ee148c5c44075818601d42da82d280eb140403a808901860b4c0ec80ea811303140618cd080eb022403a812315aa1404076858b086e170c042879b0f5a1e4c2068411081e2f241a3878315621e8419086c081db140427d80c305a607642e18f650f5103ae28085c301171ea439785070f6101d603a808981162b5406280230022140424f84a3011216cc07580ed095e0c145d340ed8f5204bc07640eb87ba117c219408b818a008c00885010116109420e849f01121ea43cd80eb025e37a4076412f95623d8a076c78b0f522b540118011060e1e0c17c8325176103ae23c84771e8e1eb2045c0c5094501d604280830102140403a8b53171e2cec5ca8471025d01d6042807f01021404045812f00ea2c4c5828471163101d656a8085003e02040758b5917920e5c0bc8133010a01d414b82a116fe07c412b848f01a62e7a075c501025e2b5400f80eb068e03b409b85b50b861eb2076c0ed025f007c09985b50b861e6a076c2db0722007c0408409025e0c32075cad501da2b5400f808101d604be32985ef025e04ca075c2db0722007c075412f852e0a840e88b5108e22e12076c2db0722007c1a586610c9e03ae472830c81172b54042807f004600440408b3516062d245a18471072e05e416d808b06961984331864f0c120c34075840b06362c6c5a386d7167d022e0428b4300fe2c0c011801106be0d941818b3e8113031424f85c7094501560bb80ed05b60e442078471025e01641ac864d1ada05ac0ad81590696087410f8089011601527b3cf630f513d96286872e96172c2c5b1823917153d1e3c587a9010a008c0088783060e0be41a38bac95ab3a340408b571e8e3d943cd476b95aa1daa7b2c77302a605fc37e4f638a0a1ec27a3c0c5093e02045ab80851e8e1e6a7b0c1d90a3608427afc52f0dc13d7673887ca9eb7027429888dd1a7d3d661c2838105e20d1452247bd8a0a1ef2417c94505f224da1cec45710fd0dbe422895d034a22da0d1c82f11ea068c44c40e186de03841ce83ce812305940484d3b93aa112c50249cb88a2272a407c80f020e1fa22bcc5750af201740308432999f150c69d4cab8a861572161c27504360b0a647c5211a911b7636e8a4a942f167450b4b7389fe28f414d8590832f098c6e781dd032e361a545c41b0c0928f613181988f4716741528f0f155204d211dc2c704751b9651e8dc483cb005437241ab951600aa0c4c1890f462dca0c4c18903d6079465d4189995607dc667403181ae09440c48031046207dc1368c8f035519fe2d3867f0bb53a162e9824893e72ad423b845f0f2f01341ff46ed875e3d3a335c47f0809) (ReplayFast.packedGroup 6 0xac69582fb0cd5015e2988abc805b36840a2814b1a9900362388092800f001c67482371975001e11c8233196500160e58189000a01ec5f8400583da00b40028bf1000e00341d58bf902f62f8c02c8134801b016402b8bf5000a2fc40068b01065e061a02cc00700ae2fd40028bf1001a2c0402c8be302f62fe420d80f680b3015c5fa800517e20034580842101ed001e0038beb000a2fc40308a6d001a2c040298bed044601645f48253000a2fc41d28bf303d60eac5fc864b0c52015c5fa83ad17fa15341394007800e2fb402c8be904a6003458081eb04461cc202bc057000a2fc4030839f01da01d403cc2670199015e02b8bf317fa00145f8839f00c201e45368beb0a4601645f4818b000e2fb4129800d160207ac0168d330c2e1874357816b0c92089429f8547079e0d7c1a78155018101e60028bf1073e001c0308bed00b22fa4129800d160207ac111873100f101ee2108bf7001a10d202bc00517e20b941cf800700c200345808bed00b22fa41118a6d17d6184c1aa807b17de0ccc5fb842115162f8c0bd8bf8800f0034580800714fa0e1c0028bf100c206b45fe805717f20e341c98bf517e62a8c2a1819480af06b45fe80050c9a2fc2003c00517e20034580802d026a10842158bf717f20e341cd8bf517fa0cf40764005805a001414b8743000a016402b4005800a18245fa800d16022fb402c8be904a607ac19480ed17fa0c745f78007151e0d545f94007805a10240958006800b00b40e588e5000a0e441cb8bf301f62fe2002cbed00b22fa4129800d160207ac111800481f718245fa83a1001a2c0418e84af06d60f3202cc26300be2fb40068b0103922fd45518bf301f62fc40ff805881f707245fa805f073e033403a84e517f501660e48bf500be2fb402c8bf9074209740668beb00ea03b45fe852301f60e840068b01095e0f4207dc07517f62fac111854704de2f9c104872880b307245fa8bed001a2c04016832901da2ff407d825505b60e4403e8223001a2c04029802d1c02193c02c830d17c60a8420640fb81f605ec3a141c983c2072218dc3cf01a235520f0c00d16020ce45fb860d005a1c920e4c60917e10626016813481f705ec3cd40f786722fda076cbfb076229dc5f683a301da099c07d80cd01062fac07b84e117d103ee02d805d0f4103de0f48bf71a6607a412982230c4218b4136823117ce17fc21a40ed8aae0e8c0ca40d1879e11e41e840c19b922f92003c13517c500160028007061900b601681e080f329b45f5405785322fa2016c60d018200b41338bfc805b2fb4060802d04c62fa2016c0c1017e004c02b81df03d600b202bc0ed0182072402b8bf90736088c398825f17d5015e0138057071e0e645fa80d117e1015e02b822301da030407b8be500f2072434085ef04be2fac0c58afc81db030406580bf01ee2f9407d80f90032007c05a817917f220d4006826317fa2c045f68be903d603b45f8832717ee107425140ed947228dc0768d7917f503462158612818303040688e3717e50346068813105a503461a88bfd072a034400f801901820334067831b17d203dc5f281c9031214421a8c0fb01f228e451b84e717e2007c00c80c1019a07b63048a76831301e40bc848f052e0b4a068c31b17d203ec07c8a39146e07b45fd80d11af22fc2068c31b0a2e2fa2060c31b17d20d44060851717e103061a881df06362fa42a484ef17d60e1c060805701ee2f9403c81c907560e941d68bf917e62ff40bc84710bfa0344352818903de2c021a8c31b17d215242778beb070e015c07b8be500f207242798bf107560e941d68bf917e62ff40bc84710a4617f4068835089e7152c5fa801309e5152e2a484ef17d60e1c18d8be901ee2f940e483a117f205e43984549801a2c0406b8bec8a2f1b7c5f644f381820c8c3d24351870e009c0098351069e0b641af830317dd13be012822c83db07b45f6431b854203ec07c8a39146e0c6c5f8848989d613cc2c8431b81f603e40068b01146e28e409c85b30b22136c3c141c9947228dc244831b17fa07245f180f901f613a627484ee8a23128c5fc448997d2094c5f6443582962c0218dc25517d9066e0cd822c8447035c0f0c00d1601072e5f181c9801a07220d6c39907360e545f88bf915162fca0c3c88317dd03b60308075019a29b4127826317d62fa45f6818b039a035c30e86490676152c5fa85230cc62fca016cd8f16010036111800d17f6038c5f48dab03be072c2fd81e117e2061c6af86bb17d600b45f380ed031634cc30b8611035a08c45f641e18bf62fbc006831b17f5072e2fd800d17f62fbc0e5833117ed072e5fe81cb17de00345fd8be91b56077c07181cf17ce03b457f831b065a18745f88bf50caa0e7c25c8517079a16e46c141cb97de00345fd85470a922fd41988bf70972183c21a400d839600345f841cb839618ba006c1e117fa088c5f4800d074614445fa422381c612246c7820b17f6088c3998bf0891312245fd84e509c22fc40f08bfc8913010c5f78223086b0c6c5f8422380b6038c03a8263019a0e7c5fa85fb065a2fba0e5c489001907260a08b00830f0eb4071805b0106379a006c0e300b6061c5f881e117fa099c006418780b6038c5368beb086a2f9c6d58bed04ae061c0ef81c90daa072c30b86af0446137c36b8bfc89131224317c4e517d1)) (q (ReplayFast.packedGroup 6 0x172e23e8ed4869b23741a645c58a5a17622e0c5b3102d15de1d48dbe8aaf14bc12642bf82de0afa03bc077181d152e1ee89f28a9315f42c284fb075a3d3a11ac593046914fe1408f0e8a7716b46fe453984b62a3a288c5a71b29142e2cf8af089e711744e444ef84fe39e2173c2dd05ce1012267c0df14390c9e0258dae838b012c0e2431f8b02372a0b2c1650a160c9c18f8319175d05960b284cf06660cac5dd44cf9a020ce45d5416582ca340a255c113021a370a1e9c2f9089a1b920cfc48b0d8101ae2978a1680cb01944af819f129a1104035430d8916169c1e9406b833e2534032895f0b4e122c035896b07721b020cfc30d033e25b4035896b12ae16840328e26833f18544a0806512be01ac4b583b9033e0f2634784ac833f01944af8aeb12c901ae4b2806b1b3a25b4799819e812b0ecc1d3406b92ae01ac4a6844700ca257c255806b129a01944af868d1a5a20ca035c065099e14bc4af83c9128201ac4ab89330766354c50b88dd090e025438085f51e0217e2261c4870d810f2618683c912da16bc727884912ca01a4267850d05ee134c32b83430762146411143c9861a25942848e0c80d7133c2ce847d1eb601aa1d3cdd505ea3ad2186c06508b2257a0cfc6c90a7d04ae0ed819e80cb130c1868913025625b403284b11b690c36095896d079210241d3884902fe1f94095896d00ca120c355812d128211dc2328d9f061a2bec20344c3825637644b644c18b2e28b2209c59715250f26561894c874f0e9c09c812b1b6a25b21d3c4b100c904ae03284830b2605fc1e4812b074d0f260bf87e50b2601942418957074e0f644a08925156a04040b143a78fca255c4928d53024d04ae4a683db12ad049e0a98d9281cb14c450b4067875e1512032c4f312da1684072843902560f244b5874f0ea6144457686c90d9e1b1c34c865b0bd619e42a785390a7625941d389331446250422f894d05ea37541a1856d0982130c0328067024e13bc20943a782fe03942a4859d08f2144421c84f312da2bb41d3859300d608fa2a4c51101ca10e4279896d15da1b244a0817f1aa63d52288c3c909e61442289c5971e6113ce0728465128210e40958549079225ac28986b90cb213ca2a4c3c912d603942898463129a11944a08439025613cc2a886570cde3aa46ec8933109211e40c0826900e622ec29885c10dc1144e2898dd9109113ce6ec884900d2155c1a140e5825605fc3f2854912da13cc23b847912820474082845318ae3764424857705fe259407282f71e4513ce2a4896d1b6a05fc3f284f3128204740828ac30a9515de424807300d22cba2a5c913129a04e4096843f186113ce2a4896d1b6a244c4ab84f3129a04e40968491088e326a279c4f31d8915260bf854908ba152a2bac1c9060515261e48ec30a233a644b644f387ba365a095c17f09e625042ce8477079225ac1d884bb076a24cc035843908ca25b4287845f129a169c6e041278256049c37f406b80d61f9416785d50a6222ea279c3b1079225ac27984bb08f20ed449944f3879225ac21c8577126613cc4a6846312da168471486c90cde152408286f712ad13ce23c84390b2e0f241eb817f0fca04141f5867109e622ec29885110aea25b22e0c4ef0bf115de1e483b512d515d64b581050a1e10f22b8ca811c51155e17b8964879305fc1e4896d124a155c23285c08aaf1f941e4896d0aae24cc4a0811d020a0bcc22983ef0cda36642b8894d08c60bfc62645718fca0f5c1e689568aaf155c1e4896c8aaf11e4296817f0a2301ac37043c98a2211741e4817f0a97164c57683a71aa608fa28bc5931be114464b285170b260e9c288854982fe1f9229fc9650a2f168428488028a2314bc45d84f3859e08fa1e4c7510eaa14042b1855d07920f042a180cc80d71f9439a806b124a054c4ab44ef8922255a0b2c1651a25133e45d82c7124912be2678ab70515128e2d98432890b0a8405644758a6e38543e544358d6a153a215c45908a6111c4e2442588fa0ffa01bc3fb006d00d601a84251801107621980ef1d910a2e13a82c50515106e7798d86881b11942e443cd892211d21d2c599089e041c1d285990b950e962b88a2c844f086c11343a1837e070c297864287330bdc17a89b08727044c1fd8e928723107409c42c1888212146dc413f8dd215dc09f8ed105810dd616782c911b10dae0308f1086cb2ebc1b18bac869f2b24640432986520d3c4394037809a37cc1824035810e1094630823918d500be0178035006e2d9a1aac9fd06290d4600a802502350d3e179860086530bdc300430d8b5a3a0c6fa42ed81be0292172c39314e903d607a8e2e85b709e42e28ed682c70b240b142c386ca2f1215fc0df04df0114050425d8aea15f46aa409381261424738425586ea1b9a128c0250026070211bc2ed06b508962968d30844714bc2b141ed85fa3412005c00b13bd078602081c4839714c412641c9804e005c08c41ad835a041408387e6835b20340818942800f001c60f8c150462306a0cac821020625ba0c5c88f056225420c4c189185e051c5a24189827a0504596418793c227d20bdcd7b09410596285832f1779055603b82510466377201cc6ed007103ee13a82cd03520b0c10d8de102ca0a2a07bc21b04ee0b1c15f40ed88fe3a5a060c2c71241024e28484d480f706ec08b829280b3) (ReplayFast.packedGroup 6 0x18ce07e84a30c66006c5618d3d001e006408f8d29019202f441983d10b4518ce66f87488947006c6da8d410b621e84319817f094518ce00d8d410252250422240fd80362b14319801b08ca1a2405780bd0dde045423f87e3052228bc36580fd02e91bbe05e81828d1318cc204801b0032003c22287a11b4a16040bf81191b8d18ce3198409096d18ce0638d290036369449284b90b471d9c09e85a28947006c6948da5001e006408f86f109461d9a2bcc31d19a912de3c6801a8967006c21c8ac481cb0ad4032401b80360394259817f09fa11ba259c01b01ca128e05e84b903050396072889509461c1439644a38946039400d80af02fe1114756857904063a42251c0e500ba016c00c800f023200b21fac05d00b600b2072c01b00ba016c25184b901ca249401640e58036128c07284b9096629ec057859f1a9e3a8425b817f0a02016c02f820f03421e142038f3502020fd43d386fb0f321dc42ca816287eb11741fa44fd815e325447d8eac8947039400d8ea1019202f428d83d081cb006c1d88895015e1cb4072871b192a3ab422b88fb0e1e1c5c1ec84ad0d1e19bc730871e81cb225400d872d01ca167c05786891a9d03962cf80af00c2016c6a784b90f0a117478b401b912a017c02d8921003611dc07284a30e5a05fc10a820f0df614040d084fd10060a443d383750b1e10141788d7489fb11dc2ce805f00ba1e7c319831f0809128e55a805b08ee167402f805d094613f4157820f0c66101418f82b50e8118ce057801d001e0c0c61285d489fb117402f805b1b6e0854107850103420fd2251c705055e36dc38440e58036225400c800f01ca1cb40bf8119055e3cd438440e59242006c072845f09f90396072801b02fe003c00c892102321e4425183fb0b4604b479a87688b47018402e805b1afe320c40b8c8a89471e44490805b0946018402e8f350ed204b46468b470646324a251c439088e13f43c840e588ba248400d847700be016c00c800f0f060684072817f0976046422f82150a023cd41fac2af0b461d8c560876481cb006c3c181a11242018402e805b0032003c0bf81190962059417883f51e6a128c2d182af01261d8a00dc921112a017c02d86330e961d641ee86ef0e0a083c05780bd003a003c00d81830cd6206407283028e0b0ad438246ef8f02007400786ef06051e0605e87618fc6060a377cdb7015e017402d847d03120abc45d86ee8eb318cc02e805b08da00b23a5c63312421c6c057805d00b606241dc83b30f5e10443c046339242225405e805f00b6255c396820f034218cc4a6879e8c6704043198f35088918ce02f87710e9601843f2876109061d6414586331a5a20d42ee49578e36248444a806100be017402d895707ba115c4af80c7086e120c15a8705042a140415e495f817a25324abc921017a11144a6c1150305249600c800f129924864928019001e24844a6c17f0235250624187e4924b249402e805b126711bc016492580c2016c4928d2902c924960bf89250de234a43b3492580c20174148858f0b0604ec235492180c2016c694846f02c91d9e030805b0ece314c625831d1659225615b889505623cd43ac489585562252406c80d0525244e08a8a270b1e19aa477c115144e163c20048e583f607bc65448cb80c201746b441278592049a45dc52d145d225615b87689093046c14948358a6a38ea419c1290906031c2228e4f10431f94611480380be016c4014817865e2d02407c1150cd520362c784048a4f045429341cb813a072a401c1b5041d1f96030805f00ba0c7c51a47e3822a37e433547c78b2e39123d2c14119191e862328d3d08891e6e0f48b648f07017c02d820e8eab14bc517475388ee12ea31cc1f71705012602680488c4f39d445c82cf0fc503ee34b86a1142a189c31c80fa8b4b1f4c16688bc8b47168c2d2875e89f70b1c16487d486430c845e98c211a29099602784ec82b316342c185890b1e13ec13281588ea3082427f474f84be18023a1c0cb05a51cce17a809286432f741908bc08a4f11fc203436f8a4e153a0d1c1a306dd1cc628289ac8e4b39fc507850514251abe49f82f31261145674e86af12a508ee313823a872b0b1446540dd9ea6142406e851511410e3e1c7839b072a346a2b2c5370ac91bfe2db8433170e161c2c781aa8dcb16542cb89d48dbf34ac20241ab99ca06aa36bcc6b18fa148c63b434f95920d3c603836719211b564b1828b13451b1e16482c50fd11b0615a89668d7306d414a46b5995e30441198cb48d5f12444a4452786c2149a355cd1119de148c68346a5858a1f1a1ccc399137d1a3646482a7117d1a062c783df07c23b3c51346798b06163427b43818702369c1bd4677813a14c471c46639b5228fa32cc191038519560088f488c9f01fc122464782a60f643238f388c87030c78186428c9b013c047464b8bce2bda1a5c2d9069519260d781b70055190e2db8d6a8c533514314406d86c601b2317c3dd024101b61c4806c8c530f746a5461d901e041408189448c2f0f0c2b1461189b60a92307c5ed048918361f786770515182615a895c8c03160c2bd85890b1e066a2ffcdef058a0b343ff45fd859a0b2448e40f981f204da2fdcdf70fc237dc16489208bdf0b142f444118b3a23ba135c0e704d50c861908410860f167418345d981a63d1212ec47904b9))))) (q (q (q (ReplayFast.packedGroup 6 0x39c274821492db146c419496b85ee25ea45ec4c7117903de07b898492cb0c4427f476793be06c40058db701ea002c2da81d90ece1bec1888ae90dda38ea4afc2790b6a0764152859f02623b3427e48e188ba145a46bc45d1022145a3b0c21f022a1d82469c4b31c3a0df2456c27b0cfe07b42d148698b1e0f841ef80ae906b212c1628868901320d43db82cf104d0e561ca88b1058e246a1cac2cb0729200e0ac82908f9f1f3c3fd82cf11a51f3e16382c90f9d1ffe40188088fa722b43ff82c70fa522b616482cf11ad1f6615a890e81ef275c47080f713391f1645687c5058e1f62281c5031db906662c78583033219e23c7c9dd0f1d05662bd8158909300a40138017038221224abca1914920a42491c817037206c402e48b98b1e09f476448179b0e0a5408885a28937205c49182c7117101762d1805d052109466c3829104a2126a149c27b052522b616782c911591e9e3d38246929b2ad40e4862e928314c447d4925855e248615a89148e2f167438b40b981722e9c5d5832d1775229615788a49197168c45ec67f0521229615a8838912b2ad43178311083920460918501106620422d2c11d0009089e2d28227059e1f9a449c2cf05961f6209fc89b10ce1f0409f8892906b0b2416387b290670b4c411c0bf03ae3bba410cad11349205e16282cb11a5204615b82af0246142442b480d81e6046a113c283059616920a6c14d044d202645e82c7124d200e16582c511ad1f9615a884a8f5f204440447a79c9a09221e3c0750a02088e79b826b04450efe1e383bf01991e66014801703811e461ee84368f1f27944f8478192ba0acc44c468991160acc4a545e58f320b2c162882689ef17d419685e48247048c3c887810f1e37d434484f7024616d43c0878f0f4e1a2603a85010d123cda3c7c50102461e443c082231bea1ebc27bc78f0b6a01d4280859f04f2277c00582510d661bec15284f713ee0b443c1854109ce033406f834c8f5f1e0409185010b6a088c3d3c78f0f4309e44ef86b30f191e7e03a85011956033228ac2b50a291e6641d82c710451e5e73788428f231e046db878f8a1200762dc82b7003917862ce84450d4113a62748560853f163c14f843689d3178427485d10ac51e361528279026a03bc148467f822e19fa3c3c4770b1613143c28303024118be2a5862e8f0b1e5c200462f860618ba3c1c58b084e27da3c0c5010ef33d5c0e781f282471424091477587b6124409341238a1e048c2db85b900ea140406e81d90b8207643b386c08ee3132c1a881310dfd048e28789eb089216d42dc80dd03b20ad44b38279024627e233fc10f0055144e1eb8512824712441ed82a5024619fa1d6c3ad00f11da615a894a8ecf09e46db8e110ecd14fe29f8ebc8ecf13f44ef47659b1a0aa44c1476387c61bc217cc48105f11d863408400827f0b246d6848702a604fa3afcdd10305185e29686168eb30f743ac475d88be18ba3accab508be365a3abc2cf1e651d2e1638f328e93075c169474184363afa387c8a504991b7e36f809d0e1d1cb629b8ea68e3f11e43434143809e111201ac035028604ba38dc1a905151c5e1ee86f08e27101440683e107be06ec0d9802a8e1f11fc20083e11c611c26097814100690d861a78141003300643c3836106ce2c4a36fc47f0802101c1f083df1b921b7a382cbd90282327236fc04906050a4e1a88292801f003c36f46ff801e1bfa0d5c00f03550c9e00783268d03003c3404649801e1922321c00f0c8512ae00784aa84d7003c1354393801e0e4a07ac00f01e91bee0078dc28de3003c76c42db801e0b6a329c00f0ca51b6e0078f3e80f3003c03c4059801e0162350c00f1e251a260078cce8c8b003c60c4633801e3a922d1c00f1e0d0f1600783c48a3f003c78144fd801e3b3a25bc00f14d912ce0078a1e8947003c36d40cd801e0332015c00f005511160078d2a87eb311c627840f18510f4e22a80fc86cb119c6da42f9801e02743c48a1b14c605d2094c50305f204a407e424b8a621b8211dc59f04f20d52109c2f907a604a62b4856b157e133207eca231b89022e0a9808b0c8a3ce2063c0c7155d0326298809d0495031e11d86a0817b06d414a8271042d02be0078ee880c314b46ab405f85f6109202ec00f02223c2202dc1db1dd5007645182b5108d006e3ab813480330d94587400f80360174030800f052a106c2328924801f018400e800f0032016c0bf811907e9016e00d85b100ba017c02d85bf0426308a00ec01b1b4a003c030801b0032119408f801d02fe12e437883050ecd018600d806100ba361c09484831196106c14a80bd150e1d8423340618036031c2e1801b019202f400e8019001e018428f83d1088a34f408f83050b45018600d812909062084222405d803603f4251805d15861d7c1558dd90e25017631984a301fa12cc00d806100ba1c6c09484830d12140427e84b70b5e10dc46583d50522040405787750e0a1bec1f5470580361d741558dd90e1d1bee25981a10ce619bc333868f09aa3bfc3bc40af8c66006407e84a309fa003c00d8129090634a425b88cb0522046c37d859b015e032400e88f104420df237dc01b015e032405e83d11cfa3ab227ec6890e36006c05e805d00b634f427e875f05561c4c0c1851f022a1e3c377c3b903111a2600d80bd1b36170c2c1894d0521) (q (ReplayFast.packedGroup 6 0x11ac2798893002e013401f80450e0a3c5c06e86050c2618041af49b1839e03c444984f308d60b5c01681010096046c01383050e0a03740da86411e2e1814309835e912704dc13c89748e93131427c8e2105dd0b5e16b829511d600fc4ef8a1f0e92083a1afc36106fa26cc4e1889313610b666bd88d514b50b5e50f81df01e20a0c0dc8209041a06d423584f31b221e3409b8a610302255c1cc802d0e86046c0138305062a059430383cf11e20d7c16c82d694c31e3409b846b11aa35ec016811b004e0c1452dc31502c91e3613c85b50f19290e47189bb11fd28de1388294943f03c429049d789c60d564fe8d7706a908ee13c859f047627f46bb49b1936626c440240f19bb2275c0788ac692ef07fc0fd81ef1945148e5b58b750a462d8a18ccb6916da0c5c5b340f181e2135c18c47a194862e0226bc9df0733099c1694319852a23ac00b89df1b0e16342c185890b1e37642cf8237947a08da07ccb37169e2da45b58b0716c601545b840f383f607bc6568ca10a463292078cdd90b3e16b46d28467030203e40dd80f109ae138413380f31b6e0b4a079c1250236380c07940f98b5a1e84128858d051a28da078cdd90b5a29646d28467096212d425c859f01e20a446db89570e86162407c874f0e3e1b141bb80d90632051c0a08c3314e2309a078c1bb0b5a29646d28467096212d425c8439051a049408d82a5004e03c42c282378e8614ea078c1bb0236009c18280f114b20494280859f145e03cc38f86c50482136411b8a5b12ee28b400c8399143d296e29b8a5b14c2289c5cc8b4d16be2f7c5e180551799298619781411905296e5ea8141193129662cf8dcf09b603fc6db80f300f929265738aae94872dec18b8b7c9473055c343cba90a462e2a18cca1f011227cc194831903d2055c53f8b5500762e921bbc2ff0d0e0ddc7424a379b9e13b455d80170e8601e429d4a2d83de15e62bc832f0646334a2bcc57919b5289e5878b15062e2c42330ccc915b2332a31fcb9317b6148c5e3432197360c5c5ce4319961207a4586408981122dfa172c295007e23aa05cc0b906410b660a08c8519190b5e50f82d70cc218fc15c82d9168e0c645a042d9828a0a645c142d785b20c6416b8b5b178e0b945eb42d997722efc5ab82d905c9287e5c68bb70a462eb250ec141190627de197831d191517662ec8004812327e4002818901aa1764315816b0be600cc595838913ed00ce09e803301222cd24fbcb2b166229d458e45d993ee04f459d85d91679284e0a3814118552806026804f052927e60a38141185606224fbcb230bb22c92002cb03027a00121c5c3170716320c57b8bb293eb33b467b85d9162927ce5ea8bc50a462e424f8cbcb172e148c5f04551877215424f7caf318fd220e223888e875712ec32883ab11051e4e223879293d727a428289ed092227ea4f4c9ef092228024f3c6bb1aba045c14a44358a6e10d24f2c3fb0fa30bec3e849e188b2111c4f449dd87962a54057c47d10d2109420082fb021e1b9405749d79bea1ab414a418793c2061a4e4c7a10ebd27162c682ee917b163426288bc868f21e41a38896937f0ed41d349bb85ee392457749b186ea1302449c56b07ae27b428282f71126375a4d2c21b11c526761d989c2830f279c24881868aa33abc2a8498b8dda2dca4bbc8851142399c44649759b0e0a440258d5892e313ac15249658e860f42477c2f71c56381246bc2070a4123064ec85010a42283c30088c091ab35ec71147cf8f9e0a52266c5970c46199c17b84cd0ada21b2463c3b90b2a1b62462c3b91e79230617b85970c1e188c43686670ada133245cc6990d4e1f2c7558ef0915b0f0c77a8e54912b296437d86a091271a6433783ed899a15b41f6444d889a12b2403cf1b085d1ff60d086dc8fa714dc56547d18dca0a423d7c3110edf11bc764476d8b0611bc45c46458f12191402b4265944a045413287e28ecf01a477d473b8b660f7422f88948e730ee44dd40c985e20322372c58f11590a7e2c1829e8427113410946b9858e224a02dc4c700b501861e180608b9711fc477452b8b261b9207cc29d01f1132e1ef85ca87270fcc1c9415581a6055216dc59f05b501f613c84ca80ab01f402a423d859608f2064c0c90a56286a340c7af089a110c40340e188ba1f443b388d71b6e042c4ef81a112ca038434088110b721ae439d8eed0e720b1c3b646b98d7205fc237473b8e760b1c3b747d181c21a0446b88110fa21f4c72882af118a0b1c4ba47d391820b1c15789708fa3231c16382af12ed1a063b380e10ff2045410f8681052216244b68533142d1f3e02688ea8ecf235c070860f10221d9c4ef81a11dda1f3a3b3c8d701c225b43e9860f102237ea35cc95f0ece146c57c4137919a3cb409b460f8c1e0b3c16387fc8c1f235416487d081c306d430081cb0b72038405e46018d7206d430788eb040f1ae408b82070c0125ee4af89de92cb16d413c81d91b6e0a94085813481c306d435c860f15be180417f88eb02fe11bc070460f808a00fc307820e8c031ae40da8a25022e180430780df0141082e2d9858d12ca168a103c1b5040e17b430040e19e5e16342c786b9036a248c08886010a36183c272820b05de03840b246019e5e06d410787011aba2b7405f860080f7167c03d8eb28d031a042e5892289d3146c6bd818301c6) (ReplayFast.packedGroup 6 0x3674019c045048609240dc81b113ba00cc16c81f31576296c46542d9849208243c68243026e00b40228243158a193412489dd006606c40dc82090f1a2aec46582dd05be21a409b81df0bee167c14684dd046e127416ac5390bb205046494033808a090c562864d049227740d881b90bee167c31c810f051a0b5410a81f3157621a445e88cb0066122417742d593ae0592124c243158a19340068249009e2b1406e852101661e3409b87048493090c006824884d70d344eb4249808a18e408b81c100520b62121c00d08da37642d689c883d303540f48a2d173a33dc18b8b9a840f013c1fd84ec801b003414a8d87040e14c4120c2bf0e9e091211dc0f30a45081e6c3874f048d055e30280b880ab1174441400d808a0034042860500aa055c2978e071cba060403c855e82af06ec0d980851196009c16f84450242119445e820711ae037414782db1b9e3c9c133874880ab003402281b30376021446582df0cc217342e986c4806710946bd80d8801b06ec0d980450b3e0034552852f088a088c0198f4d0302162478e87a705220ff42e240338a5e0d7c6bd81830966039c12488dd0abe1d3c26e400d837606cc02282070476133c2e685310caa38d4181844505b60b746e7800d00662b1429084f904d6099c0338752806711941fd85211005003611d84cf008a081c0dd853106060b741e5800d158a1484328400d8476133c29883cb008a081c2e681bb1c6a06cc32a844505b6373c18182dd05aa04d445e82430482167c23683fb0b5a262c4ab81891426001402a8d71001a00cc1d983b5113900360f48157173a2e9459e800d16a901565c28b7716722d445bf805516f9133e0d980450b3e19e4526858911ba0a4403f84cf07fb0bec33f437b87fa0bec54d867e847706ec0d98045040e167c1bd85cd0ba6090429882430d8a3c64087828d0476291c09087870a4216041ef844506aa35dc061854509e908ee02285d31e32173423284b90a4203742cf810f07e60a34092823b1b9e080405c887509ce27c4355832f0282325a11dc5b5047602e2362c1bb0366167c0c180bb117a1c4c222828d07fe16442d6846c86f706cc022859f0cf211dc526858711ba037c78e81210f4e12e41bd4679836619861af8d7b09663c74124464d88ba278231ccdf9080518ae5c2832f19b1184e63c849518e114e65de8b4717b62f5c5e3840f053214e22ecc3230f49158e2b18b81066633522b1c33906562dea26bc9bd1386276c77b8a0a85cb078c5c2425597662f445df41f792d625f2022c255146e095402281f70527146c10b41f785ca011412a89df05261d142ec81f702ee13cc2358563008a09544ef829305ca1d142ec81f7157613cc23587cf04d6135a0fbc22b09e611ac0ee835f0c2e0bb460981f7101220dc4148e43106107de0fb850d102223fa2ecc81b04c23cda2b1c5630a5a0bfc194833b9a1a342419d8bb089af3c5c33c84d686ef32c42868811134e283c47f821b00d22e4a172c25506ee106c27985d9052608ac4ef82950c82304c2b382e5106e0abc41241eb8c2634e45b781eb196d184e6668639194d013602683048be7202409f88311c1220a22f3c7430629176612a80450ab7206c3a78d8684ab073c12a44d79092184a12ac2550bce011426b821504c6156c2b084f10ca1156e073818307820334169801f00f9135e12a85d90bce135c2ad85d304a209ec0e080170b7e19422adc4d704aa17642f380450ab6094413d81c1002e3a2432844d784aa17642f385c909e617dc022859f09ae1554128858f0b0609e451e867889af09542f385c909e617dc2cf84d68bcf2b1c23545d984aa088c02245bf862a23a46bd4255808a146c1bb825511260944146802c8ab3156426b425586ee01140d981bb0b7e13cc2fb82548b7f146402244d79a9e1b4a1bbc0450a3211aa12ac52f0b3e3c741bb824904aa059426f8e6884ab09547254223954a088a1b1c4d7170500361b1800c8af3012c37144d799ae0cbc670425784ae096c5cc413f827e216225ac1e903de28e21c5c08903fe1982172c2e503d207bc5d142e5970607fc6664237970633741918ce0812314bc55284b700f209243d382551cd1011602281cf05c901160228237138e024423584b485c712e405c4237808a271c04880f1118103562bc87a08123376411b403380ee27e400285d901aa18ac2f380910be61b6c019838b165107de5ec8cc503ee33f211bc045138e08dc17185c9096b1c944d842e38a422b1411bc2e308d60a5447580171b0e160c2c685890b1e277c2cf84d7046d0b8e23582e3096a170c2c18250896b11ac17185bf096a094413d81c1002e16342c4858f08d6167c1cc8236896b36dc005835103810b8e2358ac7037611ac2df8a591b9e12d4182864d05c60e6427f44b588d601142df8a591126119c2cf84b50972298c14885890e3e1d0c36280d914c1298e23384b9096a11ac02285bf14b2373c0dd88930b3e046c01383990e8614ec47885850e3e1b14530c97f055621d61b0887492ff0d844bf4a598f1a138452c4647903e27644d5864713fd01162cf8045039e361c14a85890b06163401f880c94b70b743284a1f804e005c08d42d7865e184c691404585ae01142dc84f308d620444d8c8930e090d7e05f818285af0114078c5b901c21482022c0f105ae26c414a810111d6))) (q (ReplayFast.packedGroup 6 0x2d1a019c00d008a02a40a1817f0c9a17dc079804f060a008c01382e105b603cc022800d0152050c0bf864d026e013c18282dd01a600cc382849d1a2e01b428781868287087c08a87d081e70114500800d0b96034c27985f701520c1416e865106e21e72054c045001a02a417f865503ca04542e581430801034e0198521001a01140bf864d01a60d5409b8a01157602bc047892305c20b7c079820903be17dc2cf802d051a137424e8d3f06e20b5411b40f38bee0a5408085211576248c01480af090214040b78a2f0a6208ac0788c1314862402069c00d008a00cc05485210ec20bfa022c00d02fe003429384f3008a02c4019800d0a4e13cc0228f17016b0e7c7114045801a011429384f30bee1e74019852106aa04dc55d8923016a0594302837d02de00b205ac4c50a42388c0dc839f074616042c787511b0d0116006817f001a149c2798033079602c401983cb0b3e003429384f30bee01142ea8521016a06d429940b580660b642904045801a149c279803308f60f2c02280b1867602c4196832f17b102c65e783351a450116019800d016a109409b8171005900ce0228033001a02c46d2857d0b0639f4148811505fd02c6019800d01a603cc08a85cb01621002079c03309e60bfc2fb88ba81a700cc00680a988fe120417f4033806601166ce800d02fe11b2019c033044602a4022835504d501160c280a901a6003401985c90fc613cc2fb8a2f0a5a088c0bf80f310660cec6e7879906520d8c0f8804481e714b40794185806600342e487e309e63c5a054c0d3001a00cc2e487e309e617dc517852d0446167c0bf89df1b0e3c5c0c2833b042e13cc19480a90ac1061610b852d0e32155405f8198815302a4278837681e705f438c4033830a034c00687e302fe10ac2fb875501e600cc6db851b039900ce0c280d3001a1f8c0bf842b0bee03cc3aa81110a3600cc0e6c7990bcd0616069800d0fc605fc21585f70b3e0486373816481e7167c069800d0a8e244c20d84f30bee28bc37385530a5a146c06bc16509ca07ac1b1832919822ec46878cf915fe096c06b86c281a7003423f847b08ce034c6db81370059034e0b8800c816b00340b882948163161c1ef804f08220c0a055c5e30a7901166868f1705ae2f62006c045001a038c4f3406d93d6345c192814b028a2d02030c705029605145a5403381661e32006c045001a00cc23b806113be361c14a8abb0b1209ec08b8a2f119601b417d8533052601844ef8295008a003455d8d8700da00cc23b8589145e045c13d88cb05f614cc16e858d0b06163c03b81590113154c27f406d80c206141078185008a00cc0308d870b1e048423284770b1228bc00689df157604dc0c084b10972034c0178561075a02e2017c9df0b3e361c2c482250a8e0a543208a6b04f608ac25285530e860b4c301824f005e2984079808904a900be05a80ab016226d41c78d1d005e331c6928cf31a3e33fc118806c81e703cc0e6836c81a700cc02280611b0e163c09084b9001a0a54320846508ee034a0e6c1f50475034e069803300c201146c3858f02421194290418580c2277c52740778b3e28f2030c077062e25b4030408981120abc0a0834f100a266c46f89b90436054c62e4061801a01dc022803300c2081c0278ed309da1904139406180660c5c6e78077008a11dc2cf8061024216042c3858b07be3d3474585530dce16fc27f406180ee00cc006804508ee3c6408b8317026e167c6e784b907e6119421c864100c20d346c88f4d0af207043cc81850756140427180d503d207341a2823504870a6464189f7048508d642b882510b208d442e43ab81723a242b041cd8a8e154c27182d301aa093c0f481cd10ea0ff431082990c5a1b5c39380ea873718fc0a0861284e714b445642578c56338a12ac255011327cc00c808904ae0db406d82730c620eea1b6c687173d09560a086d704aa0cbc633849518d90956634849518dd01de0068317157601140198077009e095423b836d030202bc0508533069a28ba1b6c25508ee167c7698d51081a03741478a2f06e20eaa18bc31706ab07643c64317801a09ae359878c84ab11dc1fd8db705222aec2c489e506d901de0228033001a01dc0908255157621a409083df0b02162c6d284770b0e28bc12a826b1b9e3a2a135c5210a662aec0574255824216046d2858b0b0e11dc78c828d021e045c2cf853f031a11141aa84251e2e11743c94157855625fa069c0dd051e28bc299815706f901de03b8045006611dc78c800d0c82034c23b80b90c0a0df42998a2f09ee0a3a069c4b9006501de0228033001a11dc78c864108ee119425c8425026e3c641f9828d021e045c2cf852101e2077c0d88abb0302232c45e826b096236441a685d505de1374299835314d6033403b824f143a09544f480d307360c5c5ce854d17850e6e5cd854d176d034e5138bd5174227d45a2839b01a6192a212c52104121e32019c03313be1d7a1fec361109d0db62998a2e85b30594124c4e5041d090e6be8b4083730f2c711836d073e0bba019c0450066090c236864d0bee104412481b9036235ec35e81830176232c16c82dd0ca2092428d803285b301141248033030602ec434824308da18e414684e8849300cc022824308da19342fb8411001a1e646788243001a01142368639022e02cc3c6875e8487) (q (ReplayFast.packedGroup 6 0x9ba003c0ad027500160878001806200340008db70016001c002859f044a16dc13c802d12ea0aec128402d88be1d74366862e800f16dc13c871f000e01f44ba83e505ae04ea003c07b0eb9001600089df001a16dc13c8031000a0a940ec86b2800b00340c089df034216dc13c800b1586167c098897505420f743ae819105e2194c03a81c11dde03c404740018062167c00381810002088c3a18090800300c40c0859f000e08940178e4d000a065c11b800d0a8e1e64769875d04a2163c2c1858d051a286409d81c705a61d0c71f82671d46156401680010506055a017c031000a065c11b8007157600342cf82250a8e2b0c14a8d8700661d0c15f858f0b06163413e826704be156c09d823b0eba046c00b8ea30ab2157c01784b101ae00d4079400592da001a000c1610312014c000803b000a0a6409e81f7164d001e018800d1586001c025871f036a373c29080dd040208dc03b82ff011501de22f862900ee1942025c0070062003455d823700960a442c785830b1a09f409d80f51b9e0604561874300f2323a07ac00d062213f2025c031046e2aec003800d051a012c07a8ac30b3e14840e0825103260f7422f87590c521644214865081eb012c11b800d036203d42d9813e800f00c414a8d87000e1c7c120408b865232240a08bb480ef117c3ae82dd0c5d001e0ac8d8704f6160c2c78295006200345618abb00ee08ac0568641027608ec3ae852101ba05dc00380f301150566018800d1576361c2c1858f052a02b409fc2490275045e47f8505120500c6018810f11ba037c0c1410f8b120a44320834c81d7148411a4031801a167c01885af0c2a170c3af8db7001609e410340d1855625ca057c023060a0342018c0eb001a00c46db800b015e043c5528411022d043e01880af01d614c400685b704f2002c6db859f021e230c08b80d180fe034454d41178b6e0b5c12b410f8062277c05781b301d614c400682791b6e11f4554837b1e3e22f2068c08501760314068837c815f00c407580af0822038413c825081c3146c0f940af806203ac13c800b13be00342cf80af016607042908e590f0613ba057c9df034200344af807f010a02ec062807507a20df417880e1011f1ea46ba84fb06ea2002018c00d01d6023c2968abb015e00c41898311021e065c0ac829505220b4c2d180bf0a86097c0dd879f1b1204fc4c18293022e3c5209fc13f0506087c1398996843f183c28b413f8a56202409f85f304b615ac6e0885d110e2b444354159801a03ac047803108de02b410f804b0b66167c0ac8d6510190a4e1568273050712d41c542738c1e382c323425b901204fc12d81170a2d096e443889f1cca228a10fcd8702b210c2047cabb015e00c400683130622023c14a829104fa08ec27e85211c46087a047c00d015e0c4c018824904e6012c0478e230492096a139c00d0626388c13942498b3e0924025828d0362079c26c84eb04290926124821684e7361c11d825b8a42087a0acc52d153235142af411788a20e72057cabb001a00c408b82911b0e012c1a880ae822f1db4006410f8a36293c10a40af8b6603d4139406780ce093a018c0eb001a00c455d8311117a1b94183403181d600c423e88bb001a0f742cf85b3015e0644290815905220c1c08b88bd038214c454d40af84b6361a018c0eb157602bc4f28d83021e045c21c847d117600341ee859f05061bc413d828d0c020384115820f0b66235424287910906190401888ff0faa23e446c82c906fd03ae006859f0ebe36dc00582790b6e03ac30a8c2d040f20344ba861081d7003407583cb0ebe277c6db800b040e0a4c16a85b705af09e42cf880d12ea25c216ac2790b6e167c4fe83dd021e0c9c32a85210912396421080b0840f0b543af8db701d60f2c290820685ab1d7c075829393be0684006895f00ea03843d887ad0f5226f43f841f786ce07da103c0b9040e1942139c46f083907ae2378efd03d509c618e8cc284d70c440ac425b8a420562075cd9d01d5095e13c859f08de1dc212ac0ad08de10ba127c5b30df613fa11dca0106d505562b1836281d700340c180bb047611bc3af8279117a2aa2000cb1b167a03ac5818b3500022cea029c14100a6093c0c4832f071231b46028c5f18ea321c0bc8154849f32441978c808077095c5c08b2116a22dfc584803b16f508ee0c180bb1af600342cf875f13be36dc00582790b6e08ec6ac813105420f743d1832705d23c8211dc5b7054a063437f80f5091108de0568f2d026508d606e828e8463296c18242098412087e23780b083d714840f5420987ba203a103c3fb060104de26c841e816304dc058833d06620cdc5d741f99e2e2bcc6ad89ee83e3114c44341eb87960bfc05841e78d461d8c01541cd872e0e345dd41b9865e0c8c67a419983ce07e462441858b66262c21b4031825e0614197832319ea33ac0188cbc830b04bc67b8ced00621ad2045c82d10521ecc41288090116209a09bc0b1026e0ccc1958bd2826f2ed419c8d0a81e7117422988e281a7034c1d983b910ed034e44e83b510e102a622e8459113d01b60e78a36801b01b400681cf052901b6138800c8067277c169400d801a00cc03680a902fe119a054c21f13ca1f8a036c00d02fe0034019846708fe04543f18a25052238d42c48a2f02fa1b2c7184033958a00ca022cc9314e6) (ReplayFast.packedGroup 6 0x80411380f7021604a405f4201809a03420fcc13f009907de15b8449108102fe15a80be81430344050812313be04fc47040a19036155c0c081f7014100f60c0803d03b2083a01ec03d1aba09140fbc0151e3907a622f894c81a300040f480d10a0624920f5c00103cd07a615a81e90e76000406881f700ca07ac6fd41f7800224920f4c00101a2249415a806503d237ea0c8c1911add07ae15782b50892242a0f4c2af056a115448440d183d2204406841e98aae088c15f82950a36079e15b88a481a3000476e845d00022bb4364869901a2145a0e0c4010f0a15d41ff40c191a20302095c4c7025506ee2048ede80bf0f7c02f416d9a8a0d340b6866483731d4429041b5821a0e4a0d9c43f0a25067e000861e81e3169c0cf40d181e21a1406841b180fe3b9c2e9824c82cb059449a419b8fb63cac48c4197859a0b143db41939af6037c25b4191859a0b143fd40ab9036155c03585ed0c3602ac2ef417787a624f20b9c69902e31a14032416592c2084c4a141618a6e0dba0acc2f30ecd055e22b8e7307660bd4342848709160da41ac833e82ab114424940b19d360acc058414388fe004c0898e30827f1f1435c82cd0d4904ae13f812a826f079c015858f062210da090c4551e51046e03282c51351045603282c510cd030606088b682231f74795891a821f0b3416287ea8217115407bc0f7059a0b2c3e440f791620b3c3ee40bf817e1f6a07ac5a11bad035e22b80d70f9a0b2c3f040d7859e035a078c065059a03c2079c45712a503c673d806481af0b3445b40d1817e1fb43ed40bf859e0b3445740bd87460ebc25d40b58106193a059c807085902c622d84491111028e240867681231414266408f88ca36d2045ccf703720c82044c2f71d7101f61e28d6680f70684003407788b22312005c2ff07963bf4237800a80db0ed439c405d920235cc47f404d88ba048c28b404b876222e2023c3fb008d002e26b800b1a11011e50f804c808b12f4003403b817e2b6a01ac9d9134a267a019c58f138900c6311830910da199c1f3402f939634ea016c24301a9003629b89da8017002c4ea82f305ee2702005c2f505ee26ca003c59506e500160cd8244800301b4000817f000a00046db802d000200146db8007005e277c005800d004203840e0402f82e21d52006c007000a36dc00685b704f2002c4ef859f005e290472780b30af21064152402f800a00342db8007001609e42cf8db713be00bc01880b30af21e0c152403181c20012017c00d000a16dc00380011b6e09e400589df0b3e00bc0e080b30af2064c1528427011205c4517402f800200143fc846f001609e400685b70b3e230c0038db7124627f40b88120800f00146db810113be068400685b700021fe413c800b0b3e001c51588c3005e021405d80c514360c6c0258a41185a10e4018859f04f204dc042807f03d2136c285842307aa0d843bf877d0eee3b2c3bd40318e1a1c843948a890e2100be0028279001a00042cf80071d9a00c2003c0051b6e00342db80010ff209e4005859f1186001c03f8085017603141e8837d02e23b92003c005001609e400685b700021fe42cf88c31b6e042c4ef802f0af202cc2c582a50846109c6da8006805f00144bd800c800f11bc00381f8800b00040bf8001000a1624148802d82de0d32002c001000a00b43aa817314423a12016cabb000200340178619000a167c10182ff0b5e00c40168027002e0f8c37d831116e6339c1d4817d00f100be55d8001000a00c4016802e8063205c0d981bb00b900be000817d000a00342cf8029004e005c0178ae30c8a0c6c065822c805f14840f5811504d60a42016c001001a248c0da8f2f017a009c1f18a250b0601ea002cabb000200140be874300f200b42ae8c450ac100b60028d9d0002001411b817d15761d0c16984b700f2098c016893312da0992016c001046e151c2cf811502e205bc77e846f11761b9c17f816502aa011471f8299073625fa002c001000a0a440888115001a00b4620846f005e388c303839f04a900be11880b0805b00040028291022204540858d87157600342cf80070b5e2904461817d02e205bc4b286e1005a128c1938dcf082e0e64127402d90160df429940078b3e00ec290400584fa160c2c78abb0002003403b800518821dbc11d80b50411001603b858d0b06163c55d8001001a167c280808b0a42290421c817d046e065c4b2874300f2082c5b980170222280418588170342011c002807d0dde001c26a86970d3e285432e8675005e0d02003c2f7110a0aac4c24005800e001444c88f5140601a413485371751001e019800706fa0d14016803505ee00c201ac035139900b64e78a0711ee086c3544007800e1354763802c811701dc13e85830b1e2aec000800d124637643d7407d8dde001203dcdd9041e13943b7407784fa000423f81150fc6050c6e480a280a71f4c507404b8a42082201dc763124500d629b8a488063135434b869f142a197433a833f068200bc1dc8a45006100ce0688862806301a444d402f81ee051c1f7400591fa00144c8402d867e0d0403480d2800f0bd417b89ae800b274c4108a0c800300340188ac3000216241488007000a28ac07588dd03020b4413784b30a82239a003c0010b12361c148857d0b0e00340188ac3000a06d4075822311ba060400384df11ce)))) (q (q (ReplayFast.packedGroup 6 0x64a07bc0090ef101060918129159e010479481211c1901060048f5703e6010405780091eae06841118129024616e421d817101ed04a60048223024605e405f85a1025214c405087fd01c904a600481790b3a048c0da83dd02520596123824d0c360a3c2778f1c825316842da812303421a6c0b28439025106d600481790327048c05885b90a2a12742368d2682f335840f941658b3a28c451983dd0b9e013c32c403386a60c3c019414385ee2212057c1d90b82084428f80af0c9104a656080e4813302640a1410f85a20332004c009021e2a9407ec18105a203341e085411cd103462d082b501a10026000810f0012048c55282d10b4205940bc8f29024203f45768d2f0da214d43458e6907620efc094417985a2048c1ee81791cd2039c0c1806b0b0a0efc38c80ff1c7505e629a84df153238b469741658162055e28a82bc825311340c9410f801216e429040bf856e1f92010c0210022070a004c51b001202fc000812303b206040bf82d1021e14c423c870f036e04a411380cd078a126418984bb1c1e093c21c8f428253167455a8a4d1b0a380a087c2d102fe060400081e9007a0bfc08e81a11c9a043c04280c50de60f3c0cc85a10eee34dc3bf410f836e076406684990626383c37d8649049e388467340af82623962004c51b017e000409185b903b2002477e846f021e14c4057870f036e08342fb8129026219241f183111c8e2a641274129835e07642db8e590afe15ec0ab410f8b723bf415a81650b422bb408786d107721a2c2564009817e16e40ec859d07ba036c0d781b7001214c423e8a9b02522b8c0f5822b084204c412786fb00b215dc0da41298a6211f454d859d07ba036c0db81af000204a409886490232132a004c0bf0b3a0f7406d81a10246002422e85a115821ccc3be40db83b21c3c10785cd0e0213bc78e824480130f2c05f83dd0b7207642db81df052e06bc0db820d045604c437d8649062206e454c8231001217d42ef853d1b920d2452a85f904c2073406d873d02f2123a118c59d054508ae0d7859d03b216dc72c857f0b12055e1408156825316740ec85b71cb215fc2c482810252147a0abc1b70c9204a609b8311153206e2088c51f1ced04365728342817f08ac05f80ed813a14c41268ae3035e3c7205fc22b02fe000409180ed0a36117415a816515da02fc09486c90d9e1b4408886990cd2196c345815681db08ac2dc846d08ba048c2da81d90dbe04340928ebd063e03b41788aed0d921a6426a81a1048108ae00081230b7208ac298819b03b21c3c0d080a702e316e4279853102e1029e29881d90e1e08342da81d30336077c14b859d045a293439a8003094e29547a085f50bbe14f478e86ed01b6029c39e848f02f217e2116c47d0a620764387819b08da2a6c02f85b503a607640db84450a3e1c8c0928e588457048c0cd822a81ef02840d0812301ed08ae000845d0455070622281c0845702840d088150bfe37ec6a940f781ee20520b8c81502e2354a057c011015d089e0418011004601fc0428e851571055671e806481ef0004091822701ee1fdc1438154844f17ec34084430bf9074e012827f03a63af210fc09d0742072a0eac1d51bd501e6000850900f107ae02f863282ab16845768dc1152e1b24142856d14a501e6049817f00f211740aa8aed0d921b3c36886990cd2196c34582b502ae07aa100c23f0ade001a03cc0790402104441581e684032494072845d1bf5012e29b8a4b086a012c3744079812605fc04984811dce0804296809303ce05f43a180791c2d08064928201042737ec072420b843608f2104ce371b9105be1be816f1a0905de1938029805238ca087c177125d024e2848001055e043c04984570fb1024e22e800104120aa40328dfb01262492104c001021d081e3dd82c910c1024e049847915da1b24000852d0786157c29a88b901c908062dc8764821f16840878dc082e316845768dc10d9e1cb42ff410f821e05c2049c001012503ee07d8aae81270ad404981eb855e241a0f2c1e51031066e28d82228127168405081a105ea117404940bf925602fc4964173811a3792050c2b70141035e3ee82c9123502860b980a101ae065c4ef87b5059220ea0c9c92f056621c2050c0d7014205cc4ef81930246115c28b4193856e0ad4422417381ae07aa0b8c90505921f5a0aac2b51d3d035e0aa812301ae000476e415581ae0004085c19111c1035e0aa85bb056a035c0aa845b000202844b085fb000224bc2c985e90d6e1f4c03240f3829205a206bc0a10216055400080a101ae0ad400080a101e605c449740f382aa02842d080010b261eac07941718002164c311866702e105564088a9d02aa0b3416287f50142077c54e8155059a1be457686d10d161b3c32d86c90cd21a640ab415595da1b24000859303362bb4364800102e504463338685139903de000812301ed042e40d81930aad03de2d080d18b2616f436481111446066a05fc2f702a9028615a80d113be02fc050801d024603dc2d082b703ee212c41e8aed0d921b3c03286a70bd612fc0b08f5c81ef03444ef80bf003a02840f48f29056e11544258129107902fe068803d056a03444ef813f01a2277c09180bf0b26189428b860b0892052449687df1cb622ca05fc0d10246277c0f480bf0c4e0ad470f893e817f03444ef81e90142) (q (ReplayFast.packedGroup 6 0x144d189ab135a1cc4068400380b2000c0bf8dd9000600040028595001618740ca80410bd21ba40188103125201f40a9895a8063207c7438812801700140018dd9001606040878387094a00040ef8595052e189411f85e91b7a182c31a86e9142a00d4018806512de0ae43f48a4b0a6e18ec0b18167029e169c24b85dc806b26b44d588010a6e15940b385dd08e22682018c28b0e6e068410c82470a6200f2005cdd9000200142ca8dbd0cbe038400581950206200440f87410fa9002e00280011bb2165411f8635001600c401f81168063165411f8635015e0bdc02e400b9bb200140018595000236f432f823f0c6a01040058035006200fe0d4828b0e6100d62ca8dbd0cbe013c018c06512de1d04494400b91e61f5446c877511d9000e039803f00e6000c00280351bb2002c0d080a101de05242ca8101000200c417880cb020e20ba065c481013a0be450d817501960822077c59513a2276c0a48e1a814306842ca823f0c6a000436a80a1089e165411f86350c4a19d400086f71c4a256a050c9450516267a005c1cb001500d60018001000a16546ec8dbd0cbe028401a810701c301944b789290e8222fa01ac03513b63afc4ec40a18b2a08fc31a86250cea00040578efd05ee0fba039c0a100e6036e29780b185a235ec25988ce815f25144cf871b11c5028600180050142376400540a18006000408e80051bb21874039822f0a6211bc77e81d903be0a5c5328a671876310c1298a3b0c4218b413680cf0d3a1752039c003000a00046ec846f0c3a047477e8073006a071c61f407385ee0c22037cc39028e2dc2033ca1d06c204bc0a888da80bf0f2c0c481868007376402c800280b70724265405983b2146c07080e31ddd00fe0be82d1007e0332024c2eb06b500fe000819b0a363d84070854100b60782001c0050006012402f83dd03b216d42ce805905a201bc72c857f0b1209fc140806703da040401f807280df017c0008131053a01bc6c0810115c201ca037c1d900020bc417e805d0e2e14042a48dcc80bf16d40e981d908fa11b402f8165088a00ac05880ee8093167402683dd0092016600080db034206dc0578501041a38f403980650206207a024c04d017e0f2c2ca8dbd0cbe17a437481d90002012402c85cf022215fc089806f0a023b6c39287311a9214d405041138ad212fc70585da822316741ee84ef03b201242ca8dbd0cbe17a43748001054612f403785011db61c9439880a10a6a13e42108a33038a0842050c5dd0a52086c782406f8b2a36f432f85e90d6e08fc349805d000e0284771890102c2237a02cc53307ba167400084050162046401f85f50ba9012600082f103ca0174280821080070014024847f00b203b400140598b6a11fc0e9846d02e1012600285950b3a01341ee80bf0092026406d80af034208342808e3d00e628240a486d880930f2c0ec85b508fe16742998049183a0a92024c3dd0b3a378c098829d009222542fa817d0d29012623f8113009219aa026c49d13c60f2c05f864d08da3482020c001008100ee26581ed1aed003e1f083f107e6003c04d8e3080070f742ce81d9007605c451884ef02fa000c7778a9909be376a01dc1d907ba28a42db8001007616240be82a51aba3bbc1688003069a04c46f186830bbe140471080870cca0134037403b83b20f7451485b70b3a00040cf803b07ba28a42ce84ef00b200dc25586a106220bbc7108e3a80b30f7451485b70996044402c418983120ee450983b5025e236a0c9ca650ba905e6229810d877204320bbc4411b7505c602f863305fa044c20340ef8e460c0c20140b1850203bc058416580261e142c78ebc81f706a407d415d8b2a35d411f82890d2619c41f640d78fee035a0adc6c712520b344004129825222fc163892882530b2c16288d880cf00ac09b831100cd04861dc84a90d7e153a07bc59506120a2401840f587722bac22583c881d332f465f8323063103461dc87f080e7076400081f300e6083a05fc9bd133a282a039c501034238f4025806480bb35cc039805c814306a42648dd5126d01f64a8815d12b501364d0895b041627fa002c07d0002001410e804c80fb0004068807d017e05fc2ca82b5029211543ee893b02c6246a03ec0bf000a1674068843902fe03d40df80a100be03dc2db83dd0a962ad4320851f023203bc074864308660a9403e85cd091103de15a81f681eb02fc068817f0b2a010415a814908921f7c4a381631239034605f8005024605fc06840bf800202fa068c13f0a2d02fe22e8005024602fc57686d10d160ad445b8a3f116902fe15a812315da1b4434586c9000a145c3a580c1147e247a058c1d91cb101ce7408064809f06a4025c595040101062db854b156a046414081310575002634c866f07d20fbc2b684d0800b0004002817f01ee048c02080090a62013a004c0f70082002411180bf000a048c2d0804f08f2012c072404f9e52115406840418012088c07b80bf000a048c07280410a6202840d08aaf0d3203d2020c59d149a0a3c0c08072800b0024111812301ee02fc00281210425001607b85a10012088c05f80410b6a048c2ce847f009e173407282d11bf61b7421c80b1034228c41ee82210009013e020859d01ee056c004812302520f740b283dd0b3a16d46e986ad051e13bc0bb81c3009e19aa094c0f70012) (ReplayFast.packedGroup 6 0xc010800b0362060a005c0070046004401b80bb018a30b40018db5003e047c00480211b1e166c53c805f09b6139424f800b053e006c2118032806f36d4011846680630ac43a34023985a146430a8007018a008c6da83150176030c57a81d10872002400180210022363c042807f010602041e88acf08fe05d401b83f302de00c410e806700ba009a004c007000600440628023003e36d40048ac3026a05fc2328715023a1bcc18a83050e220bdc25883f48013001c00187070e160b146da843900ea165438e803b0e22041c17b80090c1a195c3478ab3021a1c0c552872a80771c746da84390c2a390438a40078b62170c28c8001000e00ec2d88da508ca10e45618045008e05fc02cc057035a0fac3368d99056225644a78927079a1f9a023c007158600ec02280570b62369421c8e63008d015e1ec83d70562251a028c5b10b8614046d28439099a16c46d284391cc6354a022c0070b6236942328ac30b2a05fc02282b11275011615887dd12361dd449c403b8002001c0bf80070b62170c2808da508ca10e456180030b2a00ec2ca84cd032e081c42087b50eea20ea01dc87d0f7221ec3ba885e800f00042d88acd0076001c0018c2d1b6a140421c804500ae0144158893d05ee134c034865701220d0c2fd83b1076a24bc298809d09023d640324057800636d421c8045056236d421c8c2d0a0201644a182f700d213342ff84d30cae0d0c0ac83b1126a015c1a2847312b1016661685011b6a10e446383b91d6e035c02c82f105ea24ac50d878901460d4c711405988ea0192022c045108a21fc431810705ee0b141844045808a20fc07a884a808b01144428143106a03da022c8c7058a03d442f403b8002394c0038031800630b46da8501087200ec018804500a30ac44b040458062000c61685011b6a10e430a803b0b2a0ac44a78069091639042ff847f023612fc04a89350496072c356849d0bf100c60018c2d0a0236d421c8615007600c402282b1129201942d386dc808f0ac403240458c2a16540d081a703f625242d380450bf6019425f8dd7137e1a64353892f01921f2a022c6151292169c01fc5e91bae0192018c615000630b42808db5087200ec01f82b10062019201fc1a703ea3a742a8403b8c2a165401d889d111a20d4720403b807600fc4228863058a38f444d403f8b2a386c0188114807718542ca803b108a222443185a70bde375c44d403b8c2a231c142884100570ee407840198cae1a3c0bc4007800236740158003037e30b42808db50b3636ac01d800700be138427284db054203fc0c2841500160ac40328e3d01821ffc75d83948017068c0d281f503f6069c45a84871749001e00180191b6a00ec61684390056179403d8dab037e14940be85b10b360b440668313000e002c019803f075e10545b984db0afd00fe0018db502fa0b4406683130b36071c0958dab087216c451a83d50b1604dc01f8709013614cc4ca403f898220a2003c501007e12f42f28006807736d401584668067051c09e8b36805700ac61680031b6a006423f81bf0b62166c6d5800f80be076c27084e509b603fc5b98a17001e14ca015c003003217946da847f0c2a06fc21c859b02fa36ac16881c7019a04ac03d85250baa14cc0078a290056002c44a803b1aee00dc019400b9b6a30b42d8859b05021844005402b88fe04946ff83790cd5009e65c81ff16e100666ce8018803730d40ff8b1e8033006400d8db5185a000c6d581bf0a0210e402f8026803736d400c8467000606fc1af8229185a04ac6bd8e231b56139426d8045008e14946bd835f027e30b428085b10b3635d4178801b0a660a6c469401b9df2047404f801b00a20364673802a808f04740d281f503f607f45924045985a000c6da84390a02009e09f859500f635d40a18e3d0f82226c03b88668037027c1c2829b0355006661680031af6388c1af8db51b5604fc0df84390a02166c2ca86150036017c7a784b3069a01f400c853300b6011429d40198872175447d83f707f2016406c80188037000c0df835f045230b40958d7b1b6a36ac2d8859b09c2139426d801b0b9a14cc02d8b730bc212cc1f983f100a1006e30a8c2d0006136c0bd84e51af6388c1af82291b6a36ac09f81bf0872166c04f801b0142149400588fb01b2057c09a802701f2011c0ff8067197102862ca81a3034a069c72088b2803735ec71185b10c2a30b400184db013e13941af82291b6a36ac0df84390b3601f405085250035027e04f82ed01be005c34e88f1070102860df843900fa149447d813f0872165402c80d9004e011c1b0407d827e01ee2ca81a31c261e5a039c1f503f62c92037c8e516e100660cc81470031017e02f89770f362d8202fc1f503c607ec5bc405980b221c202ec59503460d8402c81a5034e22ba02cce4110dd00fe20c82a2804f12740df805f00de16546d881a280270724173400b804a004c0138ef90bc2119a001c001000a000c6ec875b0ee60b1403a87ad097e002c03d80b4801712fc3ad80751ea21cfc25780fb0202041c37e82050f15000e00280030016395c000819b025100d628289ba80631414068400b80060004002800b1bb205fc0ad400b8002077c00282971bb2002c4b1896f0572019431e816b097e14dc282845907721ef409084751c321234243834a8017000c16282851bb2))) (q (q (ReplayFast.packedGroup 6 0xc600181911b6a1bd401b8439082600a64aa82b11121003e007800d003b000c30a801b803a006a007c00d0006003c3c08029061a1a22007c00f000627b40018a05091620744b482cd142237b40bb402391160ac44a5400f801a000c6da84390322001c01182b112ce00ac4a5400d801e0032013c031147d0036013817f001a048c001810a801b003401380411586056c67d8003006625a2013c02700061b0400185a10246039429b85b9007611741dc8570806336a437b40278006009c6ec8a11140a270450785d713f5009e00180091bb237b44b48003140a000c01380ed1039009e22c8a11059a386a006c00d001f066c004400d801e077c004822f000606040bf82d1019a06446ec8039008a00f40d781b71c9a073c0ec81f31e3a14047428047017a070408e86f509e6316c61d8c3f0062009c0068794808f37b40c884390bd2145c35b8053138101160018009001e37640c0817f08f214c40ec8eef0e1e029c106811d0dea13cc23585f7032500ee4ae82b5140900e63608a10801f000c79d864d001e00e40918156807328144f680bf01e1003e00480ed001e000c01c8123021500e66ec804c8063000c0918769087a00c2007c00f001208bc1b2843b023a11a40ef8003052e1bd462181d91876094c51d86210c5a09b40678182801f00246ec822c80130024007817f03f100c615a893e801300c4007800300122b0c00d40098062000c00d800f02fe003c001808f006e126c0df86f5023a00e46d580088073222c0d987be806f2204158893e8063000c0078031158625a46f6812902fe00ce5618003103a01044ea81090c4a19d422986f713f5009e279802705e60c22018c0311bb204a2018c003006237644b44031800600c46ec89ed1bbe2752018c00f02fe023c6f68003011e20744f689a70eea27ea013c9371366377c4db401b804e228a007c0310036003a018c00f08ae000c0918aed0da21a2c15a8a3f12a900a645082b312cd003e0078003140a003c0018969001e000c47f89fb0596116424385991b61009e15889688037000c304400f9b3a000c00780051b6a126c6ec80070872006c36c82b10772259a00dce1b1141003e6ec8dab000636d46ec8d9d000e126c230801b004606fc23f8db51b3a376461685b10b36003a011c8471142222c2cc83b90582224200dcdd91b56000c6da84391b3a11846ec878f1af612840038023037e006a011c84710ca22843df85991189007e06a81e303de0c6200dc02703f607d45d2401180de2394172400980e6006a003c95d05622262002c5970b3224fa001c001000e000c00280090e5e0ac43ad400b843214dc5504009800e000c002800b109a143400f800901fa004200fc005000e000c005884d0a1a001c005800512c6000c00480110a5e007c4a2844f01b60194467809d126e3ac41ec895a803f258c426895b090e007c03580ab00521ab4542816d0bf22a64734401f92c6256c24389290fd235ec0c1873502a6127c0718c9f03fe2d72008c005000e000c005884d117e06940948154801700240018007000a002c00882b1078e1404453886b02fe20dc10d81a90f86040c145863704b205cc30b88788023002c00480fd00160ac40038003000a00440bf87c28023004441b400b8562000c003800b000a227c443844f112e198c556400b8006001c004800500160f1c158883710d6229c13a85950339002e00180070012001400582b105a214bc058806b02fa02640668d8f043e229c70383470be1002e0018007000a0ac441b81a900161f0c23f886b114e12fc10d823d155e12bc0438697020205d450a814c8017040c0054011914e03ec435400b8596013a004c003000e0014005800914ae00440bf801f128a047430e852108a6316200fc00b0006001c008817f000a00244b78a5708ee007c032853700461adc6eb854f0b4e0ec40c584bb03d200e44a040238fd2165479589288043121c0934011800a001c0048003109a00444b78a5708b2008200fc005000e00244b78003109a22fc13481a514ae24a4063806480130ac40018007000a165400f800902fe1f0c1668023110e0bdc06e815c804705fc0118ab503d237d4075894080471f0c447886b0eea225a004c0070006001444f88a90152002200fc0070006001400581bf106e06a4165801f110e041c1d2889f02fe04740f88c36803f000c00280070016007c0bf8023156a152c038811901ba14840988060804720dc0df80dd0352148402a8cc4803f001c0018005106e06a40df800b000e000c06e852101523312005c003000e00140058023003e141c0198031128a148417b806902fe047430e8c5115f62cca019c023000a001c00f85070006002c21c845f0a4200c44a88069006601942d384bf1bae26fc34c8937155e25040fa8ad28067141c0df88bf034a09a465d40318562008e21c8003000e00144268023110e041c06e82f7112e1bdc72f8673050a3b82011c00700060014454884d0016165422f888f10d6229c2d38275097e375c2b983db112d002e21c8003000e001406e800b0022007c010c007000a0ac44ad8487024214dc032401f856225ba008c2b112c5002e00380030872001442688a9113e002644b83b90b2a121c6dc82c510d5001e0008e53001616c46d2800702fe0024232803108722b0c02b805100b1002e00380230176) (ReplayFast.packedGroup 6 0x211c01c8ac508ca20fc00a85010d322bbc0324005802a000c15382af0a3a00ca001c005000e2b1421c802f0a02003c001800b10aa367401e88570012214430a802b10a5002e002851d005d002657582f70031001e002802f0a3a003c0028011000600bc5628465000e041c56185990a02214c55588570ce223bc142823e800f1474428400580220ad401785010006002428d8993001a0014009817f0052040c0038599009618940d0860b02d2021c122800b132d001600882b500060024017851b001a001422c83b9002e0b144bc40178b321b62003c02f0006264c28080070095004e16680348023003c00188391bb20074019400f83be36ac15881df001e05fc01c8009158a10e4155802f0a02000c03480110036004c00b890712220e9c25f8064802f077c00782ab0562000c48280171221006e24e80210bf1005e15881df001201942cd82ab000639f410189150036009a008c06900220ac40ef800f02fe00e40048ac508720aac0178501000611844848065122226ec01d813d06ba004a008c2b103be003c0bf803900122b141558003072204cc0128031002e374c008401387720ecc48a8e7d120d003e00782ab005e0ac40048ac5000601a400f8d7b0072004c2308023005a388c48a83b9165900b615580090a3200ba00fc7d70a0210e42318465096204e4485890900462b5c01b86730cb6102c1a04013855600bc00480030272146415880390556000c71186ef1229003e0048ac50006003c08e846500260d7c0de81dd00bd004e08e83f90012119400180ad06be35ec00781dd1c061a6c7af824b0796118400983fb1bea007c004811d08c20fe42328d7b00260fec6fa8003015a092c7af80d307961a6c020803f175e003c2b381a108c223346fa83f907f60724232804306be35ec0c184b31c06004c07385570496289c01680d3109e0d5c161404388c2119446683f907f637d46bd86410306004c073802d0116289c11c8026808303a418c832f04e1008e01187ef020e1f5a009c013062900fe0318a1c807b00f4001885a807b0a9c000884a8077143404440398076258c6ec8003007100ee4ae800300f100e642282ab121d00160028032800f001c46440379662103c58d4007800e264a019c033001300040044033800200cc4b4403582fe00a2019c0030002245c494827700661a342ca819d00c900ce0018001122e16a46f6803302fe066c4b7815b007d00ce00089630006245c2d4819b12de11641dc84c312b500560178015158e0a9c157800112c500be00a8003005e00cc563898e8067000c15a8001121d00be563802f00020072017c0010006264c48b859512f217bc347800308b228fc4c6401d800601e476e4017890e243200ac001003a171c001802f0ed600742e38001005e06040bf80370e021ac46ae8ab5002e010c30e8015006611e401a8d5707060ef447840358b9a174401a4033803a171c000802f03021ac455a801508a605fc38080330c3a357402186bb0052000c01c82f3011a297c52e8c4d0d1a091425c874f033216cc0244037803a171c000802f001206040bf8003007600dc10a8217031a075c0db85b3019a1264189875901660bfc171403b803a171c00080090302000c01d825d1a6a08540eb80cd078a12641898759027602e405b81328077060410a821704c6063406683c510320c4c05c403580060894229803b054e01944b7803512d100ee4cb8999006a264a01bc0030d1a00a40528039011a00cc01b8ab5028a052c0568b028073000c7368936806f000c0198ab508be02b458b8141181500ce30e85a48013000c0f38f250006079c004401d80020072018c0030acd00760178ac700620a9c1558951109a007445f819b088e16ac4b7806514961bac33e8032803b08bc018802f158e0a9c4a8812d055621340bf803712d2185c4b7803b007208bc0018505104604e463d801d0466063c639403b94de08540ea8216807300c40178ac7054e254409680030a0a04e46064037958e00bc01882a702fe00a449b808d12d237b416789510eae189433d860b01e600ce288895a806300bc0bf8ac70052000c48b8103056221744c98003122e0b342cc8989037600c434680331332185c4c089971312025c4c64033859a14140274031859a1664001819b13322a7c4cb402f80020abc15a817f0006024c488402980520a9c15780010fd100a600187f3056a00043eb40278006209415888aa8047041408189088043242c248890c803b319411c8c7a803709a40d28507018d00564a28003054e261a007c0151e950036490899880132174153884c800f06a40008916800b3a3c001c0050006001c000874c800f0ad415887a91bb21c82002c001000a003400180071586006a003c00d0006006c2da8005001a3694001808f004610e40bf80370dea06443e340058062003c00680090006006c00180071b6a185401b84391b3a0074010806d004e00142438028800b001425483b70d1e19bc6d9856b07d20fac14386ae804f21cc15889308043027424088dd0495007645082b112cd003e0018009001a003c018801d000a001c0c883c7004e00bc0104027800636d437a8037005210e401340318006003400d80031b6a10e40038a510045003e001800d000e003c001803101ba00bc00180050322008628b89fb134e20744ea83d90041)) (q (ReplayFast.packedGroup 2 0xa9c15780331bb2001400182a7001e001c01e83b9001221042d588470a0a122c34880648013003c0028007007a000c15382af006616bc30a85c3107e14040048846800f000c15382af1b3a00ca002c003054e0abc019800f00722b0c0028841158a10e4003867b0a22210a003c003054e003c00282af0066) (ReplayFast.packedGroup 0 0x10006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25073 : (runProg 6 (evenMask 217) (s25073,get4 s25073 0) p25073).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h63 h64 h76 h79 h88 h93 h94 h96 h100 h109 h114 h115 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u95 := (R (R u96 (R (R (R Z1654 u88 88) u92 92) u94 94) 96) u128 128)
  have u80 := (R (R u96 (R (R (R Z1658 u88 88) u92 92) u94 94) 96) u128 128)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u16 := (R u80 Z758 80)
  have u31 := (R u95 Z1553 95)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s25073 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4977 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u28 Z988 28),(R Z5835 u109 109),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2185,Z6905,Z2185,Z2185⟩,Z3425⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5151 u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1277 121),Z6240,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2394 126),Z7266,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3733⟩,⟨⟨Z440,(R Z5308 u117 117),Z440,Z440⟩,⟨(R Z1760 u100 100),Z6713,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2666,Z7798,Z2666,Z2666⟩,Z4123⟩,⟨⟨(R u96 (R u80 Z804 80) 96),Z5462,(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨Z1974,Z6813,Z1974,Z1974⟩,(R u121 Z2956 121),Z4546⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5054,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1044,Z5980,Z1044,Z1044⟩,⟨Z2224,Z7022,Z2224,Z2224⟩,Z3519⟩,⟨⟨Z295,(R Z5180 u114 114),Z295,Z295⟩,⟨(R u95 Z1384 95),Z6392,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R (R Z2452 u79 79) u127 127),Z7489,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3783⟩,⟨⟨(R Z492 u76 76),(R Z5333 u93 93),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u36 Z1824 36),Z6735,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R (R Z2718 u100 100) u114 114),Z7843,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,(R Z4168 u114 114)⟩,⟨⟨Z864,(R (R Z5564 u93 93) u109 109),Z864,Z864⟩,⟨(R u71 Z2012 71),(R Z6834 u88 88),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u63 (R u57 Z3019 57) 63),Z4668⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5079,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1109,Z6052,Z1109,Z1109⟩,⟨(R u36 Z2247 36),(R Z7122 u88 88),(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3589⟩,⟨⟨(R u71 Z322 71),Z5212,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1470 u31 31) u61 61),Z6480,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u57 Z2515 57),Z7542,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3833⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R Z5378 u117 117),(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R u36 Z1842 36),Z6757,(R u36 Z1842 36),(R u36 Z1842 36)⟩,(R u115 Z2857 115),Z4254⟩,⟨⟨(R Z913 u114 114),(R Z5741 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z2064,Z6867,Z2064,Z2064⟩,(R Z3118 u128 128),(R Z4917 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5107 u93 93) u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1171 71),Z6148,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2271,Z7203,Z2271,Z2271⟩,Z3665⟩,⟨⟨(R u71 Z364 71),Z5274,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u65 Z1694 65),Z6640,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u115 Z2646 115),Z7623,(R u115 Z2646 115),(R u115 Z2646 115)⟩,Z3878⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),Z5400,(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨Z1925,Z6793,Z1925,Z1925⟩,(R (R Z2929 u88 88) u128 128),Z4342⟩,⟨⟨Z971,(R Z5793 u109 109),Z971,Z971⟩,⟨(R u121 Z2119 121),Z6883,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3319,Z4945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5014,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1000,(R Z5848 u117 117),Z1000,Z1000⟩,⟨Z2189,Z6912,Z2189,Z2189⟩,Z3446⟩,⟨⟨Z262,Z5158,Z262,Z262⟩,⟨(R u28 Z1302 28),Z6264,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2405,Z7270,Z2405,Z2405⟩,Z3750⟩,⟨⟨Z459,Z5317,Z459,Z459⟩,⟨(R (R Z1764 u100 100) u114 114),Z6718,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u36 Z2680 36),Z7808,(R u36 Z2680 36),(R u36 Z2680 36)⟩,Z4130⟩,⟨⟨(R u1 Z817 1),Z5479,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1981 7),Z6817,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2960 121),Z4578⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5063,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1073 u93 93) u117 117),Z6004,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2232,Z7045,Z2232,Z2232⟩,Z3545⟩,⟨⟨(R u7 Z304 7),Z5190,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u28 Z1398 28),Z6420,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7498,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3805⟩,⟨⟨(R u12 Z499 12),(R Z5338 u93 93),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u36 Z1828 36),Z6741,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R (R Z2741 u54 54) u61 61),(R Z4176 u117 117)⟩,⟨⟨Z882,(R (R Z5581 u93 93) u117 117),Z882,Z882⟩,⟨(R u71 Z2019 71),(R Z6838 u88 88),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u63 (R u57 Z3031 57) 63),(R Z4688 u114 114)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5084 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1126 u88 88) u94 94),Z6084,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u12 Z2252 12),Z7146,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3613⟩,⟨⟨(R u71 Z329 71),Z5220,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u62 Z1510 62),(R Z6508 u88 88),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2570,(R Z7567 u88 88),Z2570,Z2570⟩,Z3859⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z5383,(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨Z1885,Z6761,Z1885,Z1885⟩,Z2884,Z4278⟩,⟨⟨Z917,Z5759,Z917,Z917⟩,⟨Z2076,Z6871,Z2076,Z2076⟩,(R (R Z3123 u92 92) u128 128),Z4927⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),(R Z5112 u93 93),(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨Z1195,Z6160,Z1195,Z1195⟩,⟨(R Z2291 u76 76),Z7222,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3672⟩,⟨⟨Z387,(R Z5279 u114 114),Z387,Z387⟩,⟨(R u65 Z1701 65),Z6656,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u115 Z2652 115),(R Z7641 u88 88),(R u115 Z2652 115),(R u115 Z2652 115)⟩,Z3882⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R Z5406 u114 114),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6799,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u57 Z2939 57),Z4362⟩,⟨⟨(R u28 Z975 28),Z5800,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z2157 u46 46),Z6888,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3331,Z4950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5022,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1018 u88 88) u92 92),(R Z5860 u114 114),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2209,Z6954,Z2209,Z2209⟩,Z3489⟩,⟨⟨Z269,(R (R Z5166 u109 109) u114 114),Z269,Z269⟩,⟨(R (R Z1337 u92 92) u94 94),Z6280,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u63 Z2413 63),Z7278,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3760⟩,⟨⟨Z483,(R Z5321 u114 114),Z483,Z483⟩,⟨(R u115 Z1805 115),Z6724,(R u115 Z1805 115),(R u115 Z1805 115)⟩,⟨Z2684,Z7817,Z2684,Z2684⟩,Z4152⟩,⟨⟨(R u65 Z845 65),(R Z5496 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1990 7),Z6824,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2964 121),Z4614⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5067 u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1077,Z6020,Z1077,Z1077⟩,⟨Z2238,Z7049,Z2238,Z2238⟩,Z3551⟩,⟨⟨(R u7 Z313 7),Z5198,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u28 (R u12 Z1408 12) 28),Z6436,(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨(R u80 Z2487 80),Z7508,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3823⟩,⟨⟨Z535,(R Z5367 u114 114),Z535,Z535⟩,⟨(R u36 Z1832 36),Z6745,(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R u126 Z2818 126),Z4192⟩,⟨⟨Z892,Z5714,Z892,Z892⟩,⟨Z2030,Z6859,Z2030,Z2030⟩,(R u121 Z3048 121),Z4724⟩⟩,⟨⟨⟨Z87,Z5092,Z87,Z87⟩,⟨(R u7 Z1132 7),Z6104,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u36 Z2256 36),Z7150,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3647⟩,⟨⟨(R u7 Z335 7),(R Z5228 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u96 (R u95 Z1584 95) 96),(R Z6524 u88 88),(R u96 (R u95 Z1584 95) 96),(R u96 (R u95 Z1584 95) 96)⟩,⟨Z2584,(R Z7587 u88 88),Z2584,Z2584⟩,Z3863⟩,⟨⟨Z603,Z5388,Z603,Z603⟩,⟨Z1897,Z6766,Z1897,Z1897⟩,(R (R Z2904 u54 54) u64 64),(R Z4298 u117 117)⟩,⟨⟨(R Z943 u51 51),Z5772,(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R Z2081 u100 100),Z6875,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u126 Z3204 126),(R Z4933 u117 117)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z5141,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1206 u32 32),Z6184,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2310,Z7234,Z2310,Z2310⟩,Z3710⟩,⟨⟨(R u65 Z418 65),(R (R Z5288 u109 109) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1712,Z6672,Z1712,Z1712⟩,⟨(R u115 Z2658 115),Z7668,(R u115 Z2658 115),(R u115 Z2658 115)⟩,Z4058⟩,⟨⟨(R u80 Z691 80),(R Z5421 u93 93),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1962,Z6803,Z1962,Z1962⟩,(R u57 Z2947 57),(R Z4414 u93 93)⟩,⟨⟨(R u28 Z979 28),(R (R Z5817 u109 109) u114 114),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2164,Z6894,Z2164,Z2164⟩,Z3372,Z4959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5039,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,Z5960,Z1023,Z1023⟩,⟨Z2219,Z6978,Z2219,Z2219⟩,Z3501⟩,⟨⟨Z290,(R Z5172 u114 114),Z290,Z290⟩,⟨(R u28 Z1349 28),Z6356,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2432,Z7286,Z2432,Z2432⟩,Z3776⟩,⟨⟨(R Z487 u76 76),(R Z5329 u93 93),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u36 Z1820 36),Z6728,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u115 Z2697 115),Z7828,(R u115 Z2697 115),(R u115 Z2697 115)⟩,(R Z4160 u109 109)⟩,⟨⟨(R u65 Z853 65),Z5506,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1996 7),Z6828,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u62 (R u57 Z2972 57) 62),(R Z4642 u109 109)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5073,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1088,Z6032,Z1088,Z1088⟩,⟨Z2242,Z7092,Z2242,Z2242⟩,Z3570⟩,⟨⟨(R u7 Z317 7),(R Z5202 u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R u28 Z1416 28) u32 32),(R Z6452 u88 88),(R (R u28 Z1416 28) u32 32),(R (R u28 Z1416 28) u32 32)⟩,⟨(R u80 Z2498 80),(R Z7519 u88 88),(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3828⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z5373,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u36 Z1836 36),Z6751,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R u63 Z2833 63),(R Z4232 u114 114)⟩,⟨⟨Z904,(R Z5730 u109 109),Z904,Z904⟩,⟨(R u36 Z2047 36),Z6863,(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3071,Z4911⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5098 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1145 7),Z6124,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u36 (R u12 Z2260 12) 36),Z7168,(R u36 (R u12 Z2260 12) 36),(R u36 (R u12 Z2260 12) 36)⟩,Z3654⟩,⟨⟨(R u7 Z341 7),(R Z5233 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u1 Z1666 1),Z6612,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u115 Z2642 115),Z7609,(R u115 Z2642 115),(R u115 Z2642 115)⟩,Z3874⟩,⟨⟨Z621,(R Z5394 u109 109),Z621,Z621⟩,⟨(R (R Z1921 u109 109) u117 117),Z6773,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,Z2916,Z4306⟩,⟨⟨(R u115 Z952 115),(R Z5784 u117 117),(R u115 Z952 115),(R u115 Z952 115)⟩,⟨(R u57 Z2089 57),Z6879,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z4938 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5146,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1265 121),Z6212,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u126 Z2388 126),(R Z7244 u88 88),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3716⟩,⟨⟨(R u65 Z427 65),Z5296,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1729,Z6696,Z1729,Z1729⟩,⟨(R u115 Z2662 115),(R Z7708 u88 88),(R u115 Z2662 115),(R u115 Z2662 115)⟩,Z4096⟩,⟨⟨(R u7 Z720 7),(R Z5429 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1969,(R Z6807 u88 88),Z1969,Z1969⟩,(R u121 Z2952 121),(R Z4530 u114 114)⟩,⟨⟨Z983,(R (R Z5825 u109 109) u114 114),Z983,Z983⟩,⟨Z2175,Z6898,Z2175,Z2175⟩,Z3385,(R Z4972 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z5005,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z989,(R (R Z5839 u114 114) u117 117),Z989,Z989⟩,⟨Z2186,(R Z6906 u88 88),Z2186,Z2186⟩,Z3427⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5153 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1288,Z6244,Z1288,Z1288⟩,⟨Z2401,Z7267,Z2401,Z2401⟩,Z3735⟩,⟨⟨(R u12 Z452 12),Z5310,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6714,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2677,Z7799,Z2677,Z2677⟩,Z4124⟩,⟨⟨(R u80 (R (R Z806 u76 76) u79 79) 80),Z5466,(R u80 (R (R Z806 u76 76) u79 79) 80),(R u80 (R (R Z806 u76 76) u79 79) 80)⟩,⟨Z1975,Z6814,Z1975,Z1975⟩,(R u121 Z2957 121),Z4548⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5057,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1046,Z5984,Z1046,Z1046⟩,⟨Z2225,Z7026,Z2225,Z2225⟩,Z3521⟩,⟨⟨Z296,(R Z5181 u114 114),Z296,Z296⟩,⟨(R u95 Z1386 95),Z6400,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),(R Z7490 u88 88),(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,Z3800⟩,⟨⟨Z493,(R (R Z5334 u93 93) u114 114),Z493,Z493⟩,⟨(R u36 Z1825 36),Z6736,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2735,Z7844,Z2735,Z2735⟩,(R Z4173 u117 117)⟩,⟨⟨Z875,(R Z5570 u93 93),Z875,Z875⟩,⟨(R u71 Z2013 71),(R Z6835 u88 88),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3021 57),(R Z4682 u114 114)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5080 u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1121,Z6056,Z1121,Z1121⟩,⟨Z2248,(R Z7124 u88 88),Z2248,Z2248⟩,Z3591⟩,⟨⟨(R u71 Z325 71),(R Z5214 u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1472 u61 61),Z6484,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u57 Z2516 57),Z7547,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3835⟩,⟨⟨(R u12 Z555 12),Z5379,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u36 Z1844 36),Z6758,(R u36 Z1844 36),(R u36 Z1844 36)⟩,(R u115 Z2858 115),(R Z4260 u93 93)⟩,⟨⟨(R Z914 u114 114),Z5750,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z2070,Z6868,Z2070,Z2070⟩,(R (R Z3119 u92 92) u128 128),Z4919⟩⟩,⟨⟨⟨Z141,(R Z5108 u93 93),Z141,Z141⟩,⟨(R u95 (R u71 Z1172 71) 95),Z6152,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2274,(R Z7204 u88 88),Z2274,Z2274⟩,Z3666⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z5275,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u65 Z1695 65),Z6644,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u115 Z2647 115),Z7624,(R u115 Z2647 115),(R u115 Z2647 115)⟩,Z3879⟩,⟨⟨Z652,Z5401,Z652,Z652⟩,⟨Z1928,Z6794,Z1928,Z1928⟩,(R (R Z2930 u88 88) u128 128),(R Z4346 u114 114)⟩,⟨⟨(R u28 Z972 28),(R Z5794 u109 109),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u121 Z2123 121),Z6884,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3320,(R Z4946 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5015 u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1006,Z5850,Z1006,Z1006⟩,⟨Z2194,Z6913,Z2194,Z2194⟩,Z3456⟩,⟨⟨Z265,(R Z5159 u114 114),Z265,Z265⟩,⟨Z1313,Z6268,Z1313,Z1313⟩,⟨(R u63 Z2407 63),Z7273,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3756⟩,⟨⟨Z472,Z5318,Z472,Z472⟩,⟨Z1765,Z6719,Z1765,Z1765⟩,⟨Z2681,Z7810,Z2681,Z2681⟩,(R Z4136 u93 93)⟩,⟨⟨(R u1 Z823 1),(R (R Z5484 u109 109) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1984 7),(R Z6818 u88 88),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2961 121),Z4584⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5064,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z6008,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2233,Z7046,Z2233,Z2233⟩,Z3546⟩,⟨⟨(R u7 Z306 7),Z5193,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u28 (R u12 Z1402 12) 28),Z6424,(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z7499,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3806⟩,⟨⟨(R u12 Z500 12),Z5363,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u36 Z1829 36),Z6742,(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R (R Z2744 u54 54) u61 61),Z4180⟩,⟨⟨Z885,(R (R Z5582 u93 93) u117 117),Z885,Z885⟩,⟨(R u71 Z2021 71),Z6856,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3034 57),(R Z4709 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5085,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1127 u94 94),Z6092,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u36 Z2253 36),Z7147,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3620⟩,⟨⟨(R u71 Z332 71),(R Z5225 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u62 Z1518 62),(R Z6512 u88 88),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2576,(R Z7582 u88 88),Z2576,Z2576⟩,Z3860⟩,⟨⟨(R u28 (R u12 Z566 12) 28),(R Z5384 u114 114),(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨Z1893,Z6762,Z1893,Z1893⟩,Z2885,Z4286⟩,⟨⟨Z938,(R Z5768 u114 114),Z938,Z938⟩,⟨(R Z2077 u100 100),Z6872,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R Z4929 u109 109)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z5113 u93 93),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1198,Z6168,Z1198,Z1198⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z7227 u88 88),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3696⟩,⟨⟨(R u1 Z392 1),(R Z5281 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1703 65),Z6660,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u115 Z2655 115),Z7660,(R u115 Z2655 115),(R u115 Z2655 115)⟩,Z3883⟩,⟨⟨(R u80 Z679 80),(R Z5412 u117 117),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1951,Z6800,Z1951,Z1951⟩,(R u57 Z2940 57),Z4364⟩,⟨⟨Z976,(R Z5804 u114 114),Z976,Z976⟩,⟨(R Z2159 u46 46),Z6889,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3335,(R Z4952 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5027,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1020 u92 92),(R Z5869 u117 117),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2212,Z6955,Z2212,Z2212⟩,Z3491⟩,⟨⟨Z270,(R (R Z5168 u109 109) u117 117),Z270,Z270⟩,⟨(R Z1339 u94 94),Z6284,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u63 Z2415 63),Z7283,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3762⟩,⟨⟨Z484,(R Z5323 u117 117),Z484,Z484⟩,⟨(R u115 Z1808 115),Z6725,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u36 Z2685 36),Z7823,(R u36 Z2685 36),(R u36 Z2685 36)⟩,Z4154⟩,⟨⟨(R u65 Z847 65),(R Z5497 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1992 7),Z6825,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 (R u57 Z2966 57) 62),Z4616⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5069 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1079,Z6024,Z1079,Z1079⟩,⟨Z2239,Z7052,Z2239,Z2239⟩,Z3563⟩,⟨⟨(R u7 Z314 7),Z5199,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u28 Z1409 28),Z6440,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u80 Z2489 80),Z7510,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3825⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z5369 u117 117),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u36 Z1833 36),Z6746,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R (R Z2821 u114 114) u117 117),(R Z4200 u93 93)⟩,⟨⟨Z895,Z5715,Z895,Z895⟩,⟨(R u36 Z2041 36),Z6860,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u121 (R u115 Z3058 115) 121),Z4904⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5093,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1135 7),Z6108,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u36 (R u12 Z2257 12) 36),Z7153,(R u36 (R u12 Z2257 12) 36),(R u36 (R u12 Z2257 12) 36)⟩,Z3649⟩,⟨⟨(R u7 Z337 7),(R (R Z5229 u93 93) u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R u95 (R (R Z1605 u79 79) u93 93) 95) u127 127),(R Z6528 u88 88),(R (R u95 (R (R Z1605 u79 79) u93 93) 95) u127 127),(R (R u95 (R (R Z1605 u79 79) u93 93) 95) u127 127)⟩,⟨(R Z2585 u54 54),Z7605,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3866⟩,⟨⟨Z609,(R Z5390 u109 109),Z609,Z609⟩,⟨Z1898,Z6767,Z1898,Z1898⟩,Z2905,(R Z4299 u117 117)⟩,⟨⟨Z945,(R Z5776 u114 114),Z945,Z945⟩,⟨(R Z2082 u100 100),Z6876,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u126 Z3207 126),Z4934⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z5142 u114 114),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1207 u32 32),Z6188,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7236,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3712⟩,⟨⟨(R u65 Z421 65),(R Z5290 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u36 Z1723 36),Z6680,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u115 Z2659 115),Z7686,(R u115 Z2659 115),(R u115 Z2659 115)⟩,Z4060⟩,⟨⟨(R u80 Z693 80),(R Z5424 u93 93),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1963,Z6804,Z1963,Z1963⟩,(R (R u57 Z2948 57) u61 61),(R Z4416 u93 93)⟩,⟨⟨Z980,(R (R Z5819 u109 109) u117 117),Z980,Z980⟩,⟨Z2166,Z6895,Z2166,Z2166⟩,Z3373,Z4964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5040,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1032,Z5964,Z1032,Z1032⟩,⟨Z2220,Z6980,Z2220,Z2220⟩,Z3505⟩,⟨⟨Z291,(R Z5174 u117 117),Z291,Z291⟩,⟨(R u95 Z1378 95),(R Z6360 u88 88),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R (R Z2449 u79 79) u109 109),Z7287,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3778⟩,⟨⟨(R Z488 u76 76),(R Z5330 u93 93),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u36 Z1821 36),Z6731,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u115 Z2699 115),Z7834,(R u115 Z2699 115),(R u115 Z2699 115)⟩,Z4162⟩,⟨⟨(R u65 Z854 65),(R Z5540 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1997 7),(R Z6831 u88 88),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4644 u109 109)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5074 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1098 u54 54),Z6036,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u36 Z2244 36),Z7103,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3581⟩,⟨⟨(R u71 Z318 71),(R Z5204 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1455,Z6468,Z1455,Z1455⟩,⟨(R Z2501 u128 128),(R Z7520 u88 88),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3829⟩,⟨⟨(R u12 Z548 12),(R Z5374 u109 109),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u36 Z1837 36),Z6752,(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R u63 Z2834 63),(R Z4240 u117 117)⟩,⟨⟨Z907,(R Z5732 u114 114),Z907,Z907⟩,⟨Z2054,Z6864,Z2054,Z2054⟩,(R u28 Z3091 28),(R Z4913 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5099,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1148 7),(R Z6128 u88 88),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u12 Z2261 12),Z7169,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3656⟩,⟨⟨(R u7 Z344 7),Z5261,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u1 Z1672 1),Z6620,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u115 Z2643 115),Z7613,(R u115 Z2643 115),(R u115 Z2643 115)⟩,Z3875⟩,⟨⟨Z625,(R Z5395 u109 109),Z625,Z625⟩,⟨(R (R Z1922 u109 109) u117 117),Z6775,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,(R Z2925 u128 128),Z4308⟩,⟨⟨(R u115 Z958 115),Z5786,(R u115 Z958 115),(R u115 Z958 115)⟩,⟨(R u57 Z2095 57),Z6880,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z4941⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5148,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1270 121),Z6216,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2390 126),(R Z7246 u88 88),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3718⟩,⟨⟨(R u65 Z428 65),(R (R Z5299 u114 114) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1743,Z6700,Z1743,Z1743⟩,⟨(R u115 Z2663 115),(R Z7713 u88 88),(R u115 Z2663 115),(R u115 Z2663 115)⟩,Z4114⟩,⟨⟨(R u7 Z723 7),Z5454,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1971,Z6810,Z1971,Z1971⟩,(R u121 Z2953 121),(R Z4532 u114 114)⟩,⟨⟨(R u28 Z984 28),(R (R Z5826 u109 109) u114 114),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2177,Z6899,Z2177,Z2177⟩,Z3388,(R (R Z4973 u93 93) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5010,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u28 Z990 28),(R Z5841 u114 114),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2187,Z6909,Z2187,Z2187⟩,Z3441⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5154,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z1299 28),Z6248,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2402,Z7268,Z2402,Z2402⟩,Z3738⟩,⟨⟨(R u12 Z453 12),(R Z5313 u93 93),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6715,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u36 Z2678 36),Z7801,(R u36 Z2678 36),(R u36 Z2678 36)⟩,Z4126⟩,⟨⟨Z811,Z5470,Z811,Z811⟩,⟨Z1976,Z6815,Z1976,Z1976⟩,(R u121 Z2958 121),Z4562⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5058,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1049,(R Z5988 u88 88),Z1049,Z1049⟩,⟨Z2228,Z7030,Z2228,Z2228⟩,Z3531⟩,⟨⟨Z297,(R Z5187 u117 117),Z297,Z297⟩,⟨(R Z1391 u92 92),Z6404,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2454,Z7495,Z2454,Z2454⟩,Z3801⟩,⟨⟨(R u12 Z496 12),(R (R Z5336 u93 93) u117 117),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u36 Z1826 36),(R Z6737 u88 88),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2738,Z7847,Z2738,Z2738⟩,(R Z4174 u117 117)⟩,⟨⟨Z877,(R (R Z5574 u93 93) u114 114),Z877,Z877⟩,⟨(R u71 Z2016 71),(R Z6836 u88 88),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3022 57),(R Z4684 u114 114)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5081,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z6060 u88 88),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u12 Z2249 12),(R Z7127 u88 88),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3593⟩,⟨⟨(R u71 Z326 71),(R Z5216 u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u62 Z1507 62),Z6488,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u121 (R u115 Z2547 115) 121),Z7562,(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩,Z3854⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z5380,(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨Z1871,Z6759,Z1871,Z1871⟩,(R (R Z2875 u117 117) u127 127),Z4274⟩,⟨⟨(R Z915 u114 114),Z5754,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z2071,Z6869,Z2071,Z2071⟩,(R (R Z3120 u92 92) u128 128),Z4921⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),(R (R Z5109 u93 93) u114 114),(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,⟨(R u71 Z1174 71),Z6154,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2280,Z7213,Z2280,Z2280⟩,Z3668⟩,⟨⟨(R u71 Z367 71),(R Z5277 u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u65 Z1698 65),Z6648,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u115 Z2649 115),Z7628,(R u115 Z2649 115),(R u115 Z2649 115)⟩,Z3880⟩,⟨⟨Z657,(R (R Z5404 u114 114) u117 117),Z657,Z657⟩,⟨Z1931,(R Z6795 u88 88),Z1931,Z1931⟩,(R u57 Z2933 57),(R Z4354 u117 117)⟩,⟨⟨Z973,(R Z5796 u114 114),Z973,Z973⟩,⟨(R u121 Z2125 121),Z6885,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3322,(R Z4948 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5018,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1012,(R (R Z5857 u114 114) u117 117),Z1012,Z1012⟩,⟨Z2198,Z6915,Z2198,Z2198⟩,Z3458⟩,⟨⟨Z267,Z5162,Z267,Z267⟩,⟨Z1322,Z6272,Z1322,Z1322⟩,⟨(R u63 Z2409 63),Z7274,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3758⟩,⟨⟨Z473,(R Z5319 u109 109),Z473,Z473⟩,⟨(R Z1791 u51 51),(R Z6720 u88 88),(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R u36 Z2682 36),Z7813,(R u36 Z2682 36),(R u36 Z2682 36)⟩,Z4148⟩,⟨⟨(R u65 Z840 65),(R Z5486 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1986 7),Z6821,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2962 121),(R Z4590 u109 109)⟩⟩,⟨⟨⟨Z35,(R Z5065 u109 109),Z35,Z35⟩,⟨(R (R Z1075 u93 93) u117 117),Z6012,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2236,Z7047,Z2236,Z2236⟩,Z3547⟩,⟨⟨(R u7 Z308 7),(R Z5194 u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u28 Z1403 28),Z6428,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z7500,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3818⟩,⟨⟨(R u12 Z503 12),Z5364,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u36 Z1830 36),Z6743,(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R u126 Z2812 126),Z4182⟩,⟨⟨Z887,(R Z5584 u93 93),Z887,Z887⟩,⟨(R u71 Z2022 71),Z6857,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 (R u115 Z3046 115) 121),(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5086,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1128 u88 88) u94 94),Z6096,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2254,Z7148,Z2254,Z2254⟩,Z3644⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z5226 u93 93),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u62 Z1519 62),(R Z6516 u88 88),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2581 u54 54),(R Z7584 u88 88),(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3861⟩,⟨⟨Z599,(R Z5386 u117 117),Z599,Z599⟩,⟨Z1894,Z6763,Z1894,Z1894⟩,Z2888,(R Z4292 u114 114)⟩,⟨⟨(R Z940 u51 51),(R Z5770 u117 117),(R Z940 u51 51),(R Z940 u51 51)⟩,⟨(R Z2078 u100 100),Z6873,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u126 Z3197 126),Z4930⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z5138,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1203 u32 32),Z6172,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2293 u76 76) u100 100),Z7230,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3707⟩,⟨⟨(R u1 Z398 1),Z5283,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1704 65),Z6664,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u115 Z2656 115),Z7662,(R u115 Z2656 115),(R u115 Z2656 115)⟩,Z3884⟩,⟨⟨(R u80 Z680 80),(R Z5413 u117 117),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1953,Z6801,Z1953,Z1953⟩,(R u57 Z2945 57),(R (R Z4400 u93 93) u114 114)⟩,⟨⟨Z977,(R Z5805 u114 114),Z977,Z977⟩,⟨(R Z2161 u46 46),(R Z6890 u88 88),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3337,Z4955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5036 u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1021 u88 88) u92 92),Z5950,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2216,Z6957,Z2216,Z2216⟩,Z3498⟩,⟨⟨Z287,(R Z5169 u109 109),Z287,Z287⟩,⟨(R (R Z1340 u92 92) u94 94),Z6292,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u63 Z2417 63),Z7284,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3763⟩,⟨⟨Z485,Z5324,Z485,Z485⟩,⟨(R Z1813 u100 100),Z6726,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u36 Z2686 36),Z7825,(R u36 Z2686 36),(R u36 Z2686 36)⟩,Z4156⟩,⟨⟨(R u65 Z849 65),(R Z5503 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1993 7),Z6826,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4633 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5070,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1081,Z6028,Z1081,Z1081⟩,⟨Z2240,(R Z7084 u88 88),Z2240,Z2240⟩,Z3566⟩,⟨⟨(R u7 Z315 7),(R Z5200 u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u28 (R u12 Z1410 12) 28),Z6444,(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨(R u80 Z2493 80),(R Z7517 u88 88),(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3826⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z5370,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u36 Z1834 36),Z6748,(R u36 Z1834 36),(R u36 Z1834 36)⟩,Z2825,(R Z4221 u109 109)⟩,⟨⟨Z901,(R Z5717 u109 109),Z901,Z901⟩,⟨(R u36 Z2042 36),Z6861,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u121 (R u115 Z3059 115) 121),Z4905⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5095,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1139 7),Z6116,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u12 Z2258 12),Z7158,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3651⟩,⟨⟨(R u7 Z338 7),(R (R Z5231 u93 93) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1659,(R Z6532 u88 88),Z1659,Z1659⟩,⟨(R Z2586 u54 54),Z7607,(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3868⟩,⟨⟨Z615,(R (R Z5391 u109 109) u114 114),Z615,Z615⟩,⟨(R Z1919 u109 109),(R Z6768 u88 88),(R Z1919 u109 109),(R Z1919 u109 109)⟩,Z2907,(R Z4300 u117 117)⟩,⟨⟨(R u115 Z947 115),(R Z5777 u114 114),(R u115 Z947 115),(R u115 Z947 115)⟩,⟨Z2083,Z6877,Z2083,Z2083⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128),Z4935⟩⟩,⟨⟨⟨Z194,(R Z5144 u117 117),Z194,Z194⟩,⟨(R u57 Z1242 57),(R Z6192 u88 88),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7240 u88 88),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3713⟩,⟨⟨(R u65 Z422 65),(R Z5292 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u36 Z1724 36),Z6684,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u115 Z2660 115),(R Z7705 u88 88),(R u115 Z2660 115),(R u115 Z2660 115)⟩,Z4082⟩,⟨⟨(R Z703 u94 94),(R (R Z5425 u93 93) u114 114),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1965,Z6805,Z1965,Z1965⟩,(R u121 Z2949 121),Z4514⟩,⟨⟨(R u28 Z981 28),(R Z5820 u109 109),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2171,Z6896,Z2171,Z2171⟩,Z3382,(R Z4968 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5045 u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1038,Z5968,Z1038,Z1038⟩,⟨Z2222,(R Z6988 u88 88),Z2222,Z2222⟩,Z3506⟩,⟨⟨Z293,Z5175,Z293,Z293⟩,⟨(R u95 Z1379 95),Z6376,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z7288,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3780⟩,⟨⟨(R Z489 u76 76),(R Z5331 u93 93),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u36 Z1822 36),Z6732,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u115 Z2701 115),Z7836,(R u115 Z2701 115),(R u115 Z2701 115)⟩,Z4164⟩,⟨⟨(R u65 Z856 65),(R Z5548 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2007 71),(R Z6832 u88 88),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4650 u114 114)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5077,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1101 u54 54),Z6040,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2245,(R Z7107 u88 88),Z2245,Z2245⟩,Z3582⟩,⟨⟨(R u71 Z319 71),Z5205,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1464,Z6472,Z1464,Z1464⟩,⟨Z2507,Z7539,Z2507,Z2507⟩,Z3830⟩,⟨⟨(R u28 (R u12 Z549 12) 28),Z5375,(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R u36 Z1838 36),(R Z6753 u88 88),(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R u63 Z2839 63),Z4244⟩,⟨⟨Z911,Z5736,Z911,Z911⟩,⟨Z2058,Z6865,Z2058,Z2058⟩,(R Z3092 u64 64),Z4914⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5100,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1167 71),Z6138,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u36 (R u12 Z2262 12) 36),Z7176,(R u36 (R u12 Z2262 12) 36),(R u36 (R u12 Z2262 12) 36)⟩,Z3658⟩,⟨⟨(R u71 Z361 71),(R Z5262 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u65 Z1689 65),Z6632,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u115 Z2644 115),Z7614,(R u115 Z2644 115),(R u115 Z2644 115)⟩,Z3876⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),(R Z5397 u114 114),(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6776,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,(R (R Z2926 u88 88) u128 128),Z4330⟩,⟨⟨Z964,(R (R Z5790 u109 109) u114 114),Z964,Z964⟩,⟨(R u121 Z2112 121),Z6881,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z4942⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5149 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1271 121),Z6224,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2391 126),(R Z7247 u88 88),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3719⟩,⟨⟨(R u65 Z430 65),(R Z5300 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1756,Z6704,Z1756,Z1756⟩,⟨(R u115 Z2664 115),(R Z7728 u88 88),(R u115 Z2664 115),(R u115 Z2664 115)⟩,Z4116⟩,⟨⟨(R u96 (R u80 Z798 80) 96),(R Z5458 u114 114),(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,⟨Z1972,Z6811,Z1972,Z1972⟩,(R u121 Z2954 121),(R Z4540 u117 117)⟩,⟨⟨Z986,(R (R Z5832 u109 109) u117 117),Z986,Z986⟩,⟨Z2180,Z6900,Z2180,Z2180⟩,Z3390,(R (R Z4975 u93 93) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5012,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z999,(R Z5847 u117 117),Z999,Z999⟩,⟨Z2188,Z6911,Z2188,Z2188⟩,Z3443⟩,⟨⟨Z247,Z5155,Z247,Z247⟩,⟨(R u28 Z1300 28),(R Z6252 u88 88),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u63 Z2404 63),Z7269,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3739⟩,⟨⟨(R u12 Z456 12),Z5316,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R Z1763 u114 114),Z6717,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2679,Z7806,Z2679,Z2679⟩,Z4128⟩,⟨⟨(R u1 Z814 1),Z5471,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1977,Z6816,Z1977,Z1977⟩,(R u121 Z2959 121),(R Z4566 u114 114)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5059 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1072 u117 117),Z6000,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2230,Z7041,Z2230,Z2230⟩,Z3534⟩,⟨⟨(R u7 Z302 7),(R Z5188 u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u28 (R u12 Z1397 12) 28),(R Z6408 u88 88),(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨Z2459,Z7497,Z2459,Z2459⟩,Z3803⟩,⟨⟨(R u12 Z497 12),(R Z5337 u93 93),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u36 Z1827 36),Z6740,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7849,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4175 u117 117)⟩,⟨⟨Z879,(R (R Z5575 u93 93) u114 114),Z879,Z879⟩,⟨(R u71 Z2018 71),(R Z6837 u88 88),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u63 (R u57 Z3030 57) 63),(R Z4686 u114 114)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5082 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1124 u88 88) u94 94),Z6080,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u36 (R u12 Z2251 12) 36),Z7145,(R u36 (R u12 Z2251 12) 36),(R u36 (R u12 Z2251 12) 36)⟩,Z3595⟩,⟨⟨(R u71 Z328 71),(R Z5218 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u62 Z1509 62),Z6492,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u121 (R u115 Z2548 115) 121),Z7565,(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩,Z3858⟩,⟨⟨(R u28 (R u12 Z560 12) 28),(R Z5382 u109 109),(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨Z1879,Z6760,Z1879,Z1879⟩,Z2878,Z4276⟩,⟨⟨(R Z916 u114 114),(R Z5757 u117 117),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z2072,Z6870,Z2072,Z2072⟩,(R Z3121 u92 92),(R Z4923 u93 93)⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),(R (R Z5111 u93 93) u117 117),(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z6156,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R (R Z2290 u76 76) u100 100),Z7219,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3670⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z5278,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u65 Z1700 65),Z6652,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u115 Z2651 115),(R Z7639 u88 88),(R u115 Z2651 115),(R u115 Z2651 115)⟩,Z3881⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R Z5405 u114 114),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨Z1937,Z6798,Z1937,Z1937⟩,(R u57 Z2935 57),Z4358⟩,⟨⟨Z974,Z5799,Z974,Z974⟩,⟨Z2145,Z6887,Z2145,Z2145⟩,Z3326,Z4949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5019,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1017 u88 88) u92 92),(R (R Z5858 u114 114) u117 117),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2207,Z6920,Z2207,Z2207⟩,Z3488⟩,⟨⟨Z268,Z5163,Z268,Z268⟩,⟨(R (R Z1336 u92 92) u94 94),Z6276,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u63 Z2411 63),Z7275,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3759⟩,⟨⟨Z476,Z5320,Z476,Z476⟩,⟨(R u115 Z1803 115),Z6723,(R u115 Z1803 115),(R u115 Z1803 115)⟩,⟨(R u36 Z2683 36),Z7814,(R u36 Z2683 36),(R u36 Z2683 36)⟩,Z4150⟩,⟨⟨(R u65 Z843 65),Z5492,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1987 7),Z6823,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2963 121),Z4610⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5066,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1076,Z6016,Z1076,Z1076⟩,⟨Z2237,Z7048,Z2237,Z2237⟩,Z3550⟩,⟨⟨(R u7 Z311 7),Z5197,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u28 (R u12 Z1404 12) 28),Z6432,(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨Z2485,Z7507,Z2485,Z2485⟩,Z3821⟩,⟨⟨Z519,Z5366,Z519,Z519⟩,⟨(R u36 Z1831 36),Z6744,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u126 Z2813 126),Z4184⟩,⟨⟨Z891,Z5710,Z891,Z891⟩,⟨(R u71 Z2023 71),Z6858,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3047 121),Z4722⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5091,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1129,Z6100,Z1129,Z1129⟩,⟨(R u12 Z2255 12),Z7149,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3645⟩,⟨⟨Z334,(R (R Z5227 u93 93) u109 109),Z334,Z334⟩,⟨(R u62 Z1520 62),(R Z6520 u88 88),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2582 u54 54),(R Z7586 u88 88),(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3862⟩,⟨⟨Z602,Z5387,Z602,Z602⟩,⟨Z1895,Z6765,Z1895,Z1895⟩,(R (R Z2899 u54 54) u64 64),(R Z4297 u117 117)⟩,⟨⟨(R Z942 u51 51),Z5771,(R Z942 u51 51),(R Z942 u51 51)⟩,⟨(R Z2079 u100 100),Z6874,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u126 Z3198 126),(R Z4931 u114 114)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z5139,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1205,Z6180,Z1205,Z1205⟩,⟨(R (R Z2294 u76 76) u100 100),Z7233,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3708⟩,⟨⟨(R u65 Z415 65),(R (R Z5286 u109 109) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1706,Z6668,Z1706,Z1706⟩,⟨(R u115 Z2657 115),Z7665,(R u115 Z2657 115),(R u115 Z2657 115)⟩,Z3885⟩,⟨⟨(R u80 Z689 80),Z5415,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1954,Z6802,Z1954,Z1954⟩,(R u57 Z2946 57),(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R u28 Z978 28),Z5814,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z2162 u46 46),Z6893,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3341,Z4956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5038 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1022 u88 88) u92 92),Z5956,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2217,Z6976,Z2217,Z2217⟩,Z3500⟩,⟨⟨Z289,(R Z5170 u109 109),Z289,Z289⟩,⟨Z1341,Z6352,Z1341,Z1341⟩,⟨Z2423,Z7285,Z2423,Z2423⟩,Z3775⟩,⟨⟨Z486,Z5325,Z486,Z486⟩,⟨(R u36 Z1819 36),Z6727,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2688 u51 51),Z7827,(R Z2688 u51 51),(R Z2688 u51 51)⟩,(R Z4158 u109 109)⟩,⟨⟨(R u65 Z851 65),(R Z5504 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1995 7),Z6827,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4636 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5071,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1082,Z6030,Z1082,Z1082⟩,⟨Z2241,Z7091,Z2241,Z2241⟩,Z3568⟩,⟨⟨(R u7 Z316 7),Z5201,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u28 (R u12 Z1414 12) 28),Z6448,(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨(R u80 Z2495 80),(R Z7518 u88 88),(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3827⟩,⟨⟨(R Z543 u76 76),Z5371,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u36 Z1835 36),Z6750,(R u36 Z1835 36),(R u36 Z1835 36)⟩,(R u63 Z2827 63),(R Z4222 u109 109)⟩,⟨⟨Z902,Z5723,Z902,Z902⟩,⟨Z2044,Z6862,Z2044,Z2044⟩,(R u121 Z3060 121),(R Z4907 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5096 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1141 7),Z6120,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u36 Z2259 36),Z7163,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3653⟩,⟨⟨(R u7 Z340 7),(R Z5232 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u1 Z1663 1),Z6604,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u115 Z2640 115),Z7608,(R u115 Z2640 115),(R u115 Z2640 115)⟩,Z3873⟩,⟨⟨Z620,(R (R Z5393 u109 109) u117 117),Z620,Z620⟩,⟨(R Z1920 u117 117),Z6772,(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z2910,Z4304⟩,⟨⟨(R u115 Z950 115),(R Z5783 u117 117),(R u115 Z950 115),(R u115 Z950 115)⟩,⟨(R u57 Z2086 57),Z6878,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4937⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5145,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1248 57),Z6208,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2386 126),(R Z7242 u88 88),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3715⟩,⟨⟨(R u65 Z424 65),Z5295,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u36 Z1726 36),Z6688,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u115 Z2661 115),(R Z7707 u88 88),(R u115 Z2661 115),(R u115 Z2661 115)⟩,Z4084⟩,⟨⟨(R u7 Z716 7),(R (R Z5427 u93 93) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1968,Z6806,Z1968,Z1968⟩,(R u121 Z2950 121),Z4516⟩,⟨⟨Z982,(R Z5821 u109 109),Z982,Z982⟩,⟨Z2173,Z6897,Z2173,Z2173⟩,Z3384,(R Z4969 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5052 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1041,Z5976,Z1041,Z1041⟩,⟨Z2223,(R Z6990 u88 88),Z2223,Z2223⟩,Z3517⟩,⟨⟨Z294,Z5176,Z294,Z294⟩,⟨Z1381,Z6380,Z1381,Z1381⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R Z7350 u88 88),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,Z3782⟩,⟨⟨(R Z490 u76 76),(R (R Z5332 u93 93) u109 109),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u36 Z1823 36),Z6734,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2710,Z7841,Z2710,Z2710⟩,(R Z4166 u114 114)⟩,⟨⟨Z859,(R Z5549 u93 93),Z859,Z859⟩,⟨(R u71 Z2010 71),(R Z6833 u88 88),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 (R u121 Z2998 121) 126),Z4666⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5078,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1108,Z6048,Z1108,Z1108⟩,⟨(R u12 Z2246 12),Z7114,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3583⟩,⟨⟨(R u71 Z321 71),Z5206,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1469 u31 31) u61 61),Z6476,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u57 Z2512 57),Z7541,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3831⟩,⟨⟨(R u12 Z550 12),(R Z5376 u114 114),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u36 Z1839 36),Z6756,(R u36 Z1839 36),(R u36 Z1839 36)⟩,(R Z2848 u51 51),Z4248⟩,⟨⟨(R Z912 u114 114),(R Z5740 u114 114),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z2059,Z6866,Z2059,Z2059⟩,Z3105,(R Z4915 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5105 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z6140,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2269,Z7180,Z2269,Z2269⟩,Z3663⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z5266,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u65 Z1692 65),Z6636,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u115 Z2645 115),Z7615,(R u115 Z2645 115),(R u115 Z2645 115)⟩,Z3877⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5399 u117 117),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1924,Z6778,Z1924,Z1924⟩,(R (R Z2928 u88 88) u128 128),Z4334⟩,⟨⟨Z970,(R (R Z5792 u109 109) u117 117),Z970,Z970⟩,⟨(R u121 Z2117 121),Z6882,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3318,Z4943⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5150,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1276 121),Z6232,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2393 126),Z7265,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3722⟩,⟨⟨Z436,(R Z5301 u114 114),Z436,Z436⟩,⟨(R (R Z1759 u100 100) u114 114),Z6708,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u115 Z2665 115),(R Z7731 u88 88),(R u115 Z2665 115),(R u115 Z2665 115)⟩,Z4121⟩,⟨⟨(R u96 (R u80 Z800 80) 96),(R Z5460 u117 117),(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,⟨Z1973,Z6812,Z1973,Z1973⟩,(R u121 Z2955 121),Z4544⟩,⟨⟨(R u28 Z987 28),(R (R Z5833 u109 109) u117 117),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2183,Z6903,Z2183,Z2183⟩,Z3422,(R Z4976 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25073 ok25073)
