import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s26120 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8412490002516081475612) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 16644784248) (lf 11476967587) (lf 11476967587)) (node (lf 130306155323589) (lf 7305604284502109274124) (lf 130306155323589) (lf 130306155323589)) (node (lf 135255903944894) (lf 1044936280431722544) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 1663115) (lf 981890283426283564) (lf 1663115) (lf 1663115)) (node (lf 1351104630041640972) (lf 118758396592166) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16644833497) (lf 6494001592850987663380) (lf 16644833497) (lf 16644833497)) (node (lf 3522861) (lf 999917878491463768) (lf 3522861) (lf 3522861))) (node (node (lf 12013756563) (lf 119859652853814) (lf 12013756563) (lf 12013756563)) (node (lf 16711688377) (lf 7453151213295266594824) (lf 16711688377) (lf 16711688377)) (node (lf 195720049893444) (lf 972878684648833046) (lf 195720049893444) (lf 195720049893444)) (lf 3539313)) (node (node (lf 121506572230805) (lf 136352327729216) (lf 121506572230805) (lf 121506572230805)) (node (lf 42336097181763) (lf 7231916385199915925512) (lf 42336097181763) (lf 42336097181763)) (node (lf 16040911055) (lf 6494001601647080685604) (lf 16040911055) (lf 16040911055)) (lf 1105974))) (node (node (node (lf 1335435) (lf 102265051070492) (lf 1335435) (lf 1335435)) (node (lf 94569074278532) (lf 96766150443016) (lf 94569074278532) (lf 94569074278532)) (node (lf 6375989319) (lf 936839991353720844) (lf 6375989319) (lf 6375989319)) (node (lf 3227913) (lf 891820490707484740) (lf 3227913) (lf 3227913))) (node (node (lf 253969) (lf 1116987273641639980) (lf 253969) (lf 253969)) (node (lf 8707655931444491223180) (lf 1704120) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15101305037) (lf 7305766418486741418004) (lf 15101305037) (lf 15101305037)) (lf 3547567)) (node (node (lf 12416376969) (lf 125351037157430) (lf 12416376969) (lf 12416376969)) (node (lf 12685107357) (lf 8191029983444245594120) (lf 12685107357) (lf 12685107357)) (node (lf 61029942616103) (lf 7231844337501482516506) (lf 61029942616103) (lf 61029942616103)) (lf 9060401163)) (node (node (lf 2214846487) (lf 1117015860944044104) (lf 2214846487) (lf 2214846487)) (node (lf 56630151028807) (lf 7453340364479616499720) (lf 56630151028807) (lf 56630151028807)) (node (lf 1859795) (lf 1044936279626416164) (lf 1859795) (lf 1859795)) (lf 12885426183))) (node (node (node (lf 9463472261) (lf 1026906483659014172) (lf 9463472261) (lf 9463472261)) (node (lf 126455515504774) (lf 1103509461450686476) (lf 126455515504774) (lf 126455515504774)) (node (lf 123159329751244) (lf 7305793435686459179020) (lf 123159329751244) (lf 123159329751244)) (node (lf 3162391) (lf 122059750834270) (lf 3162391) (lf 3162391))) (node (node (lf 1695903) (lf 125356808634420) (lf 1695903) (lf 1695903)) (node (lf 12819243183) (lf 14497218648) (lf 12819243183) (lf 12819243183)) (node (lf 1008928926708908190) (lf 8560262109091584475156) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3424597)) (node (node (lf 972878684649324680) (lf 12886425664) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 35738356162593) (lf 7305631303900850290696) (lf 35738356162593) (lf 35738356162593)) (node (lf 9076843046387410583718) (lf 936856484967907354) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 1035913685531148316)) (node (node (lf 12819095703) (lf 126450683002964) (lf 12819095703) (lf 12819095703)) (node (lf 57730333745221) (lf 972891877848842248) (lf 57730333745221) (lf 57730333745221)) (node (lf 136905775456441) (lf 114361558679590) (lf 136905775456441) (lf 136905775456441)) (lf 13691347020))) (node (node (node (lf 1237127) (lf 136349911810076) (lf 1237127) (lf 1237127)) (node (lf 1342097980609806346) (lf 13959954464) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 52232641372183) (lf 828747003763834900) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244321) (lf 936859786321412164) (lf 3244321) (lf 3244321))) (node (node (lf 14026940553) (lf 126450683002932) (lf 14026940553) (lf 14026940553)) (node (lf 864788446912544912) (lf 828739306377019400) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709890896033) (lf 828752501456273430) (lf 123709890896033) (lf 123709890896033)) (lf 3514795)) (node (node (lf 8043618172539944263818) (lf 15033909344) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9445602264933595545760) (lf 6272640657369000624136) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 991337) (lf 7305703374689027883040) (lf 991337) (lf 991337)) (lf 1116987274648551468)) (node (node (lf 10805813393) (lf 1785942) (lf 10805813393) (lf 10805813393)) (node (lf 981897982089117834) (lf 7305577262904345001996) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1941725) (lf 999913477626380326) (lf 1941725) (lf 1941725)) (lf 136347495612427)))) (node (node (node (node (lf 548883) (lf 85767544537116) (lf 548883) (lf 548883)) (node (lf 12013854883) (lf 9150621011627589025888) (lf 12013854883) (lf 12013854883)) (node (lf 121509793800333) (lf 6125039685380314759180) (lf 121509793800333) (lf 121509793800333)) (node (lf 17249018081) (lf 8191237171017337569328) (lf 17249018081) (lf 17249018081))) (node (node (lf 81000833945388945089052676) (lf 105564659515436) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304007577771) (lf 12349472816) (lf 130304007577771) (lf 130304007577771)) (node (lf 122610245066955) (lf 7969741118750436147220) (lf 122610245066955) (lf 122610245066955)) (node (lf 3473717) (lf 8781695136252470034526) (lf 3473717) (lf 3473717))) (node (node (lf 46732801187861) (lf 123151745351734) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916399583387) (lf 8559955857719852957704) (lf 103916399583387) (lf 103916399583387)) (node (lf 128108474425541) (lf 7453367393773962166294) (lf 128108474425541) (lf 128108474425541)) (lf 3424633)) (node (node (lf 103914654638221) (lf 14630420552) (lf 103914654638221) (lf 103914654638221)) (node (lf 55531042086981) (lf 7969786148149640167432) (lf 55531042086981) (lf 55531042086981)) (node (lf 24696963176) (lf 7969741127546529169444) (lf 24696963176) (lf 24696963176)) (lf 12482936843))) (node (node (node (lf 1597603) (lf 1116994972639232028) (lf 1597603) (lf 1597603)) (node (lf 1026915284114751620) (lf 1103492968507588616) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027448519) (lf 7231916387398939181068) (lf 14027448519) (lf 14027448519)) (node (lf 3244301) (lf 1044942878038360132) (lf 3244301) (lf 3244301))) (node (node (lf 1187979) (lf 8412724198492798189612) (lf 1187979) (lf 1187979)) (node (lf 1433647) (lf 15570763880) (lf 1433647) (lf 1433647)) (node (lf 1826911) (lf 7969876226739257507860) (lf 1826911) (lf 1826911)) (lf 3260743)) (node (node (lf 12416458901) (lf 125358956118070) (lf 12416458901) (lf 12416458901)) (node (lf 864795044787617948) (lf 828747002958528520) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 128108608643271) (lf 7305649328194964455450) (lf 128108608643271) (lf 128108608643271)) (lf 102265051504668)) (node (node (lf 4228112411) (lf 16643981384) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821735768159698950) (lf 7453367386077380771848) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2040053) (lf 8560181053094384680996) (lf 2040053) (lf 2040053)) (lf 9060401224))) (node (node (node (lf 10000375941) (lf 119857237114908) (lf 10000375941) (lf 10000375941)) (node (lf 7046750245) (lf 1103490770289606676) (lf 7046750245) (lf 7046750245)) (node (lf 123159329734800) (lf 936857583540027404) (lf 123159329734800) (lf 123159329734800)) (node (lf 3293463) (lf 1044953873154637912) (lf 3293463) (lf 3293463))) (node (node (lf 1140957193) (lf 12885426228) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 122060286967896) (lf 16040452267) (lf 16040452267)) (node (lf 1585320401457315872) (lf 936833394954944534) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3359063)) (node (node (lf 10404098780955983101962) (lf 119860459159628) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115691421881) (lf 8191075019440519381000) (lf 106115691421881) (lf 106115691421881)) (node (lf 7047274597) (lf 6493992592248802672672) (lf 7047274597) (lf 7047274597)) (lf 94561490010123)) (node (node (lf 53330676293661) (lf 126458467762260) (lf 53330676293661) (lf 53330676293661)) (node (lf 12101532535098123534404) (lf 8560262102494514708488) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 136904835801273) (lf 1071957877524906022) (lf 136904835801273) (lf 136904835801273)) (lf 125353386082388))) (node (node (node (lf 4899020805) (lf 94563771777068) (lf 4899020805) (lf 4899020805)) (node (lf 6862972516324592599178) (lf 134702523777060) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 53332287348821) (lf 8559982885914686996500) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260711) (lf 1071971073677705284) (lf 3260711) (lf 3260711))) (node (node (lf 7674638256168252833928) (lf 126458467762228) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105564995960976) (lf 936825697433911304) (lf 105564995960976) (lf 105564995960976)) (node (lf 9445746397716005191888) (lf 7231871356900223533078) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3506533)) (node (node (lf 18143888236565) (lf 8265060184905422045248) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033730115) (lf 7231871349203642138632) (lf 5033730115) (lf 5033730115)) (node (lf 136355080093924) (lf 999900283084193824) (lf 136355080093924) (lf 136355080093924)) (lf 105557411659787)) (node (node (lf 123705863938193) (lf 15033172054) (lf 123705863938193) (lf 123705863938193)) (node (lf 1495237412451287052) (lf 8191020978444014092300) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 17249001711) (lf 8560289140584953397286) (lf 17249001711) (lf 17249001711)) (lf 15033524320)))) (node (node (node (node (lf 1204357) (lf 102265050808348) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 136354877866086) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8707800064226900869260) (lf 936836692818788364) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 3195139) (lf 8191246178216592326704) (lf 3195139) (lf 3195139))) (node (node (lf 112711552868493) (lf 11543314476) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390243469) (lf 13960085552) (lf 97318390243469) (lf 97318390243469)) (node (lf 999920078253867210) (lf 7305703368091958116372) (lf 999920078253867210) (lf 999920078253867210)) (lf 3309887)) (node (node (lf 85771907383428) (lf 5772050486) (lf 85771907383428) (lf 85771907383428)) (node (lf 102816351084699) (lf 6124994647185017716744) (lf 102816351084699) (lf 102816351084699)) (node (lf 128108474179749) (lf 8560172038198548529174) (lf 128108474179749) (lf 128108474179749)) (lf 3539321)) (node (node (lf 6936696433977169445004) (lf 14630436936) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 112163408068740) (lf 882806691161735176) (lf 112163408068740) (lf 112163408068740)) (node (lf 24696913968) (lf 7305703376888051138596) (lf 24696913968) (lf 24696913968)) (lf 125356808634379))) (node (node (node (lf 1409359877) (lf 105563585773596) (lf 1409359877) (lf 1409359877)) (node (lf 3691372583) (lf 1103503963624030216) (lf 3691372583) (lf 3691372583)) (node (lf 14966972619) (lf 8560081960708442816524) (lf 14966972619) (lf 14966972619)) (node (lf 3162383) (lf 999907981276201030) (lf 3162383) (lf 3162383))) (node (node (lf 1695889) (lf 125355869110316) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 13960249412) (lf 7449485359) (lf 7449485359)) (node (lf 12913153249393488019486) (lf 936857584076898324) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3162443)) (node (node (lf 14564139157) (lf 1026943867054456886) (lf 14564139157) (lf 14564139157)) (node (lf 1432179319744348190) (lf 8559982879317617229832) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 135805324288199) (lf 936842191316533274) (lf 135805324288199) (lf 135805324288199)) (lf 918820094950866972)) (node (node (lf 6375858207) (lf 1008918473160179788) (lf 6375858207) (lf 6375858207)) (node (lf 126457663250566) (lf 8560172030501967134728) (lf 126457663250566) (lf 126457663250566)) (node (lf 2023655) (lf 8560262117887677497380) (lf 2023655) (lf 2023655)) (lf 126452897726536))) (node (node (node (lf 13221666949) (lf 1116978477548617756) (lf 13221666949) (lf 13221666949)) (node (lf 3288637449) (lf 12349259798) (lf 3288637449) (lf 3288637449)) (node (lf 48933972254741) (lf 972891878117277708) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244315) (lf 936856487383826494) (lf 3244315) (lf 3244315))) (node (node (lf 3288473609) (lf 136347495497780) (lf 3288473609) (lf 3288473609)) (node (lf 1450033) (lf 5460866824533992112136) (lf 1450033) (lf 1450033)) (node (lf 123710025212113) (lf 7010483406417541988374) (lf 123710025212113) (lf 123710025212113)) (lf 3277151)) (node (node (lf 120407194837147) (lf 125356808634452) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115557171377) (lf 6493992579054663139336) (lf 106115557171377) (lf 106115557171377)) (node (lf 860263) (lf 7231871362397781671968) (lf 860263) (lf 860263)) (lf 864785695515344940)) (node (node (lf 10625756967207516225552) (lf 1035951066443415636) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12175202411205714526218) (lf 5903624713299868942348) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 9445854496202495295672) (lf 7969876236634862157862) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 14630838358))) (node (node (node (lf 1138699) (lf 1116987273641361452) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 134704134389796) (lf 1417261) (lf 1417261)) (node (lf 66526963769431) (lf 7305631310497920057364) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195179) (lf 999913479773864006) (lf 3195179) (lf 3195179))) (node (node (lf 1812127763) (lf 15033172020) (lf 1812127763) (lf 1812127763)) (node (lf 102266595197074) (lf 5534689829625983565832) (lf 102266595197074) (lf 102266595197074)) (node (lf 9445746397715736690848) (lf 8560036930209727168534) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3285391)) (node (node (lf 1279039888305635348) (lf 12885590080) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 14161584323) (lf 7969741112153366380552) (lf 14161584323) (lf 14161584323)) (node (lf 16644907238) (lf 7305793446681575456800) (lf 16644907238) (lf 16644907238)) (lf 1105972)) (node (node (lf 15101075617) (lf 15435874390) (lf 15101075617) (lf 15101075617)) (node (lf 121510062301387) (lf 6493929530858903093260) (lf 121510062301387) (lf 121510062301387)) (node (lf 16577847519) (lf 1044936280029069354) (lf 16577847519) (lf 16577847519)) (lf 15301959780)))) (node (node (node (node (lf 1204359) (lf 1026906483658768412) (lf 1204359) (lf 1204359)) (node (lf 6778429477) (lf 1103469878763061256) (lf 6778429477) (lf 6778429477)) (node (lf 1695823) (lf 6494001588452941152268) (lf 1695823) (lf 1695823)) (node (lf 3449251) (lf 8191327243009885143088) (lf 3449251) (lf 3449251))) (node (node (lf 112711552966797) (lf 11543412780) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915460010125) (lf 134703329247300) (lf 103915460010125) (lf 103915460010125)) (node (lf 999919527894007962) (lf 891813891221798932) (lf 999919527894007962) (lf 999919527894007962)) (lf 3440961)) (node (node (lf 84023517546408279781031942) (lf 688182) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 846779546229620890) (lf 7305586267904576503816) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 9003074083391570215076) (lf 972891878788366358) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3383707)) (node (node (lf 8117414155484147122316) (lf 126458467762248) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125358017388676) (lf 999900281473581064) (lf 125358017388676) (lf 125358017388676)) (node (lf 2007219) (lf 8560081973902582349860) (lf 2007219) (lf 2007219)) (lf 105562176553024))) (node (node (node (lf 4630618117) (lf 1116978477548503068) (lf 4630618117) (lf 4630618117)) (node (lf 127005338427555) (lf 1103472078054785036) (lf 127005338427555) (lf 127005338427555)) (node (lf 16040845519) (lf 1044936278015803404) (lf 16040845519) (lf 16040845519)) (node (lf 3293455) (lf 972888582535184458) (lf 3293455) (lf 3293455))) (node (node (lf 1302663) (lf 14630174772) (lf 1302663) (lf 1302663)) (node (lf 4228243495) (lf 13960265798) (lf 4228243495) (lf 4228243495)) (node (lf 15101321423) (lf 8560199058696801173524) (lf 15101321423) (lf 15101321423)) (lf 3391821)) (node (node (lf 14564139145) (lf 15301640246) (lf 14564139145) (lf 14564139145)) (node (lf 12819325103) (lf 6493974564656153624584) (lf 12819325103) (lf 12819325103)) (node (lf 135805726941351) (lf 114361558581274) (lf 135805726941351) (lf 135805726941351)) (lf 85770967367708)) (node (node (lf 14966595743) (lf 9150611993433217990732) (lf 14966595743) (lf 14966595743)) (node (lf 40136939708425) (lf 8191246156226359771144) (lf 40136939708425) (lf 40136939708425)) (node (lf 25233924184) (lf 7969786164642314584102) (lf 25233924184) (lf 25233924184)) (lf 112159246417996))) (node (node (node (lf 188423) (lf 8412724189696705167388) (lf 188423) (lf 188423)) (node (lf 1333122667527847972) (lf 1103490770692259866) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1531272257522401300) (lf 6493929535256949604372) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3440925) (lf 936857587298123844) (lf 3440925) (lf 3440925))) (node (node (lf 11879456909) (lf 688180) (lf 11879456909) (lf 11879456909)) (node (lf 532529) (lf 6051162634893771505672) (lf 532529) (lf 532529)) (node (lf 123710025179297) (lf 8191075027137100775446) (lf 123710025179297) (lf 123710025179297)) (lf 3408225)) (node (node (lf 120409073901723) (lf 126456320278614) (lf 120409073901723) (lf 120409073901723)) (node (lf 141300197695665) (lf 7453223270889304653832) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047258185) (lf 8560036935707285307424) (lf 7047258185) (lf 7047258185)) (lf 94567060389932)) (node (node (lf 123705863954589) (lf 1117018059967332436) (lf 123705863954589) (lf 123705863954589)) (node (lf 120410416439491) (lf 6493920523659648335884) (lf 120410416439491) (lf 120410416439491)) (node (lf 2105533) (lf 7969885243834116915238) (lf 2105533) (lf 2105533)) (lf 126452897726550))) (node (node (node (lf 614411) (lf 1116987273641377836) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 12349390886) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526426865737) (lf 6493992585651732906004) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326251) (lf 8560289158177139441734) (lf 3326251) (lf 3326251))) (node (node (lf 14161191059) (lf 16643981364) (lf 14161191059) (lf 14161191059)) (node (lf 169328347742228) (lf 6493920521460625080328) (lf 169328347742228) (lf 169328347742228)) (node (lf 15369789603) (lf 936845489583030294) (lf 15369789603) (lf 15369789603)) (lf 3441009)) (node (node (lf 88521223397517) (lf 1035947773948379200) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235342531) (lf 7305676339897124077576) (lf 15235342531) (lf 15235342531)) (node (lf 15906480301) (lf 8560181050895361425440) (lf 15906480301) (lf 15906480301)) (lf 9060286518)) (node (node (lf 2617548835) (lf 15034171488) (lf 2617548835) (lf 2617548835)) (node (lf 130305886871749) (lf 6125012663782550487052) (lf 130305886871749) (lf 130305886871749)) (node (lf 140753999085790) (lf 891813893100847152) (lf 140753999085790) (lf 140753999085790)) (lf 774704901304713244))))) (node (node (node (node (node (lf 155659) (lf 8486276978811053899804) (lf 155659) (lf 155659)) (node (lf 12013838499) (lf 8486529217773582450784) (lf 12013838499) (lf 12013838499)) (node (lf 114912724033677) (lf 7453178237092054122508) (lf 114912724033677) (lf 114912724033677)) (node (lf 2105593) (lf 7305793455477668479024) (lf 2105593) (lf 2105593))) (node (node (lf 1155085) (lf 8265006130714777223212) (lf 1155085) (lf 1155085)) (node (lf 1351106279510409228) (lf 1103509463195516966) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 122610379350219) (lf 7231871355800711905300) (lf 122610379350219) (lf 122610379350219)) (node (lf 3375413) (lf 1044953874765250648) (lf 3375413) (lf 3375413))) (node (node (lf 14161240211) (lf 1008911876090232886) (lf 14161240211) (lf 14161240211)) (node (lf 16644571321) (lf 936830095480487944) (lf 16644571321) (lf 16644571321)) (node (lf 195720049893412) (lf 999900282413105174) (lf 195720049893412) (lf 195720049893412)) (lf 3252619)) (node (node (lf 103914386186381) (lf 13690830920) (lf 103914386186381) (lf 103914386186381)) (node (lf 46734412161093) (lf 7305703361494888349704) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911023) (lf 828753601907441700) (lf 16040911023) (lf 16040911023)) (lf 1138742))) (node (node (node (lf 1597579) (lf 1026922980091658268) (lf 1597579) (lf 1597579)) (node (lf 125355869642914) (lf 134702523547656) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449731143) (lf 8560036924712169029644) (lf 7449731143) (lf 7449731143)) (node (lf 3326217) (lf 114362364133444) (lf 3326217) (lf 3326217))) (node (node (lf 647185) (lf 1026940573351444524) (lf 647185) (lf 647185)) (node (lf 8707709976289488486540) (lf 14497022040) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15101304989) (lf 8560145015501272629268) (lf 15101304989) (lf 15101304989)) (lf 3162439)) (node (node (lf 14563860617) (lf 704566) (lf 14563860617) (lf 14563860617)) (node (lf 12953559213) (lf 8559964864919107715080) (lf 12953559213) (lf 12953559213)) (node (lf 57731273252903) (lf 7305631313796454940698) (lf 57731273252903) (lf 57731273252903)) (lf 774704900767711243)) (node (node (lf 4228128799) (lf 15301640264) (lf 4228128799) (lf 4228128799)) (node (lf 56630687899719) (lf 936853185225015304) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859763) (lf 8560172045895129923620) (lf 1859763) (lf 1859763)) (lf 12885426187))) (node (node (node (lf 10000343173) (lf 1035913683047972892) (lf 10000343173) (lf 10000343173)) (node (lf 1035923583015338118) (lf 1103472078591655956) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1008921229322190992) (lf 936856484028383244) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3211543) (lf 127557308973160) (lf 3211543) (lf 3211543))) (node (node (lf 1695919) (lf 1523764) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 134705745363048) (lf 16040468655) (lf 16040468655)) (node (lf 1843297) (lf 8560289130689348747284) (lf 1843297) (lf 1843297)) (lf 3473749)) (node (node (lf 972878685320429704) (lf 12482936904) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 175926223028272) (lf 7453205256490795139080) (lf 175926223028272) (lf 175926223028272)) (node (lf 9076870068535266164902) (lf 7969885237237047148570) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 10469212171)) (node (node (lf 14966579351) (lf 704596) (lf 14966579351) (lf 14966579351)) (node (lf 48933166948361) (lf 999913475613114376) (lf 48933166948361) (lf 48933166948361)) (node (lf 141303956185305) (lf 972878685722574886) (lf 141303956185305) (lf 141303956185305)) (lf 9060401236))) (node (node (node (lf 1368199) (lf 102266124533804) (lf 1368199) (lf 1368199)) (node (lf 102816082665643) (lf 1103509462792863776) (lf 102816082665643) (lf 102816082665643)) (node (lf 1540282755513507910) (lf 7231817312605183361044) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 3277089) (lf 972891881875374148) (lf 3277089) (lf 3277089))) (node (node (lf 11879587985) (lf 704564) (lf 11879587985) (lf 11879587985)) (node (lf 105564995961004) (lf 7231754255613330292744) (lf 105564995961004) (lf 105564995961004)) (node (lf 141302345441489) (lf 936838892513165334) (lf 141302345441489) (lf 141302345441489)) (lf 3539297)) (node (node (lf 8043618171440365453450) (lf 15302344804) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9445602264933595480224) (lf 6494001586253917896712) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 860233) (lf 936845490254118944) (lf 860233) (lf 860233)) (lf 12482674695)) (node (node (lf 12953329821) (lf 136354072559702) (lf 12953329821) (lf 12953329821)) (node (lf 1679437) (lf 7453151215494289850380) (lf 1679437) (lf 1679437)) (node (lf 1941693) (lf 1044949473900167206) (lf 1941693) (lf 1941693)) (lf 1785867)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85767678754844) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 136354475212896) (lf 15235080355) (lf 15235080355)) (node (lf 130305886822541) (lf 828750301761896460) (lf 130305886822541) (lf 130305886822541)) (node (lf 17249018049) (lf 8560172052492199690288) (lf 17249018049) (lf 17249018049))) (node (node (lf 81000834017446539126980612) (lf 9150449846254446313516) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 1103489672657010736) (lf 95119232770189) (lf 95119232770189)) (node (lf 122610245066907) (lf 8191102047635353419796) (lf 122610245066907) (lf 122610245066907)) (lf 3506485)) (node (node (lf 10182981046450943836164) (lf 589878) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015911276715) (lf 5682272789415183171592) (lf 105015911276715) (lf 105015911276715)) (node (lf 128108474425509) (lf 936856484699471894) (lf 128108474425509) (lf 128108474425509)) (lf 3449251)) (node (node (lf 121506840682637) (lf 123151745450056) (lf 121506840682637) (lf 121506840682637)) (node (lf 125907840311491) (lf 8191147077034557440008) (lf 125907840311491) (lf 125907840311491)) (node (lf 202317522337840) (lf 8560036937906308562980) (lf 202317522337840) (lf 202317522337840)) (lf 12483387476))) (node (node (node (lf 7158066364012550996100) (lf 8265006121918684200988) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125355869642884) (lf 134704134160392) (lf 125355869642884) (lf 125355869642884)) (node (lf 14966989007) (lf 7305703363693911605260) (lf 14966989007) (lf 14966989007)) (node (lf 3260685) (lf 909835988728627270) (lf 3260685) (lf 3260685))) (node (node (lf 1187975) (lf 8486511174787770613804) (lf 1187975) (lf 1187975)) (node (lf 3288719403) (lf 118760007204926) (lf 3288719403) (lf 3288719403)) (node (lf 53332690001999) (lf 8191237155624174780436) (lf 53332690001999) (lf 53332690001999)) (lf 3342663)) (node (node (lf 14563942549) (lf 126458467762230) (lf 14563942549) (lf 14563942549)) (node (lf 1564735) (lf 7305604282303086018568) (lf 1564735) (lf 1564735)) (node (lf 128108608643239) (lf 7305658335394219212826) (lf 128108608643239) (lf 128108608643239)) (lf 864776894657298443)) (node (node (lf 6375596059) (lf 13690896460) (lf 6375596059) (lf 6375596059)) (node (lf 113263053914246) (lf 936856483759947784) (lf 113263053914246) (lf 113263053914246)) (node (lf 2007269) (lf 972891879727890468) (lf 2007269) (lf 2007269)) (lf 123154362794056))) (node (node (node (lf 11074117765) (lf 1008892084881113116) (lf 11074117765) (lf 11074117765)) (node (lf 3288653833) (lf 1103500665894404116) (lf 3288653833) (lf 3288653833)) (node (lf 14698569923) (lf 7969885229540465754124) (lf 14698569923) (lf 14698569923)) (node (lf 3326231) (lf 1071975470918910040) (lf 3326231) (lf 3326231))) (node (node (lf 2214731789) (lf 5637734452) (lf 2214731789) (lf 2214731789)) (node (lf 12819226791) (lf 1103509466550960216) (lf 12819226791) (lf 12819226791)) (node (lf 193520556818464) (lf 8191048005539336503318) (lf 193520556818464) (lf 193520556818464)) (lf 3424599)) (node (node (lf 10404098780955983101962) (lf 13691732044) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115691389105) (lf 8560009900915381501960) (lf 106115691389105) (lf 106115691389105)) (node (lf 66527500755045) (lf 7305649331493499338784) (lf 66527500755045) (lf 66527500755045)) (lf 102266125213740)) (node (node (lf 10625612834976808796176) (lf 1785940) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12101532535098123534344) (lf 8560289124092278980616) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 9445854497302812360920) (lf 7969849215037097885734) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 688139))) (node (node (node (lf 4899086345) (lf 1008900880973856812) (lf 4899086345) (lf 4899086345)) (node (lf 783720904639398026) (lf 12349374500) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 48934106603593) (lf 6125039689778361270292) (lf 48934106603593) (lf 48934106603593)) (node (lf 3309863) (lf 8191327254005001420868) (lf 3309863) (lf 3309863))) (node (node (lf 1204243) (lf 1785908) (lf 1204243) (lf 1204243)) (node (lf 105564995944592) (lf 7969624018563054534664) (lf 105564995944592) (lf 105564995944592)) (node (lf 8302034753247350751392) (lf 7305658333195195957270) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3539301)) (node (node (lf 18143888236557) (lf 8412634137495366893632) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033746499) (lf 7305658325498614562824) (lf 5033746499) (lf 5033746499)) (node (lf 136355080093924) (lf 1044936279357980704) (lf 136355080093924) (lf 136355080093924)) (lf 9060401204)) (node (node (lf 123708011454621) (lf 1117015860944044118) (lf 123708011454621) (lf 123708011454621)) (node (lf 182524098199564) (lf 8559955859918876213260) (lf 182524098199564) (lf 182524098199564)) (node (lf 17249001695) (lf 8781650069469870669862) (lf 17249001695) (lf 17249001695)) (lf 1117015861950873696)))) (node (node (node (node (lf 1335429) (lf 918820090991263772) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 1103458883646619656) (lf 1351717) (lf 1351717)) (node (lf 8707854109071898132620) (lf 8560009903114404757516) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 3227907) (lf 8560181059691454447664) (lf 3227907) (lf 3227907))) (node (node (lf 95118293049477) (lf 94563772039212) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577765) (lf 118759067680816) (lf 130304007577765) (lf 130304007577765)) (node (lf 999920078253867162) (lf 936845489448812564) (lf 999920078253867162) (lf 999920078253867162)) (lf 3350935)) (node (node (lf 10256632915856606773254) (lf 14630420534) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 855787295844221098) (lf 6493929528659879837704) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 9003074085041039229124) (lf 936857584211116054) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3187075)) (node (node (lf 8117288054694580748428) (lf 704584) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1026932878448541828) (lf 891813890416492552) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2023669) (lf 7453277329477995986980) (lf 2023669) (lf 2023669)) (lf 1523851))) (node (node (node (lf 4630585349) (lf 85767544700956) (lf 4630585349) (lf 4630585349)) (node (lf 6912663591) (lf 1103509461182251016) (lf 6912663591) (lf 6912663591)) (node (lf 16040714443) (lf 891813890684928012) (lf 16040714443) (lf 16040714443)) (node (lf 3211535) (lf 1044943977549987910) (lf 3211535) (lf 3211535))) (node (node (lf 1302667) (lf 9150611975841031946284) (lf 1302667) (lf 1302667)) (node (lf 3154468903) (lf 1103500669115629636) (lf 3154468903) (lf 3154468903)) (node (lf 123710025195727) (lf 7969885233938512265236) (lf 123710025195727) (lf 123710025195727)) (lf 3195211)) (node (node (lf 12416458889) (lf 15033172022) (lf 12416458889) (lf 12416458889)) (node (lf 12953575611) (lf 6051252706886319079432) (lf 12953575611) (lf 12953575611)) (node (lf 135805324288167) (lf 828759098794573850) (lf 135805324288167) (lf 135805324288167)) (lf 918820090991050763)) (node (node (lf 10805829787) (lf 1026940575498928204) (lf 10805829787) (lf 10805829787)) (node (lf 1035941177349128326) (lf 7453376393276635529224) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2039929) (lf 828759099599880230) (lf 2039929) (lf 2039929)) (lf 1105992))) (node (node (node (lf 13221798021) (lf 1035947771532460060) (lf 13221798021) (lf 13221798021)) (node (lf 7046832165) (lf 1103489670912180246) (lf 7046832165) (lf 7046832165)) (node (lf 186922882998340) (lf 1044949472155336716) (lf 186922882998340) (lf 186922882998340)) (node (lf 3277083) (lf 8191237178713918963774) (lf 3277083) (lf 3277083))) (node (node (lf 3288604689) (lf 13690830900) (lf 3288604689) (lf 3288604689)) (node (lf 4362477613) (lf 5534653800828964536328) (lf 4362477613) (lf 4362477613)) (node (lf 123710025212065) (lf 7231844335302459260950) (lf 123710025212065) (lf 123710025212065)) (lf 3318163)) (node (node (lf 102814874558611) (lf 126456320278612) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115557171361) (lf 828752500516749320) (lf 106115557171361) (lf 106115557171361)) (node (lf 8121032807) (lf 7305658338692754096160) (lf 8121032807) (lf 8121032807)) (lf 864785690750451723)) (node (node (lf 10625756967207516209168) (lf 15033172052) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1486230763019452426) (lf 6051198665889813790732) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 2105589) (lf 8191237165519779430438) (lf 2105589) (lf 2105589)) (lf 123154362794070))) (node (node (node (lf 106507) (lf 864785690750533676) (lf 106507) (lf 106507)) (node (lf 26941055131685) (lf 1103500666968145956) (lf 26941055131685) (lf 26941055131685)) (node (lf 66526426882121) (lf 936836693355659284) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244331) (lf 1044949476047650886) (lf 3244331) (lf 3244331))) (node (node (lf 10134659219) (lf 15301640244) (lf 10134659219) (lf 10134659219)) (node (lf 20669964324) (lf 5682263782215928414216) (lf 20669964324) (lf 20669964324)) (node (lf 9445746396616225063072) (lf 828759098526138390) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3309935)) (node (node (lf 1279039888305635340) (lf 119859653034048) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 15235326147) (lf 8560036922513145774088) (lf 15235326147) (lf 15235326147)) (node (lf 16644907236) (lf 936856485370560544) (lf 16644907236) (lf 16644907236)) (lf 425995)) (node (node (lf 123708011454609) (lf 16643981398) (lf 123708011454609) (lf 123708011454609)) (node (lf 130306155323595) (lf 7231799293808627335180) (lf 130306155323595) (lf 130306155323595)) (node (lf 16577847487) (lf 936856486041649194) (lf 16577847487) (lf 16577847487)) (lf 15435874315)))) (node (node (node (node (lf 1335431) (lf 10469425180) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 1103472077786349576) (lf 55528894341157) (lf 55528894341157)) (node (lf 5302214727) (lf 7231871351402665394188) (lf 5302214727) (lf 5302214727)) (node (lf 3482023) (lf 8560262124484747264048) (lf 3482023) (lf 3482023))) (node (node (lf 6346382602072256233604) (lf 1116987273641623596) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739076749) (lf 13154844740) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101305051) (lf 114361558532116) (lf 15101305051) (lf 15101305051)) (lf 3473729)) (node (node (lf 86871553228934) (lf 136347495596086) (lf 86871553228934) (lf 86871553228934)) (node (lf 855786745484361882) (lf 7453160220494521352200) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9003074085041038983332) (lf 1044949472826425366) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 94567060045835)) (node (node (lf 8117414157133615890572) (lf 1785928) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 43435608825923) (lf 1044936277747367944) (lf 43435608825923) (lf 43435608825923)) (node (lf 2023651) (lf 882806693040783396) (lf 2023651) (lf 2023651)) (lf 105558753935371))) (node (node (node (lf 2483200005) (lf 112160655638556) (lf 2483200005) (lf 2483200005)) (node (lf 95668720124038) (lf 91268860657676) (lf 95668720124038) (lf 95668720124038)) (node (lf 8781650092566125297862) (lf 7305766414088694906892) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3326223) (lf 999910180299456586) (lf 3326223) (lf 3326223))) (node (node (lf 1433735) (lf 125351036895284) (lf 1433735) (lf 1433735)) (node (lf 7449468967) (lf 1103500669249847366) (lf 7449468967) (lf 7449468967)) (node (lf 15101321375) (lf 972891878654148628) (lf 15101321375) (lf 15101321375)) (lf 3440973)) (node (node (lf 828750302433935496) (lf 1117018059967332406) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12819325087) (lf 828750301493461000) (lf 12819325087) (lf 12819325087)) (node (lf 9076870068535266394310) (lf 999900282681540634) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 85767678558219)) (node (node (lf 10671579287) (lf 14630436948) (lf 10671579287) (lf 10671579287)) (node (lf 57730333745223) (lf 8560181037701221892104) (lf 57730333745223) (lf 57730333745223)) (node (lf 206716307046488) (lf 8560081975002093977638) (lf 206716307046488) (lf 206716307046488)) (lf 119860458774604))) (node (node (node (lf 319495) (lf 8486511165991677591580) (lf 319495) (lf 319495)) (node (lf 1333122667527831560) (lf 111061009776666) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 52232775721031) (lf 7305586274501646270484) (lf 52232775721031) (lf 52232775721031)) (node (lf 3490077) (lf 7969885260326791331908) (lf 3490077) (lf 3490077))) (node (node (lf 14026940557) (lf 14630436916) (lf 14026940557) (lf 14026940557)) (node (lf 4362477585) (lf 6124949611188743929864) (lf 4362477585) (lf 4362477585)) (node (lf 141302345490641) (lf 8560009908611962896406) (lf 141302345490641) (lf 141302345490641)) (lf 3440993)) (node (node (lf 120409073868947) (lf 125358956822628) (lf 120409073868947) (lf 120409073868947)) (node (lf 141300197695649) (lf 936838891573641224) (lf 141300197695649) (lf 141300197695649)) (node (lf 860261) (lf 7305676353091263610912) (lf 860261) (lf 860261)) (lf 1026915279751708683)) (node (node (lf 12953329823) (lf 16643981396) (lf 12953329823) (lf 12953329823)) (node (lf 8043708269824413548682) (lf 828743704692031500) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007277) (lf 8191246172719034187814) (lf 2007277) (lf 2007277)) (lf 126453166162006))) (node (node (node (lf 1155211) (lf 1026922981165400108) (lf 1155211) (lf 1155211)) (node (lf 11068262641749675245580) (lf 1103489671985922086) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 66526963769417) (lf 936838892378947604) (lf 66526963769417) (lf 66526963769417)) (node (lf 3391789) (lf 8781650087062056714310) (lf 3391789) (lf 3391789))) (node (node (lf 10403111059) (lf 12482936886) (lf 10403111059) (lf 10403111059)) (node (lf 34638307581975) (lf 828743704423596040) (lf 34638307581975) (lf 34638307581975)) (node (lf 15504007363) (lf 7969786155846221561878) (lf 15504007363) (lf 15504007363)) (lf 3457393)) (node (node (lf 103914654638235) (lf 14631305280) (lf 103914654638235) (lf 103914654638235)) (node (lf 14161633475) (lf 7453250292487068925960) (lf 14161633475) (lf 14161633475)) (node (lf 130307430383788) (lf 972891879459455008) (lf 130307430383788) (lf 130307430383788)) (lf 9060401206)) (node (node (lf 2885984291) (lf 15302606948) (lf 2885984291) (lf 2885984291)) (node (lf 112713566560397) (lf 6272586616372495335436) (lf 112713566560397) (lf 112713566560397)) (node (lf 140753999085758) (lf 114361558761520) (lf 140753999085758) (lf 140753999085758)) (lf 774704901438930972))))) (node (node (node (node (node (lf 286731) (lf 94568469331996) (lf 286731) (lf 286731)) (node (lf 15235063971) (lf 125359358771296) (lf 15235063971) (lf 15235063971)) (node (lf 121510062301325) (lf 936833394283855884) (lf 121510062301325) (lf 121510062301325)) (node (lf 2105569) (lf 936856486444302384) (lf 2105569) (lf 2105569))) (node (node (lf 42334217805837) (lf 8412580083304722071596) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292645) (lf 127554489745446) (lf 97318390292645) (lf 97318390292645)) (node (lf 122610379350171) (lf 7305658332095684329492) (lf 122610379350171) (lf 122610379350171)) (node (lf 3391797) (lf 1071975472529522776) (lf 3391797) (lf 3391797))) (node (node (lf 7748434236364146507923) (lf 12885426230) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105016045559979) (lf 7969660047360073564168) (lf 105016045559979) (lf 105016045559979)) (node (lf 195719848296484) (lf 1044936278686892054) (lf 195719848296484) (lf 195719848296484)) (lf 3375481)) (node (node (lf 121506572230797) (lf 1117004865827602504) (lf 121506572230797) (lf 121506572230797)) (node (lf 55530505183301) (lf 7453277314084833198088) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407076245678) (lf 7305658340891777351716) (lf 131407076245678) (lf 131407076245678)) (lf 136348502523958))) (node (node (node (lf 1335443) (lf 1035930179346415644) (lf 1335443) (lf 1335443)) (node (lf 1026915284114751620) (lf 1103489669972656136) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449862223) (lf 7453250294686092181516) (lf 7449862223) (lf 7449862223)) (node (lf 3178765) (lf 972885284000301124) (lf 3178765) (lf 3178765))) (node (node (lf 647215) (lf 1035947772606201900) (lf 647215) (lf 647215)) (node (lf 8707709974640019669132) (lf 14899675230) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14832738461) (lf 7305793440084505690132) (lf 14832738461) (lf 14832738461)) (lf 3211591)) (node (node (lf 14564139159) (lf 136347495612470) (lf 14564139159) (lf 14564139159)) (node (lf 12953559197) (lf 5903651732698609958920) (lf 12953559197) (lf 12953559197)) (node (lf 61029808136231) (lf 7453205266386399789082) (lf 61029808136231) (lf 61029808136231)) (lf 85765396856843)) (node (node (lf 6375612447) (lf 1117018059967332424) (lf 6375612447) (lf 6375612447)) (node (lf 98530627489893313900199942) (lf 8191210127429340741640) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1728691) (lf 936857585150640164) (lf 1728691) (lf 1728691)) (lf 1116998269764829248))) (node (node (node (lf 11074084997) (lf 10469670940) (lf 11074084997) (lf 11074084997)) (node (lf 3288653861) (lf 1103478675661520916) (lf 3288653861) (lf 3288653861)) (node (lf 114912791199888) (lf 8560172032700990390284) (lf 114912791199888) (lf 114912791199888)) (node (lf 3227927) (lf 130855843856494) (lf 3227927) (lf 3227927))) (node (node (lf 7600842271574581133446) (lf 119859652853812) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11745452199) (lf 15570960488) (lf 11745452199) (lf 11745452199)) (node (lf 53332690018337) (lf 5903651740395191353366) (lf 53332690018337) (lf 53332690018337)) (lf 3490133)) (node (node (lf 972878685320413320) (lf 123157785346120) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 175926223028256) (lf 936836692550352904) (lf 175926223028256) (lf 175926223028256)) (node (lf 9076870067985174806694) (lf 972891879056801818) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1116978478555529244)) (node (node (lf 14966841503) (lf 136347495612500) (lf 14966841503) (lf 14966841503)) (node (lf 57729259970569) (lf 1044949471886901256) (lf 57729259970569) (lf 57729259970569)) (node (lf 141303956185273) (lf 999900283486847014) (lf 141303956185273) (lf 141303956185273)) (lf 14630420491))) (node (node (node (lf 1630343) (lf 864785690750517292) (lf 1630343) (lf 1630343)) (node (lf 102815948431523) (lf 1103478676735262756) (lf 102815948431523) (lf 102815948431523)) (node (lf 1540282755513507862) (lf 7305604288900155785236) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 3211559) (lf 999913479639646276) (lf 3211559) (lf 3211559))) (node (node (lf 14027071633) (lf 136347495612468) (lf 14027071633) (lf 14027071633)) (node (lf 97318457409680) (lf 7305541231908302716936) (lf 97318457409680) (lf 97318457409680)) (node (lf 123709622460577) (lf 6494001593950499291158) (lf 123709622460577) (lf 123709622460577)) (lf 3391845)) (node (node (lf 8043618172539877081226) (lf 16644522104) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9445602263833815416992) (lf 828753600028393480) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8121032777) (lf 8560081971703559094304) (lf 8121032777) (lf 8121032777)) (lf 12482674699)) (node (node (lf 15100813469) (lf 1026943867054456918) (lf 15100813469) (lf 15100813469)) (node (lf 42336231399437) (lf 936830095748923404) (lf 42336231399437) (lf 42336231399437)) (node (lf 1810621) (lf 8191327237512327004198) (lf 1810621) (lf 1810621)) (lf 136354072559627)))) (node (node (node (node (lf 1106053) (lf 1026906483658752028) (lf 1106053) (lf 1106053)) (node (lf 12013887651) (lf 9150621013826612281444) (lf 12013887651) (lf 12013887651)) (node (lf 8707854109071898132676) (lf 7231844329804901122060) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17248821441) (lf 936857585955946544) (lf 17248821441) (lf 17248821441))) (node (node (lf 95118293082253) (lf 94563637723180) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739125901) (lf 107763951239216) (lf 130303739125901) (lf 130303739125901)) (node (lf 122610245001371) (lf 8560036929110215540756) (lf 122610245001371) (lf 122610245001371)) (lf 3522869)) (node (node (lf 10537312403) (lf 119860458258486) (lf 10537312403) (lf 10537312403)) (node (lf 105015911276699) (lf 5903633718300100444168) (lf 105015911276699) (lf 105015911276699)) (node (lf 130307766132933) (lf 7969876227838769135638) (lf 130307766132933) (lf 130307766132933)) (lf 3473785)) (node (node (lf 103914386137229) (lf 688200) (lf 103914386137229) (lf 103914386137229)) (node (lf 125907840311429) (lf 8560081958509419560968) (lf 125907840311429) (lf 125907840311429)) (node (lf 24696963120) (lf 828759099465662500) (lf 24696963120) (lf 24696963120)) (lf 12482953227))) (node (node (node (lf 1089541) (lf 8412580074508629049372) (lf 1089541) (lf 1089541)) (node (lf 3154436131) (lf 13959757832) (lf 3154436131) (lf 3154436131)) (node (lf 16040730831) (lf 936845488911941644) (lf 16040730831) (lf 16040730831)) (node (lf 3293453) (lf 114362498351174) (lf 3293453) (lf 3293453))) (node (node (lf 1302673) (lf 123156845821996) (lf 1302673) (lf 1302673)) (node (lf 3288719399) (lf 1103490773510832196) (lf 3288719399) (lf 3288719399)) (node (lf 1576312652513853470) (lf 8560172037099036901396) (lf 1576312652513853470) (lf 1576312652513853470)) (lf 3408201)) (node (node (lf 12416360585) (lf 1785910) (lf 12416360585) (lf 12416360585)) (node (lf 11732417495893667069982) (lf 7453178234893030866952) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 131407277777095) (lf 8560036932408750424090) (lf 131407277777095) (lf 131407277777095)) (lf 85766739034123)) (node (node (lf 4228112407) (lf 1117004865827668044) (lf 4228112407) (lf 4228112407)) (node (lf 1035941177349128326) (lf 7969876220142187741192) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2040055) (lf 999913477492162596) (lf 2040055) (lf 2040055)) (lf 123151745351691))) (node (node (node (lf 13221601413) (lf 1026906483659030556) (lf 13221601413) (lf 13221601413)) (node (lf 7046832167) (lf 1103509461987557396) (lf 7046832167) (lf 7046832167)) (node (lf 14698569875) (lf 8560181039900245147660) (lf 14698569875) (lf 14698569875)) (node (lf 3162395) (lf 1044957171689521246) (lf 3162395) (lf 3162395))) (node (node (lf 3288473613) (lf 5771952180) (lf 3288473613) (lf 3288473613)) (node (lf 16040452263) (lf 127557845188696) (lf 16040452263) (lf 16040452263)) (node (lf 193520556769312) (lf 6125039690877872898070) (lf 193520556769312) (lf 193520556769312)) (lf 3178841)) (node (node (lf 1270031589404983306) (lf 14631256148) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 106115691389089) (lf 6125057697579801018376) (lf 106115691389089) (lf 106115691389089)) (node (lf 8121032807) (lf 936838893184253984) (lf 8121032807) (lf 8121032807)) (lf 102266124468235)) (node (node (lf 10625756950164884652048) (lf 136354072559700) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12101532535098123517960) (lf 5534689831825006821388) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 9445854497302812360888) (lf 7305793449980110340134) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 136348502523988))) (node (node (node (lf 9740205138888510980100) (lf 1026915279751774252) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 837765199746654346) (lf 107763145932836) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 66526426882133) (lf 828750302298767380) (lf 66526426882133) (lf 66526426882133)) (node (lf 3408169) (lf 8560262135479863541828) (lf 3408169) (lf 3408169))) (node (node (lf 1543675923) (lf 136354072559668) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 8190984947447971807240) (lf 12550824099) (lf 12550824099)) (node (lf 9445746397716005191840) (lf 936839992024809494) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3424615)) (node (node (lf 15944730714125) (lf 112163071557696) (lf 15944730714125) (lf 15944730714125)) (node (lf 13356277955) (lf 7453232278088559411208) (lf 13356277955) (lf 13356277955)) (node (lf 15638249700) (lf 7305766425083811184672) (lf 15638249700) (lf 15638249700)) (lf 14630158347)) (node (node (lf 12953329809) (lf 1035953265466703958) (lf 12953329809) (lf 12953329809)) (node (lf 182524098150412) (lf 8781316788803793485836) (lf 182524098150412) (lf 182524098150412)) (node (lf 17249001663) (lf 891813892698193962) (lf 17249001663) (lf 17249001663)) (lf 1117015860944044043)))) (node (node (node (node (lf 1597573) (lf 119857236852764) (lf 1597573) (lf 1597573)) (node (lf 3557138469) (lf 1103463281693196296) (lf 3557138469) (lf 3557138469)) (node (lf 8707854107422429315212) (lf 6493992581253686394892) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3260675) (lf 972891880533196848) (lf 3260675) (lf 3260675))) (node (node (lf 112710479093893) (lf 1008900880974118956) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915728511117) (lf 1103509463866605616) (lf 103915728511117) (lf 103915728511117)) (node (lf 999920078253801626) (lf 7969786154746709934100) (lf 999920078253801626) (lf 999920078253801626)) (lf 3375425)) (node (node (lf 10256777031044682629126) (lf 123151745450038) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 855787295844221082) (lf 828744803935240200) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9003074085041039229092) (lf 8191246163922941165590) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3219847)) (node (node (lf 8117414157133615939732) (lf 136347495612488) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125357547602052) (lf 114361558433800) (lf 125357547602052) (lf 125357547602052)) (node (lf 2007267) (lf 936845490522554404) (lf 2007267) (lf 2007267)) (lf 136351925075979))) (node (node (node (lf 1409392645) (lf 85767678918684) (lf 1409392645) (lf 1409392645)) (node (lf 30239724199971) (lf 127552476479496) (lf 30239724199971) (lf 30239724199971)) (node (lf 14966972615) (lf 114361558466572) (lf 14966972615) (lf 14966972615)) (node (lf 3244303) (lf 1071965575314260038) (lf 3244303) (lf 3244303))) (node (node (lf 1433739) (lf 136350985551916) (lf 1433739) (lf 1433739)) (node (lf 4228243499) (lf 1103509465208782916) (lf 4228243499) (lf 4228243499)) (node (lf 15101321435) (lf 8191246162823429537812) (lf 15101321435) (lf 15101321435)) (lf 3260747)) (node (node (lf 14563942537) (lf 1117015860944044086) (lf 14563942537) (lf 14563942537)) (node (lf 12953575599) (lf 6125039683181291503624) (lf 12953575599) (lf 12953575599)) (node (lf 128108608413863) (lf 8560081968405024210970) (lf 128108608413863) (lf 128108608413863)) (lf 85770967351324)) (node (node (lf 10805829783) (lf 14631403596) (lf 10805829783) (lf 10805829783)) (node (lf 48933166964805) (lf 936857583271591944) (lf 48933166964805) (lf 48933166964805)) (node (lf 206716307046488) (lf 7305703377987562766374) (lf 206716307046488) (lf 206716307046488)) (lf 589835))) (node (node (node (lf 1105927) (lf 14631010332) (lf 1105927) (lf 1105927)) (node (lf 7046733833) (lf 118757322850326) (lf 7046733833) (lf 7046733833)) (node (lf 186922882998292) (lf 8781695091172493295628) (lf 186922882998292) (lf 186922882998292)) (node (lf 3293467) (lf 936857586895470654) (lf 3293467) (lf 3293467))) (node (node (lf 9731940489) (lf 5772050484) (lf 9731940489) (lf 9731940489)) (node (lf 401453) (lf 5682227753418909384712) (lf 401453) (lf 401453)) (node (lf 123710025179345) (lf 7305631311597431685142) (lf 123710025179345) (lf 123710025179345)) (lf 3342687)) (node (node (lf 120407060603027) (lf 1523796) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115557105825) (lf 7231862342004387381256) (lf 106115557105825) (lf 106115557105825)) (node (lf 7047274569) (lf 936839992695898144) (lf 7047274569) (lf 7047274569)) (lf 94567328710700)) (node (node (lf 10805829789) (lf 1117015860944044116) (lf 10805829789) (lf 10805829789)) (node (lf 120410416455883) (lf 6124985642184786214924) (lf 120410416455883) (lf 120410416455883)) (node (lf 2105581) (lf 8560172046994641551398) (lf 2105581) (lf 2105581)) (lf 123151745466379))) (node (node (node (lf 221195) (lf 1008900880973873196) (lf 221195) (lf 221195)) (node (lf 26941055131661) (lf 1103509463061299236) (lf 26941055131661) (lf 26941055131661)) (node (lf 53332287332425) (lf 8560009907512451268628) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260715) (lf 8191327255104513048646) (lf 3260715) (lf 3260715))) (node (node (lf 10403094675) (lf 1117018059967332404) (lf 10403094675) (lf 10403094675)) (node (lf 20669964308) (lf 5903624711100845686792) (lf 20669964308) (lf 20669964308)) (node (lf 15504023779) (lf 7231916392896497319958) (lf 15504023779) (lf 15504023779)) (lf 3342703)) (node (node (lf 1279038238836817932) (lf 12885606464) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13624729795) (lf 6494019600652427411464) (lf 13624729795) (lf 13624729795)) (node (lf 15906676941) (lf 8560172043696106668064) (lf 15906676941) (lf 15906676941)) (lf 1138740)) (node (node (lf 8265006124671624773776) (lf 1026943874973335648) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 114912724082829) (lf 936831195260567564) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577716415) (lf 972891880130543658) (lf 16577716415) (lf 16577716415)) (lf 16643981323)))) (node (node (node (node (lf 1597575) (lf 1116978477548355612) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 1103473177297993736) (lf 125905692565667) (lf 125905692565667)) (node (lf 6375989323) (lf 7305658327697637818380) (lf 6375989323) (lf 6375989323)) (node (lf 3514795) (lf 972881985465417790) (lf 3514795) (lf 3514795))) (node (node (lf 7526974222789667537028) (lf 1026915279752052780) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 6936768500368374268044) (lf 134703463465030) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14832853197) (lf 972878684514615316) (lf 14832853197) (lf 14832853197)) (lf 3506497)) (node (node (lf 10805764233) (lf 14630436918) (lf 10805764233) (lf 10805764233)) (node (lf 12953559227) (lf 936831194992132104) (lf 12953559227) (lf 12953559227)) (node (lf 1892455) (lf 6125039693076896153626) (lf 1892455) (lf 1892455)) (lf 112159246352395)) (node (node (lf 1302559) (lf 136354072559688) (lf 1302559) (lf 1302559)) (node (lf 47833655337027) (lf 7231979435594699227144) (lf 47833655337027) (lf 47833655337027)) (node (lf 2023635) (lf 891813892295540772) (lf 2023635) (lf 2023635)) (lf 105562176667712))) (node (node (node (lf 4630683653) (lf 85767679016988) (lf 4630683653) (lf 4630683653)) (node (lf 1035923583015338118) (lf 1103490769752735756) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 123709085573325) (lf 936853185493450764) (lf 123709085573325) (lf 123709085573325)) (node (lf 3195157) (lf 1044946176573243466) (lf 3195157) (lf 3195157))) (node (node (lf 1695879) (lf 136347495350324) (lf 1695879) (lf 1695879)) (node (lf 11879702699) (lf 118760544075846) (lf 11879702699) (lf 11879702699)) (node (lf 14967070927) (lf 1044949472692207636) (lf 14967070927) (lf 14967070927)) (lf 3457357)) (node (node (lf 972865490509791368) (lf 15435874358) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 864796144299262110) (lf 7010483398720960593928) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9076870068535266394278) (lf 1044936278955327514) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 119857236639755)) (node (node (lf 12819095707) (lf 123151745466452) (lf 12819095707) (lf 12819095707)) (node (lf 48933166964745) (lf 936859782294880264) (lf 48933166964745) (lf 48933166964745)) (node (lf 141303956300009) (lf 882806693175001126) (lf 141303956300009) (lf 141303956300009)) (lf 1026932874287022156))) (node (node (node (lf 581639) (lf 123155772080156) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 1103472079396962336) (lf 1400875) (lf 1400875)) (node (lf 52232775720983) (lf 936831195797438484) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178785) (lf 8191246189211708604484) (lf 3178785) (lf 3178785))) (node (node (lf 10805715081) (lf 123151745466420) (lf 10805715081) (lf 10805715081)) (node (lf 106114751783085) (lf 6272523563778688778248) (lf 106114751783085) (lf 106114751783085)) (node (lf 123710025113761) (lf 6125057705276382412822) (lf 123710025113761) (lf 123710025113761)) (lf 3473761)) (node (node (lf 6862900449933387776138) (lf 1786042) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 141300197630113) (lf 7969732104954111623176) (lf 141300197630113) (lf 141300197630113)) (node (lf 8121032805) (lf 828759099197227040) (lf 8121032805) (lf 8121032805)) (lf 1035922481624170540)) (node (node (lf 15100813471) (lf 125358956118102) (lf 15100813471) (lf 15100813471)) (node (lf 927853687049044106) (lf 7010429357724455305228) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007261) (lf 8560181054193896308774) (lf 2007261) (lf 2007261)) (lf 704523))) (node (node (node (lf 1269899) (lf 12483657772) (lf 1269899) (lf 1269899)) (node (lf 1351106279510458404) (lf 1103490771497566246) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12691792317210438565960) (lf 7969732111551181389844) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3440941) (lf 8781695123058330501190) (lf 3440941) (lf 3440941))) (node (node (lf 12013723795) (lf 14631256118) (lf 12013723795) (lf 12013723795)) (node (lf 170428463505446) (lf 7231790284410349322248) (lf 170428463505446) (lf 170428463505446)) (node (lf 15504007331) (lf 891813891356016662) (lf 15504007331) (lf 15504007331)) (lf 3482023)) (node (node (lf 86322065875085) (lf 123158187999296) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235375299) (lf 828759097586614280) (lf 15235375299) (lf 15235375299)) (node (lf 1957999) (lf 1044949473497514016) (lf 1957999) (lf 1957999)) (lf 123154362794038)) (node (node (lf 2886000675) (lf 15436824678) (lf 2886000675) (lf 2886000675)) (node (lf 130305886871693) (lf 828747003226963980) (lf 130305886871693) (lf 130305886871693)) (node (lf 140753998954686) (lf 972878686393663536) (lf 140753998954686) (lf 140753998954686)) (lf 774704903452196892))))) (node (node (node (node (node (lf 286739) (lf 9150359765465805717532) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 126458870415456) (lf 11476983971) (lf 11476983971)) (node (lf 130306155323533) (lf 8559982881516640485388) (lf 130306155323533) (lf 130306155323533)) (node (lf 2105537) (lf 7969876242132420296752) (lf 2105537) (lf 2105537))) (node (node (lf 80999653353768227677749252) (lf 8486367059599694495788) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 134702523875376) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510733373595) (lf 936839991890591764) (lf 121510733373595) (lf 121510733373595)) (node (lf 3424565) (lf 1044957173300133982) (lf 3424565) (lf 3424565))) (node (node (lf 1220629) (lf 5771952182) (lf 1220629) (lf 1220629)) (node (lf 105016045559963) (lf 8191020976244990836744) (lf 105016045559963) (lf 105016045559963)) (node (lf 1603338648727093284) (lf 8191210135125922136086) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3408249)) (node (node (lf 88521223348365) (lf 5772050504) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042054213) (lf 936845488643506184) (lf 55531042054213) (lf 55531042054213)) (node (lf 7449944113) (lf 936839992964333604) (lf 7449944113) (lf 7449944113)) (lf 12482838539))) (node (node (node (lf 1597587) (lf 12483526684) (lf 1597587) (lf 1597587)) (node (lf 125355399856260) (lf 1103490769484300296) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027448523) (lf 828759097855049740) (lf 14027448523) (lf 14027448523)) (node (lf 3195149) (lf 999906881764573252) (lf 3195149) (lf 3195149))) (node (node (lf 81605370723245044590002182) (lf 14631141420) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707709976289488437388) (lf 134705745166440) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1008927827197264028) (lf 936856484565254164) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3227975)) (node (node (lf 10805747849) (lf 123159932829750) (lf 10805747849) (lf 10805747849)) (node (lf 12684992669) (lf 6493947543058389352456) (lf 12684992669) (lf 12684992669)) (node (lf 1612349146718330918) (lf 8560009910810986151962) (lf 1612349146718330918) (lf 1612349146718330918)) (lf 102265050595339)) (node (node (lf 2080595991) (lf 15435874376) (lf 2080595991) (lf 2080595991)) (node (lf 98531217785703672605851654) (lf 7305793433487435923464) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108019663920054450) (lf 7969885242734605287460) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 112159246352456))) (node (node (node (lf 13221568645) (lf 1116978477548601372) (lf 13221568645) (lf 13221568645)) (node (lf 2617548809) (lf 1103489670777962516) (lf 2617548809) (lf 2617548809)) (node (lf 123159329751184) (lf 7453376395475658784780) (lf 123159329751184) (lf 123159329751184)) (node (lf 3277079) (lf 999917876880851032) (lf 3277079) (lf 3277079))) (node (node (lf 1187857) (lf 1026926274868150324) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 134706148016238) (lf 12819226795) (lf 12819226795)) (node (lf 193520556818520) (lf 7231817313704694988822) (lf 193520556818520) (lf 193520556818520)) (lf 3539285)) (node (node (lf 1269787) (lf 1523784) (lf 1269787) (lf 1269787)) (node (lf 175926222913568) (lf 7969714090555602108424) (lf 175926222913568) (lf 175926222913568)) (node (lf 1908841) (lf 6125057710773940551712) (lf 1908841) (lf 1908841)) (lf 1116978477548142603)) (node (node (lf 1318945) (lf 125358956118100) (lf 1318945) (lf 1318945)) (node (lf 57730333745161) (lf 8191327221019652587528) (lf 57730333745161) (lf 57730333745161)) (node (lf 141303956054201) (lf 1044936279760633894) (lf 141303956054201) (lf 141303956054201)) (lf 123154362794068))) (node (node (node (lf 1122313) (lf 94563637559340) (lf 1122313) (lf 1122313)) (node (lf 102816082649251) (lf 96768029491236) (lf 102816082649251) (lf 102816082649251)) (node (lf 1777753) (lf 936833394820726804) (lf 1777753) (lf 1777753)) (node (lf 3227943) (lf 1044949475913433156) (lf 3227943) (lf 3227943))) (node (node (lf 14027202705) (lf 125358956118068) (lf 14027202705) (lf 14027202705)) (node (lf 864788446912544912) (lf 7453115184498247565320) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 141302345375905) (lf 828753600967917590) (lf 141302345375905) (lf 141302345375905)) (lf 3457381)) (node (node (lf 1286173) (lf 12885491776) (lf 1286173) (lf 1286173)) (node (lf 4765294659) (lf 7010510420318724866056) (lf 4765294659) (lf 4765294659)) (node (lf 136904835916005) (lf 891813892027105312) (lf 136904835916005) (lf 136904835916005)) (lf 12483387444)) (node (node (lf 106113677893777) (lf 1035951066443415638) (lf 106113677893777) (lf 106113677893777)) (node (lf 182524098199620) (lf 7969660049559096819724) (lf 182524098199620) (lf 182524098199620)) (node (lf 1153055660864929980) (lf 8560262118987189125158) (lf 1153055660864929980) (lf 1153055660864929980)) (lf 1035951068658057312)))) (node (node (node (node (lf 1138821) (lf 10469408796) (lf 1138821) (lf 1138821)) (node (lf 15235113123) (lf 136354743648356) (lf 15235113123) (lf 15235113123)) (node (lf 8117504253868195217548) (lf 7305631306099873546252) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 3162371) (lf 7969885249331675054128) (lf 3162371) (lf 3162371))) (node (node (lf 112710479126669) (lf 94563771940908) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915728511141) (lf 134704134488112) (lf 103915728511141) (lf 103915728511141)) (node (lf 120410684874907) (lf 7231916391796985692180) (lf 120410684874907) (lf 120410684874907)) (lf 3359031)) (node (node (lf 10537312389) (lf 13690830902) (lf 10537312389) (lf 10537312389)) (node (lf 105015911211163) (lf 6051207670890045292552) (lf 105015911211163) (lf 105015911211163)) (node (lf 130307766132901) (lf 8191237156723686408214) (lf 130307766132901) (lf 130307766132901)) (lf 3506553)) (node (node (lf 121506572181645) (lf 136347495596104) (lf 121506572181645) (lf 121506572181645)) (node (lf 125358017388738) (lf 855785093397463048) (lf 125358017388738) (lf 125358017388738)) (node (lf 202317522337840) (lf 7231916400593078714404) (lf 202317522337840) (lf 202317522337840)) (lf 14631256075))) (node (node (node (lf 872488965) (lf 8486367050803601473564) (lf 872488965) (lf 872488965)) (node (lf 3691307043) (lf 1103500665089097736) (lf 3691307043) (lf 3691307043)) (node (lf 13893198023) (lf 8191147079233580695564) (lf 13893198023) (lf 13893198023)) (node (lf 3326221) (lf 972886383511928902) (lf 3326221) (lf 3326221))) (node (node (lf 1433745) (lf 9150593961442522431532) (lf 1433745) (lf 1433745)) (node (lf 4228259887) (lf 134704134651972) (lf 4228259887) (lf 4228259887)) (node (lf 1576312652513787934) (lf 7453376399873705295892) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3457353)) (node (node (lf 14563844233) (lf 136354072559670) (lf 14563844233) (lf 14563844233)) (node (lf 11732417495893667069982) (lf 936833394015420424) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 131407277777063) (lf 7453250302382673575962) (lf 131407277777063) (lf 131407277777063)) (lf 85771235688476)) (node (node (lf 6375596055) (lf 119860458340428) (lf 6375596055) (lf 6375596055)) (node (lf 126457193447558) (lf 8191237149027105013768) (lf 126457193447558) (lf 126457193447558)) (node (lf 16712130791) (lf 1044949473765949476) (lf 16712130791) (lf 16712130791)) (lf 125353386082376))) (node (node (node (lf 11074183301) (lf 1035913683047989276) (lf 11074183301) (lf 11074183301)) (node (lf 7046750217) (lf 1103472078725873686) (lf 7046750217) (lf 7046750217)) (node (lf 119860928987282) (lf 8781559983183671934988) (lf 119860928987282) (lf 119860928987282)) (node (lf 3195163) (lf 1071984267011932264) (lf 3195163) (lf 3195163))) (node (node (lf 2214731785) (lf 589876) (lf 2214731785) (lf 2214731785)) (node (lf 16040583343) (lf 1103509466953613406) (lf 16040583343) (lf 16040583343)) (node (lf 123710025212121) (lf 6493974572352735019030) (lf 123710025212121) (lf 123710025212121)) (lf 3211615)) (node (node (lf 102815008792731) (lf 123157785346132) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691323553) (lf 6272631650169745866760) (lf 106115691323553) (lf 106115691323553)) (node (lf 7047274569) (lf 6494001599448057430048) (lf 7047274569) (lf 7047274569)) (lf 864785690750451719)) (node (node (lf 10625756967207516225564) (lf 1026943867054456916) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1663051) (lf 5682263784414951669772) (lf 1663051) (lf 1663051)) (node (lf 9445854497302812229816) (lf 936856485773213734) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 136347495596043))) (node (node (node (lf 79174032212100) (lf 11543150636) (lf 79174032212100) (lf 79174032212100)) (node (lf 837765199679471754) (lf 1103490771363348516) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 53332287348809) (lf 7231844334202947633172) (lf 53332287348809) (lf 53332287348809)) (node (lf 3457321) (lf 972891882009591878) (lf 3457321) (lf 3457321))) (node (node (lf 1812111379) (lf 1026943867054456884) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 8559919828922833928200) (lf 12550824083) (lf 12550824083)) (node (lf 9445746397716005126304) (lf 7969741119849947774998) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3457383)) (node (node (lf 18143888187405) (lf 119859653017664) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624713411) (lf 936839991085285384) (lf 13624713411) (lf 13624713411)) (node (lf 136355080093924) (lf 936853186835628064) (lf 136355080093924) (lf 136355080093924)) (lf 126452897726516)) (node (node (lf 15100813457) (lf 1117018059967332438) (lf 15100813457) (lf 15100813457)) (node (lf 114912724082885) (lf 6124994649384040972300) (lf 114912724082885) (lf 114912724082885)) (node (lf 17248805055) (lf 114361558712362) (lf 17248805055) (lf 17248805055)) (lf 15301640203)))) (node (node (node (node (lf 1138823) (lf 1008892084880850972) (lf 1138823) (lf 1138823)) (node (lf 6778363941) (lf 1103464381204840456) (lf 6778363941) (lf 6778363941)) (node (lf 8707854109071898083468) (lf 936838891842076684) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 3318163) (lf 1044949474571255856) (lf 3318163) (lf 3318163))) (node (node (lf 112711552835717) (lf 1026915279752036396) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304007577741) (lf 127555160834096) (lf 130304007577741) (lf 130304007577741)) (node (lf 990912328639266970) (lf 8560081965106489327636) (lf 990912328639266970) (lf 990912328639266970)) (lf 3408193)) (node (node (lf 10256777044239291965446) (lf 125351037141046) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 855787295844155546) (lf 7231799291609604079624) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 9003056068993060733092) (lf 936859783234404374) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3416479)) (node (node (lf 8117414157133615939724) (lf 123159932829768) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1026932878448541828) (lf 972878683709308936) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2007251) (lf 7969786163542802956324) (lf 2007251) (lf 2007251)) (lf 136351925231736))) (node (node (node (lf 2483134469) (lf 10469572636) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 1103463281961631756) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040714439) (lf 999900281742016524) (lf 16040714439) (lf 16040714439)) (node (lf 3260687) (lf 114362766786634) (lf 3260687) (lf 3260687))) (node (node (lf 1695883) (lf 12482691124) (lf 1695883) (lf 1695883)) (node (lf 7449468971) (lf 134704134668358) (lf 7449468971) (lf 7449468971)) (node (lf 123710025195679) (lf 936859783100186644) (lf 123710025195679) (lf 123710025195679)) (lf 3293515)) (node (node (lf 14564139169) (lf 1035953265466703926) (lf 14564139169) (lf 14564139169)) (node (lf 12953575583) (lf 6272613635771236352008) (lf 12953575583) (lf 12953575583)) (node (lf 131407143526567) (lf 891813891624452122) (lf 131407143526567) (lf 131407143526567)) (lf 85767544340491)) (node (node (lf 12819112095) (lf 123158993305676) (lf 12819112095) (lf 12819112095)) (node (lf 57729259987013) (lf 7969885227341442498568) (lf 57729259987013) (lf 57729259987013)) (node (lf 25233924200) (lf 936845490656772134) (lf 25233924200) (lf 25233924200)) (lf 1138760))) (node (node (node (lf 73735) (lf 1117012564825276444) (lf 73735) (lf 73735)) (node (lf 7046832137) (lf 1103509462121775126) (lf 7046832137) (lf 7046832137)) (node (lf 186922681532436) (lf 6124994653782087483412) (lf 186922681532436) (lf 186922681532436)) (node (lf 3391773) (lf 972891881472720958) (lf 3391773) (lf 3391773))) (node (node (lf 10805715085) (lf 123151745450036) (lf 10805715085) (lf 10805715085)) (node (lf 4362477613) (lf 5903588682303826657288) (lf 4362477613) (lf 4362477613)) (node (lf 141302345490649) (lf 936836693489877014) (lf 141302345490649) (lf 141302345490649)) (lf 3375457)) (node (node (lf 120409073885339) (lf 125356808634454) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115288670369) (lf 7305649318299359805448) (lf 106115288670369) (lf 106115288670369)) (node (lf 8121032805) (lf 7969741125347505913888) (lf 8121032805) (lf 8121032805)) (lf 94563637493771)) (node (node (lf 106113677910173) (lf 15301640276) (lf 106113677910173) (lf 106113677910173)) (node (lf 120410282221763) (lf 6272559594774731063308) (lf 120410282221763) (lf 120410282221763)) (node (lf 2105565) (lf 936857585284857894) (lf 2105565) (lf 2105565)) (lf 126450683002887))) (node (node (node (lf 352267) (lf 11543167020) (lf 352267) (lf 352267)) (node (lf 24741897609229) (lf 96768163708966) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526963769429) (lf 6125057704176870785044) (lf 66526963769429) (lf 66526963769429)) (node (lf 3309867) (lf 8560262136579375169606) (lf 3309867) (lf 3309867))) (node (node (lf 12013707411) (lf 15435874356) (lf 12013707411) (lf 12013707411)) (node (lf 169328347742228) (lf 6124985639985762959368) (lf 169328347742228) (lf 169328347742228)) (node (lf 15369789635) (lf 7305703369191469744150) (lf 15369789635) (lf 15369789635)) (lf 3408241)) (node (node (lf 88521223397525) (lf 1008926176184107072) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161600707) (lf 828755799051681800) (lf 14161600707) (lf 14161600707)) (node (lf 15906676909) (lf 936857584882204704) (lf 15906676909) (lf 15906676909)) (lf 136347495333899)) (node (node (lf 1335331) (lf 1035951074228093024) (lf 1335331) (lf 1335331)) (node (lf 121509793849541) (lf 8559964867118130970636) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040845503) (lf 882806693846089776) (lf 16040845503) (lf 16040845503)) (lf 16644137080)))) (node (node (node (node (lf 1204363) (lf 102265051054108) (lf 1204363) (lf 1204363)) (node (lf 125905692565637) (lf 1103478674856214536) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449731147) (lf 7453232280287582666764) (lf 7449731147) (lf 7449731147)) (node (lf 3178761) (lf 1044939579503476798) (lf 3178761) (lf 3178761))) (node (node (lf 7527046280383705464964) (lf 1035922479141011500) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488486564) (lf 13289062470) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14832853149) (lf 1044936278552674324) (lf 14832853149) (lf 14832853149)) (lf 3522881)) (node (node (lf 12416458903) (lf 123151745466422) (lf 12416458903) (lf 12416458903)) (node (lf 12685107373) (lf 7969669054559328321544) (lf 12685107373) (lf 12685107373)) (node (lf 61029942616135) (lf 828750302701420570) (lf 61029942616135) (lf 61029942616135)) (lf 9060384779)) (node (node (lf 2214846491) (lf 15033172040) (lf 2214846491) (lf 2214846491)) (node (lf 47834058006599) (lf 7305766411889671651336) (lf 47834058006599) (lf 47834058006599)) (node (lf 2023603) (lf 114361558663204) (lf 2023603) (lf 2023603)) (lf 1035933476472012864))) (node (node (node (lf 4630814725) (lf 1008892084881096732) (lf 4630814725) (lf 4630814725)) (node (lf 126455045701766) (lf 108861046964236) (lf 126455045701766) (lf 126455045701766)) (node (lf 123709085556881) (lf 8191210129628363997196) (lf 123709085556881) (lf 123709085556881)) (node (lf 3227925) (lf 118761215950936) (lf 3227925) (lf 3227925))) (node (node (lf 1433759) (lf 123157785346100) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 1103509465343000646) (lf 11879702695) (lf 11879702695)) (node (lf 14967070879) (lf 1071971070456479764) (lf 14967070879) (lf 14967070879)) (lf 3391829)) (node (node (lf 972878685320429716) (lf 16643981366) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1581121) (lf 7231844327605877866504) (lf 1581121) (lf 1581121)) (node (lf 8781695141208057757862) (lf 7305793443383040573466) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 1008892084880637963)) (node (node (lf 14966579355) (lf 125351037157460) (lf 14966579355) (lf 14966579355)) (node (lf 57729259986953) (lf 7969903241739952013320) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905775456473) (lf 891813892429758502) (lf 136905775456473) (lf 136905775456473)) (lf 13690830859))) (node (node (node (lf 1122439) (lf 125354795368476) (lf 1122439) (lf 1122439)) (node (lf 10994466657705893576714) (lf 1103489671583268896) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 48934106488855) (lf 6125012668180596998164) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211553) (lf 8560181070686570725444) (lf 3211553) (lf 3211553))) (node (node (lf 11879456905) (lf 125351037157428) (lf 11879456905) (lf 11879456905)) (node (lf 106114751766673) (lf 6493884492663606050824) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709890961617) (lf 6493992586751244533782) (lf 123709890961617) (lf 123709890961617)) (lf 3490145)) (node (node (lf 8043492070650799079562) (lf 136354073100408) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9445602264933595545776) (lf 8560027915313891016712) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8121032777) (lf 7231916398394055458848) (lf 8121032777) (lf 8121032777)) (lf 11543085067)) (node (node (lf 123708011454623) (lf 126458467762262) (lf 123708011454623) (lf 123708011454623)) (node (lf 981897982156300426) (lf 7231790286609372577804) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007229) (lf 972891879862108198) (lf 2007229) (lf 2007229)) (lf 136348502523990))) (node (node (node (lf 1400971) (lf 864785692227010604) (lf 1400971) (lf 1400971)) (node (lf 1351106279510458380) (lf 13960003622) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16711950553) (lf 8191093040436098662420) (lf 16711950553) (lf 16711950553)) (node (lf 3457325) (lf 972891882278027338) (lf 3457325) (lf 3457325))) (node (node (lf 14161207443) (lf 1523766) (lf 14161207443) (lf 14161207443)) (node (lf 170427993604118) (lf 7305577260705321746440) (lf 170427993604118) (lf 170427993604118)) (node (lf 1876069) (lf 114361558548502) (lf 1876069) (lf 1876069)) (lf 3506545)) (node (node (lf 103914386186389) (lf 125357211287616) (lf 103914386186389) (lf 103914386186389)) (node (lf 1613893) (lf 7010555456314998652936) (lf 1613893) (lf 1613893)) (node (lf 1648378493358686254) (lf 8781695102167609573408) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 126452897726518)) (node (node (lf 11208532131) (lf 1117019166055792742) (lf 11208532131) (lf 11208532131)) (node (lf 121510062301381) (lf 7231817308207136849932) (lf 121510062301381) (lf 121510062301381)) (node (lf 140753462083774) (lf 999900284157935664) (lf 140753462083774) (lf 140753462083774)) (lf 774704903586414620))))))
set_option maxRecDepth 524288 in
private def p26120 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dc13046cb8e161bb235cc70b0d951ac638b86b88cf71c5c33d46578e2e195a309c7030c2518fe381863e8c631c4c318460f8e26183a350c7130d611a7e350869e8d1b1a8434646818d421a0236fc6e10dbd1b1637086c48cb71b8432d46e78dfa1bba35ec6fd0d791abe37e86ae8dab1bf437346938d261bd2369c6930da91b4636986f28cc71bc436846158de2198a308c7150c21002e30a800a8c27184c00546118c22002a307c60f00153eee0d482b5065905260cf81489f1710a47c54f4780c63d1a779c07f1de53bae03f8eea9ddb01fc7764ee78b523b9a2e8c5a90ba13aa60328ea89d7b039475e43db81020f6a04fc07b013d14562d5851487bb02041ee423f80c608fa11ec063047909be03f826e84d301fc134426b80fe09aa2e5c5a90b95046e030811a813b01ec04e409b80f6026a289c5ab0a25146e2d5851a8a2f16ac28b45198b5614622e6c5a90b99173e2d485ce9d2301f4748415f80fa057a0aec07d02b9058e03e8162875f01941d743b180ca0ec2766c3751d993ee60228eb49f6f0384793424380c6090a7dac6050bcd3ece1678f3a9f6315d42f34faf84e208820a4c07501de05a40a4467f88061112112c6fd0cfd064e1ad85e70aea08920c8c1930bca064274ac60d06463a527d6c5790819010602080d51d653d760d4805b05f63d727d5c51107250ece03283b29f530c7c18b4fa781ca1112348c6d30d211936389864c8477018c012823a9f4b03b40894fa3804e0e5a7d0c07d037e3e6a37dc0630df53e7e0ff82cd1e313a7e0ff82268c6f01fc74f40a78c6e029a7cec0e7085203127cdc0e71f3310ac0624f97804a006c08d4f2d9e5a022a7cac2c305d13e4e1a081ca9f2301dc79b4f8f85f63c7230fc6a30c3d1c0638086a10d3e0d1a7c6c64f0d493e2e031853507613e261f1844487a70dac1e94f8781ce3e0a7c2c6a50d671c543594f8380fe0af406243df81020f7a78fc0a71e3e04527c0c0d91efd0f8604083e09eff018c15f80c49ef306a403a8f789efb02c47bdc0c305c93de607882fb1e6d3dde031851d047d090603182409eeb00bc0454f7381620ba27b8cf2d010d3dbe27284468c7718ec0534f6d80ae04527b5c0ad017e0b927b4c0bf017208ea318c631014d3d9e1b683909ecb09c417046518c8a194278bc00b014e3c5c30846778da619da7b1c0c3088d3d8610082a28d571a4c3554f2d9e5a029a7afc04b0516080411046338c66029a7aec0f102253d160318f449eb702fc7a9425f80ee097a7acc2d3068d3d5e07183571e993d5602b80cf0342072c08986450cc13d4e05682e89ea3038c17443ab80ca10a41b683aa9e9f19dc369862c9e9b0afc1744f4b821225c279ac07b01b20a4479a4f498e121a627a3c2bf047519be34486fd0cdd187630e86c49e8b0afc37d4f43889213227a0c8270212255279fc2d906851c2638587088c7318e405346bf8e2e1afa79ec1eb06c53cee21680c49e5703547954f3983fa149411b46678e06199a310c7030c413cde02c80a71e3e0462313c7150c4d3cd6025809a8ce31c543384f3383d60d92798c19f02d63cbe05380891e5b18c438986249e5701ec020809a8c6b18d405346a78e061a9a794c36b08c20ea2793c0451d653c960408f23884e0312790cf1f014d3c7678e80a68c8b1c0c3224f1f8c8a1c0c31a4f1d8c6e14c408946418e26190278dc2cb1e33018c11d46538de2194a327c7150c9d1a8e38986a29e2f1c5431946b58ca61bc435a4f158cba0732335c0d3039619a60538f150cb9058603e81608c8f191c37886688c7b197c30bc7150c7908ae03f822a84db185c335422b858e09b2111c223002608aa0b2c07d01f6059278ac7130c613c4e03182cb0df707fc11d461b8c361bea788c06506da0eba787c01500520882786c0471d593c2e06f82e49e1301f40b24f07886a13a2782c2090416169a778c325094a3bc230ec61d0e1d3c0e04784169e031c1c342c7170d09118e1d184628e33080c01546958d2a1a3e38c868e8d0f1afc38b86d88c331a1c1a286190d313bfe11982fc9dfb1964360c70b0d813bee2d685fa9df307ac27946c98e321b2277bc315062e0bb41354ef58e161a1a779c20f059209aa778c1e7011e065a777c3250bcd3bb616382689dd70b141354ee9898e1126384870b0db5110622080b108913b9e30185cc9dcb11ac2294ee38022009c1c84ee1862a0c6403f8201058e09aa76fc33306293b76040842f06ea0f8276dcedb1781174630485d09db72f141dd8bb49db30c7c18c4ed7815a02c42604ed58c0e3b4e19185e69da301941d54ecf8d5214c637886468a5314a429885a6840b02dc05e802a8407080c10285a69d9b019421783aa9d9703e42274ec983721302763c02702213b1625084169d8702ac05c81f49d8315e42f34ebf8b5216b42e74ebd89ba3aee21584469d730ba475bc0bf03e93ad602f80df00dd3ace02f806e89cf038c1ab82e889c3139c27085e69d63136c26885e69d5f10a41d6c06506da0eb2756c05f01c201ba755c05f08520eb2754c42907553a9e2bc85971d4b129419385e69d47165c1928ea1894a179a74fc2c904d93a762db8e9b8a063a6638386e58e2e1b9274bc5971d2b15e4749c4a10bcd3a46081815e9d1f16842ce85410a760b3411d4e8d85ae1642121c207058a090a745c3a30791) (q (ReplayFast.packedGroup 6 0xc8c1498def186a179c159802f019212742418485072238dc69c8e2308360f940d387169b3b019402f8b93048e3672883c06500be2e4c1258df88daf02f40558063088e3702364c00d0036089a231c463098e1b2436b4e419c82441605e80ab088d121e05e801d07e2121c1ed50ab8bbe42aa881c5a10b4a0842880c31f062943fe24f819aa1fb0d9c1da83a4a1f710dc1d950f989163c2287bcf051e3143d604d809f1d430c847504f4f85563d3a879c37d0b4d43c61598236a1df03fc08d417d82fa4132328c1a701e205a432850ed809e1462875c17f209907ce0f9843f09dd43a61938197201603d478450e783b2436a872c06100be07c409e50e380c608f401080c4a1c3411438350df863a179a86ec5b10bf13b4e3068ed2a1b7128c2774f3d8bc6175479e50d9836e41b217bc219217e0bda86bc6f70b214356193857901320a8a7d1c0111f45434e2d7860b0b99132e25484caa1a316b486450cf810201f424f8494a19b008478c50cb816e02a4040807b0aea427a864c47f0b9d431e252841298db13042ff4c6198da31840b58bdaa173126c85c50c585ea1a34861c7110b71430603d807f05460a742bb90a4a17f140c85ec6d50d1142d6192807b00fa42d285dc21505e61a3438890b6a173020403e84b5092942de2b085b6a16b128c0f58196a167156c28150b185ea42be34686c69a3b003c010822097f301ec03e8d1d18be05bc5fc50ad8c361622855d011054942a615190a7816a02a417450a5801e008411350a385260b9284dc68d213542867dc8364a13f111c209461d8c3a11523b3c1090ecd427605a80a905c93a6e74d85b4a1371c442db420d841a083c2d350998bb2174c17685a7041e0c6284bc077055618e284ad049064e0272307c05b03f2183a849c41f06d614941d4509181e23c7a847c079083a18c2846c0cd01a62b5a845c4c5178542260de830f02b9421e0719085836e0312841c35705c54206071907f8372031283ec437076141ee15e82e4a0f310a42224e999bea0af470a47bd836e0b041a7833c8f5f155c2838e990b6d1e9e3d787a7070e1ef23d7c38907061eba83bc58b20eb186c3864f4f84ea021c7a7825ea0e7194c3158088a0e3069c078814aa0df0b0419e506d80fe0b1c062506b81da03c45e744d389a6062c0fa506982023c2278fc0591e3d419e076816d034e1942832c0530a22089a831c6050bf1418606180b1047a004c759505f837603ec08d4399885e0e62790c1a11e42045a82ec1bd061e0b1c19e4eed861e3bb2175c0d9013d0b8e17580af05c51a6677a8698a0b7129404c819aa0b31114277505786ca3f442795055838e1322829c46908a941463728502a09f182c2f3504d81ea0572825c3010b9d0e661ba83b2871f0e3c00a8398a093036c04f5047809a0fec1b78390a08b1b942805043893a0264820c157033140e681c8454a07f07ac1b0503d893e055c249503b89f200aa81cc6c50e1e16e281bc2d90b2140d627c84f7005540ce2ce849084ff01cc03b82d504fd40c618f85e6a05f16e47a4834483b307a40ec80c4a05b04240ba502b86560d12814c131032917d62fa831482e701d403981c902e5409e38485b8a04b10cc2c2502380f2107c318502180f6035c062501f8022088280ec4a51de20c94062901b80f6065a80cc49d092d3f260e58fc9010d405e02782269f3306e40728f98a02b016423087031d9e0462320c6410c49404e0b78086a02316ac113500f855e0d0431c86910659403606683e500721c5a805c4a30335402601983b9074e187c0365007989e383c1e18e02989f0ee41de8e06988f313c2928c46a00b0b0c801c42d0b0940062bc84149d23122c74844f189e2175c2754fff85820b927fec0871f9207327fdc0df1ff3011c7594ff7835a0bec0894ff581ea06cc0bb815c9fe705740b0810309213fc617280c308893fbe07382e49fdb0b041734feb86f20ddc2d34fe985820d2c7ee435d86e20e421aac35d06aa179a7f3c42907653f9619382a49fc7089c7f0c02907293f7e26184469fbb039c1744fdb80c207040624fd986a2179a78ac6411e293f5e16182e09fab0b0c1724fd3838a0cf27e8c2c1038a3e6a7e7c0f302353ece0e080611f653f360138ed09f9707340448fc98c4e197a7e3c37107293f1621a83b29f8710d41d8463f8c7e18a230bc6170215188621a8ed086e7188431f864506e601b27e0c0af015a0cf27dfc2f30d0a1a5c1a1400b822a14c4005429b85360a642f34fbd86da3b427d2c46102313e7626a84468ca30454328814a85430a8419e4f7980360882150c2cf0bf10a7615085e305393dd60c4809a9edb130c2404f3981e2067c326c6250c9a052a798c51104453cb633b825e86e7042c235811486e30dcc1b885a69d7f012c14d840b013d1a0e3018ebe85fb0bf434786829e531b7c2634ec781ca110a75cc0151d8d1c5e0398f2c8e2b032c79843d380f20f4a389c2b91ef11c2e02e8f388e07107479446fd8a8e3b6a37ac0e31d711bce0d08fa480df019403746f180ca3e72377c1a11ed91bb60398f748dc3013c110406d80ae01b2045c0730115052e03a814a829b01d40a643a780ba0e9a043c073010d0e9602e83a4875301741d4423780b608da08cc0590231045602c8114822f016408b411380b2044a1e8c07907a10226039808884c3) (ReplayFast.packedGroup 6 0xeec1da8bc317962ebc8a28e091b4a17542ec860d1fba1e742228b8b08060b5c15387589c1300740068de187fe0e426d2c12909d930de20084448f73330c583805f186e1ee426a813117311f2605d80ab05c91ee661b805f1b4a2c1a3d3c7a70f720e143e44da582622e5261bccc3160e369461b4dc5817a02ac1f984449b4b0ee41bf80651b8a13546d24dc580ca04c48974c3799862c1c0328063186e13540988e231c5a36b66e083bf1b3f390c3648d9e9ad3007400683950aea0e4261bcc37026204ac6b44c3780ca30dc6d2c1311c6130de1df8da509be138c61b4d3b9ca63fa47044c37986e04c47134d03888a15d42b94c37819e018c0308055003a00341ca83910b5615d41f183ef0806179c098912b1a7637146818e3b186e03c40d391269b4b018c7328de11d0e1b241238dac9987448c6614d9f848e367a661c54308ca1fac05e80ab00be1f1c23c914f0a8611943f587c708f2330c05e80ab077e369489e80bd0156018c3648447228e377a6d2c3b9017a02ac2238e629987150c23287eb017a02ac03287c708f2448c8a14cc185f6395265ad1451957091c6d24c8b80ca018c6eb4c7d9cde0f1c7394b07960e019463e8cb088b31c1c35f845898ff0074006839098fb017c0328b07196a018488284d509ba04f2583c0bd01562c1c1df83bd18fa330465e8f9d198531f65839139160e0ee41de806318fe31f46439137194d31f626a8ca900c61b2463e4c7f80c6322c65586c9048e31fa8abc0bd01561112893c41b1a4705ac6914b0780be2c1c0308af115f6150c8938af5026e2c1422f8b0309ba1f4a893c05f160e01840e3813d224613545814543817a02ac02f84c30a86449c8aac4471605454635486a70a6218d40018114a24f130c232912722a1454e1db8baaa2a3150c05e80ab00be45442238b94a2a304c42a1805f017a02ac8a7c4471781453627a8514a297006400684a5022144368868b72a27f15cc2b884f50a3144c605d80ab0ae615dc17245438a8644fc0989130a2831acc332513fa2820ef41dc913f0a8602f405580630036111c8a4cddf1cc645148a3c2471b5545162889016a283119489380bd015601948a1513f8a8644c405e80ab00ca44fc8a083c70262450e2238e6ea28311948938065026239da89fc3bd077e150c89880bd015604c489ec4471d05150e05e80ab227a150c1df913b888e32f22a1c0bd0156019489d453f8a86166c29f513d817a02ac03291392277111c6585139877244146538063190e44de3649133848e31ea523c01d001a16ac1ca8a46a26302f40559131088e326a898d133025602f4055913108ca449a89ad135078e0ef471951359c5e0efc724513380c2017c8918142a263111c71f512f9c5a44b61dc8e228edf1b6c3b7512b803200340bf81108d9314443644d2380e600bc04486290c4a19143188231022518fe0b7863e98033004691816d181d30060b78169180144a614a82e09e430bec15c8f20a24f11ec23787dea24b15e404c8416a2471194240512186d60f4288fc1a72121447605c801902be3a84784511b8e0e446634282f295e72c9457a8ad102d62bca592d11915ae05b4592511982de05a456a51178436141a31fc0890c7e042a88ac2d91c153b9e2d68ee6a2170c8488551118aee3b52804c5631775361e2bb85e698fb32241238c7c9b0b0c043414cdd85b20d1a3d5c45f19b91ea61b390088ef70194031805f16d61ae66c282511b69119623285ad0d72180c2e5877b22211e66031805f16de361c1288db68efb1df43d5846b0fa51df623484750f511dee36b80bb01560194031805f220a2dbc6eb82e9077a36dc16c87988daf1b5c3bd856722291dee3be846f0ef51b5e36b9115801a006c11380bb01560ba488a8247049644146ca46d78ace1b5a88ac0ab01760ba402f800d0036089c88a910516b5445602f8245220a2e1a888c4650d724442889c245048e2e2285ec5031e5342f417946ff9e521bfa73ccb711cf23622888c0bd017602ac031805f05d2111c887cbc11d13377c73dc24b1c2939e61288db899f7092c67d4e19848e365a3f3cfdd1c311ae618086b88efb1df411987e69c233f747084deb80ca018402f8bc71642117c5dc47d985b21e723bdc7d904661dea6f4c2370c8e04625d2c06100be2c8417d8ba49bb739e46f48ddb0a3e37aa73cce891cf2148473d4e898a461494744510d848a2e32114c00d003615d42bc8228a0b70c9c82d510b893e055c0ca510980ca018c1df824f1bad390605d80ab05d137ee1998def863a0d8a69cc49f0bcd1ec664b8af9049e32023cfc06300be1e7c3d88d87049e2d6a3d8c06300be092412a8b6e8f3f018c02f8bc50eff378c1238dae8ef308cc6eb476f80c6017c5b28db304a2360a36dc24b048e363236bc77904661ec2232c4650d731b5c72044658b5a119c05e80bb0156018c02f85c90602119422382e916de378c12b8db688cb1ae423282330ef21df4231877a8d7302f405d80ab00be003400d8d39044e111c17486b91b5e365412b8b5a8d7309241238bc488cb1f9c3bf879f0ede131c36c86db0dc61a1435c869f05e609141a187d905f6119269cc06500c633fe27a85408daf02f405c84c10c0616a405586d7088e017c5ca80651c5a018467f80bb0156015400e800d0496091c6fd8d9f05d20b94142829104e2))) (q (q (ReplayFast.packedGroup 6 0x1941aa8cb1077a32ea1aac05f16050d4601f84db06aa0d443a54b47898a2d121a8c3511c810d562ef85d90bc612a405e80bb0156111c27683551fb9136e05e80ab00ca018402f84db0e962d1c5c98b9714460ed45c88c37088d2d1e3a580bd01560194030805f088e2d1c7178a9d078630dc7104b478e96018402f83b9077a2d1c7128c37977e13840a1474b80ca1d2c71683bd1c7d2d6e032805f09a23b6a26dc03f09b60d64720462b8c56396c1e38e5e8c570f0c1e28e7689b712a405e80ab00ca136c5cc8129045213b4223862a8f730ee41df83bd1cd918ae55b83b9077a398a26dc4a90bce04a427684db1c8113461de84d089b7441402f834b0c561ee458383012262136a583c05f17811ee6210806300c201541de8d7b1bbe346472b80cf08c21c84790462ba20a01943158c7d060244c2315c4a900ca018402f8b41176e422c58c845d0fa5136e1dd83bd178913461df8e82807f02ec5838cc30f7200fc26d862b07720ef42688b5b186e38fc27384f2986f0ee41de84d1168e136c030805f196a2efc2f38c37028602ec3a84cb5968e02f405d80ab1c4a3f746f5844489a32c9c73584d11cc52d6e3dc803f0c560ef41dc806316b63744627c24b189d2d6e3dc803f0c560ef41df806316b6379c1258e1a96b72c1c3dc803f0c560ef4031801b16b636e48a28e1896b72c1c3dc803f0c560ef4031801b16b645141288d88986f13740948e4696b7092c01f4b4797322aca370c3bd00c63a22315cb070f7200fc032801b0c5631f464586e1078632d472c46e180ca39ba315c7b9007e0194031862b1bb21b841278e768dc300fc3dc80650c56330c5838b471576018c6ec8e2f09a2136c05d801b16b6091c6d3824b0dc2405c80385770ea2179a5adc7b900ca18ac583803f00c6376400d9145048e369a315ccc3160e1ee401f8b4709ba018402f8143007e0f1c1e18cc3160e1ee45a384d109b601945ad8e5f157e2efc2f3806500c63774123862b1b512efe05e80ab186d2d6e01f83c319862c1c3dc8b4709a2136c05e80bb015601942228b5b155a2efc8038fdd1bd70d4476082e4977f01940318b8d849637325adc0ab017a11146618b070f7200fc5a384d109b6006c5cc914508022d845ad47cd88e611ac3e64b8b8032003408847a585ae1e925b0c2d104961dea5adc5e700ca018c5b0835116b52d8603280631c822d6e6da8b55848e36425a3c4db00ca39d471883c31cba39c47048da489b702ec032860d168e2d545ad84db1c212d6e0328e411c192d5630680bb077a1f9c26d8e411c291f9e3f38e80968f018c5a383bd0496379426d8dde968f01945a38e3109b638b25a3c6090c1a0c0a01fc7b919862c1c032805f007e2ed402f8bc10e96019402f86fd00c6006c1da8b6f178a2eac8a28b5b168e18347208245170d2d1e593812909e52c9e00e800d09420e423a5c05f172900fe5838cc30f722e2c030805f09ba050c05e80ab007e111238dcb2b0a870c7c0ae430597760ed45d8403f99862c1c3dc8b8b060a00fc114c06500be28bc51383b5144900fe11483e309ba136c26880bb01560194030805f00aa006c2a18bb7163e2d1c5ae8bad034200fc38d85e71b8a15e42038bbf05ca09ac575841b17122d840658e3b0e2d1c6e02f8b5d00c62dc405d8751048a2e222a1c22909b6134405d806500be150c5ab871b1d621d2c5c1875186a23f723a5c06300ca017c1228b6a8e37017c0328b5700c62dac05d80ab0af20b94334c2451705150e05d80ab00c6017c1da83bb16d22d545d886690bce15e417285428cd3017c5aa85e3227e017c0318b69017602ac18082e90a8709145c042298032003400d82290dc240442a18eb0860b330c58387b9171610045cc8eb1060a18ae00c800d00361b842a1c32702210c162a18b0719861ee45c583e307de100c2008b99060a18ac05d80ab0e360ba4032805f0cd11c6e5838cc30f722e2c2008b991d620064006871b0642044238dc4030ea22c1c5cc840119861ee45c58eb10032003408883270e951c4e2d685ca8c57137426d84d121be1c4c31584d100363b4c370471380ca017c75883510cd32e345c183bb17110c165cc840108060fbc1f18cc3160e1ee45c584dd09b613442a180b900ca018c030805f0036451418290df0c563ac41a4835121d62dfc5c18b6317122ce45898b8515be2c9c22f841b01961c4a315c33f05a218ac19182a68c571d4402f908d017601940308055003609a438d8deb16c218ac5ab8b0f16662d640d08e53083619a2315c06300c2017c01b808b0c5618541228b351622394e0d081d096c3018c02f82ad05562d826f5c05f00c62b641228ada8ea302ec02f801b04e209a471d8ad904e62b72182c01b160e45145cc840108060fbc66187b91716137405d806500c2017c7ee8eb11bd60c7c18287511c4e394c13c8b57161e117c5ae475185b21d42182c06500c6018402f805517062d8c5c48b3916262e1456f81a108be01e420d80cb1e422dfc1838305164e2dd415990909bd72c1c5cc840119861ee45c58eb101763f7400d91450806017c00c800d02220c9c134874b1bd6017c7138e3b1ca70194030805f15d62b9422f8ad29c7709d413c8b4e9c4f1e7416b87589bd72b7c5a8827716e92e6600e800d0b560e525c5c0bd017602ac032805f00362f1c5cc8bb91bd6) (ReplayFast.packedGroup 6 0x64c3e68a4709be138c5248c99153a179c5c5800d00360c9c1108d9c9493137c05d806502622be452487d115352be67ee8a9b84963242523d1050f9b0d4c00080651c5a04c465844b18b9244fa0c9c193096200cc1a98351000200fc05e80bb015601940308055003644bc67e8dc50e2a06bc2228e2b1ace0f8c2bc8407083a033c1358c331bda0acc38b827505ca37e20c9c4b1078a0d4c0c980bb0156019412582471c26428c6d4419380020d4c03285c92262064c3a5c0bd0156340a390c27901151c5627291048cc713d428944b186a20d4c03280011c4204c46524459855a1c521a9c3b906a22a6c000835107720efc1a980630262291c6418cad08b2172425087590496323a22cd105194d0d4e000835107720d4c0988351017a02ac0328445225d0d4e05e80ab088a329a1a8c01d001a0e441a8800102620d4a1e6c06100be06940d78b0c86a70f8c01f845908420d445cc8001095202ec05c80ab00c6015439084a10e9606bc23083cd09620efc65e8c8d177e0fbc20184e509c632e45f58c750bce01e4064835304963c846348c9719460c1c3e882e720b63fca258c461035e130c210806300be01545818af716120fbc2918b010e061aa433184b0879b00fc22c800106a21c843a5846106fe119c2a385c90f9a0f34357870d0b761f7a3e6c00106a21f343904af197aa2bae1258bd88f9b2e6425085c90eb215cc28887cd00c6092c1288c768f9b018c640824718f11d668988a2e8e9712845cc80bb00c231745df84e30bce1d2c3a88c588e97018402f8af100c6092c62b4721807e116421083511732000403180610e420efc3a5910518ba321c0d7875917ca10242058a2f0496324a3accb99220a17243ac8c9322621f34517ce410fa30d647ec47cd80c6321c0308c5d07c602e402a8019094a127409b815f18e60d4c633475980c6092c643474b817a02ac89d472180be02f4055915488b3019422c8cb106a21b4e098800088b30d44000803f220a04c426f806517322efc27185e709ca00740068c7108b20e4226dc0b900323c24190815e88b3017c0328aff00c2316c06781af00c6321426184a9017201541f183ef080632bc5f08079083a00bc1a98c6508b23fcc0b38fca88b3017c0328aff019e018462d8063190a02ec0558055063a0c7c18382e71942324417d900e86a7033c1a943519732000401f80bd01560194030801d001a0d4426d8bbf07220f8c1f7840308b2326467e8e2b186606bc20e844700be01945c980c900c636fc0308cfd00aa13942718d670bce44ac1a98d3688b3136c00e800d07220fbc5df835100be2e64000803f0952018422c8afb162a118488284e30bce44ac24a87d088b300fc26d8001017a02ac03083bf0da634142308459088d1b4e1df84db000200fc03180610d92441422c846119ce091c670445986fe119c23f87c30fbe11642dd44db80be018c26d8dad172913c632584eb8da612c226dc0651c590d4600e800d072212941ff80190222326a000c01d001a00041a884db09d63784032805f09e22e4c1e18e2089e30ef41da8b9089d7136c1a8800100ca017c5cb8e2f1c120ee471244db8002007400c800d09b61284251839109d6044427844eb80320034088806500be13ac57f83c3194913ae1de83b515f9136e1a88001017a02ac030805f08860ffc25284eb09e2136c09e83011d8513c6032805f160a32cc1dc8ca889d700041a880bd0156452c22144db8efa1f343e1435381e2348a1a8c03f095201943a584db06a20d4c737806500c21df4689845d0f850d4e254835106a61df422d87c286a72d6c031801b160e0ee48a44351825213c2000c03f00be0d44000874b09b60d4c5e086e10952017c22d84eb0fa604a45a346e180ca017c5da44eb825213aa1a9c0650dc20b6e645819384963832000c03f05b60d440008193220a0ee41de83530e42092c64a472189522be461b8c4e86a712a40318c8906a6374216dc03f0002064c88284a900ca018c16d8dd9190a0f0c57c8c371b990b6e01f83510002064c88284a900ca0b6c648900706a72be461b42db84960002114c5b71e020bd20c9c00106a2018c0c98dc3049637f20c9c06500c60ef48838dbe80030d4401f80bd01560194031806100be064c5be8b9316ca2c545cb842108b60ed415681af17224414222840315c2050c1f1872100aa07c43ce82d705b61c5c0008f1e832744141a98351007e12a405e80bb01560194030805f001a006c57c8229145e2e245db8b1f08c2111465a85d50af2101c2768e270eb209ac0c98aea996b017c5178fb4845300fc1a9835104511f661dd83c1174d08a62548af9017a02ec055806500c2017c006801b088a08a45138b83163211743ec85e709da15e420387591c4e09ac0c98ae4845302ac05e844509522be402f845b076a30dc1148b81196a1f6630687d8996b017c05d800d0036179c2768579080e1d64713826b15c6064e0c98e3a986f2e645df8fb495f317646d2435386a200fc254806500c2017c57c8aff15f628545788b0508c20ed457e8bbf0fb202f405584470c1a179c1a984ec86a302f405d80ab00ca017c1a884db186e2bfc50a8b05076a2bf47ee8bbf196a111a61bc35109b602ec0558c3707720ef45238ca9220a3f745df8cb59da60b9261bc4db01760194030805f193204f41ab8fdc89b7)) (q (ReplayFast.packedGroup 6 0x35b47f48d76865b0194607806119aa03b40318d53006202ec0558167180219cc6b681ad05720bec7fb8649048e1a446a5832d067e0b8413882850c5a356a339c019017602ac032834b2112356c7b2862d80c601946a981fd056603240398055003a003412f86730cee184c31682470dda093c6a583e3070235e47d58d7085b700fc0c9806300ca092c6a9419383261d8416d803e8ec31d840c9803f0002019403180611c5a375c68980ed1c820cfc1a58cc11ea91dee2e487588ec3064c01f800100ca018c0b3816f1bae312416d8f3519550b6e03282da86631f44198474b817602e4183833c8a870004083806100be04ea275c0b90156006400681830a86026a0c9c1930342018403281a51a2a000402f8107220a135409e4193817a02ac0c9844686e7191407686f3045e184a198c0bb015644a214ccb6100ca1d2a0c9c03f0002041c0558065001a13ac33083310326178c84a840306b60dcc04d847f052a0a642b1913f16c2384a1b9c0bb01560194006801b20b60b94110876086b7018402f813c8327064c067803100ca018c030835b19d629f407683730da637621adc05f020e0184123835b027a1b4e26f8afc86b70194006801b202229ba198c03f000200c432f8627020e0194030805f06b6402c198813d08ce11fc39a87450aca16d438686af07920e0c3178a3e86b700fc00080cf0062197c31380bd01560d6c3698f8901111d865b0874b96aa1dea38dc00d1ef11c5e05d80ab0dc31f4417046d38bca177c2f180650176018c6198c1d04962924615435b817602e4055806500c600640b3816f180230740ae824b063a0c7c1ad44eb898600fc00080cf017602e40558065003207340e8816702de0cfc0c98c0102ba0cc418f830718760d041adc2e118550cc605c816700320194000803f032630040af849b02de30cc0838331177e31041e183c51896313426a85c90e950cc60308065147a017c2f384e30279064e0b4816700ca017c08380b90156018400c800d013a128420181930662057c2758aad06b513ae055800d013a0fd42508065078613ac2cb8abb09aa1242275c0ab001a0274250810700c2017c1adcafd02790cc60328a591a7e2bf41e18d42832702ac0b3800d013605a405c806500c6006414c831f02ba34a41238d2a807f019402f8001017602ac0308a2717262c64076819306622edc1ad8b41034204543228661007e2ed426f84eb0196034c5728b8315fa2be43e8912889d7137c261805f00ca018458c81a1144e0734275816f15fa2b92317c16f0c5d18fe03b81fd0c2118ee01a862f819602221adc06500be0cc409b8bb68663017c03280b90156007400687c308ea114423c8ba707221b4c1ad8331094207d418087ea86b7017c0308467020e04f2198cd6900be019451383310bce0d6c76186090fbd0cc602f806500c22c64076806316d618ec08a86490d2218fc595862f173e0ae417d83308c7f017c032806116320074006839120ce18fc57246d38f860074006806500be11445d3839108ea129436986e100be019457281071682066c06584ea8dc307943be46d3803a00341c8806500be18fe2018bb48327017c0328193176918be05c80190c5d18ee02f806500c22c6405c8019035a069c5cf8b2b0c5f05ec183815c89d7017c032806116320684076806316d602ec05c84eb039a198432f86450c9e3fdc5cf8349067a0c1c0a48b2a89d7019402f816f15ca02e4055806500be0064006816702d21c6c04d43cb82de3f2a0c9c19300ca017c80441938002017c0328061007e064c5a08107079604f2258c035019618fa1e5c5470002017c0328b9308ce0f2c357870d0b76017c03284d51772172427180ab017a11142508061163206840318b6b144e1e1417d8b9f1fd22e0c06984b115fa179c57280350e2d12c605d80b906920cf43d2831f0ec1064e02f806500c22c6426e84e5177211745db403f817a02ac22386e0800302f40558001088e064c02f8b95032600fa1aac05f16890636032805f176a454c5e2403f8da60d52000c193000200fc0c6805f153a13940988af486a312a43a5418d807e064c000805f167613945ca403f948e130c0c98351000200fc032805f034a12c45118afb17262e442108b9509be13ac3178ae115fa06345c5462f8c5e02f4055805f00aa006403980cb007218ec15c82b3088a2e3c5bb83e30112059c0b59089165113ae02f80651726018458a8461084213aa258c1930002019402f84b102622bfa57ec4e315f2179a38bc0bd017602ac032805f00aa006c22283e30af20fcc1358bb316f21074159871704ea0b945c14af9817a02ac2038444896300fc25481c700020d440c98af90962017c3698afd076e2c2423f874a9537071c02f8055153618ec84680cb15bd2a6e1568a9a960310840d284c309d52be626f8a9c942b018402f8b1c89630d440c98001142a12c42f384e3153b04c41aa4a1580be04c450a474b8baa17843a584ee95370acc5ba47cd80c2017c50b8b17076e2c7459184df09c617243e644b18962017c1db813115f912c602f84b1153617942ef85e3001a006c2e482211da60c0a258c5e30962017c54dc131161129263e88fdc948f064c000806300be2d940988af686a7017c0318a1d0f99064e000806500c60d4c0c98dbf026232123e6c74b0bcd064e1a9800100ca) (ReplayFast.packedGroup 6 0x121e134807500f201cc05e80ab00be284c56a8ae7090e3714223830989c6179a134c07500e601dc05d80b900be006400d84dd15aa2b741848269064e057226ec07500f202ac02f800d09d642541fa8b2c86ab190c1aa8632899f08c402f8a2c880f198432e86450c620d561cf8114831b08c411a822d026e00fc000805f080e0d540c681a10b9244c43e48e41227e09c419f829115d200d40b780cb1f91101e02f835b080e0a561ad8137017a02ac22284470f92137c26a84e308fe15e414a440794660edc5124295817602e4055805f00321f442f382e7064e0a5418f815d164a1d1439c84610abe2f2a1adc0bd017602ac2e48fdd2262111c2b982e509be16ac769423186b608c401f83bf077208d4116813700c6101c6ac8d510d92351c1b982511a9d101e1ad8231007e0efc1dc8235045a04dc05e80bb0156101c2678a5f1aea17247ee9131088e137c3e844cf97322efc63f83ff145d101e1ad8235045a00fc203813704960efc6b282470d923522203c35b007e0ee411a822d026e092c6af435b846208d405e80ab06b6137c223435b846200fc1df83b9000208d411680bd01560d6c12584470342033c01880ed0176007400684c309aa138c267840707220f8c1e584dd03263fdc61f8fe9185d137606780bb0156191433081d1048e0cfc1748c310d923052203c1a101da101c3228661039a07440b7833f1fba30a2267c4c30342033c05d80ab001a18b420386450cc207340e8824702ce0cfc04d82e915160a6c6c7440783263fdc69d435b8342033c118803f077e0ee40008031046a03b4031910509aa138c23f835b080e064c3168dd2880f130c06780ab00c600343228661039a059c04e809b080e100c6ea8a7b053644fa1adc23509aa130c0d0800101da00fc031835b1836374c0b78f1503250d6e26181a10002018c00e800d07220f8c1e58a3a846300fc1df83b9000208d4116813700c6184c26784f10ca208c41ad8de31b9e17243ac86c90f310d6e1dc861304960d6c3cf85c9048e1b5a1adc24b0772184c1df80ab06b6399c75f8e1705221c5a1adc3b90c261724364875904963812118c3b9077e13741188c430d92314a118c3bf0772018c118835b1bc508c60b78073019e00c402a800d003608c432186271f5e021a118c1a1019e00c407686f30dde08c4117839d073e3c5a26ec3bf00c613743bf46d78eb23652328c3b9077e018c32844f1800200fc1168235099e0efc1dc813700c613c4328cd731aaa35f436482471a9913c601f83bf046a000407684f1081219440c991228ca30074006839107c600c403186430c4e18bc6108c53048e1b2460b44f1846a08b401f83b9077e399c26ec5c90901133e1dc81370172006426e849b164e128c267815f1ae639946a084610ca1137623f83b9077e13742788e4100c61b5a278c61300c613c436bce171c0a36dc36482471b29184e5cc8aae89e31f443ac8d691ccd13761df83b905a2018c1258de30f320d6e3648dce846b000401f810700c60d6c1de84f1046a377c8728e411cf508d6000805f020e018409e8001020e13c487284dd098600fc1ad80ed046a00fc1de80bb00c6379412587e689e302f40558447007e0d6c1de83b91cc6018c6ef8b5b0d92451a1adc03f00c6017c278845f06b62d6c5b786130fa611ec11687df06021b5a309c03f09e20ed402f835b1756000422f822d020e02ec59386130fbe182427990e50f3a0b642738b868c2700fc278845f0dd90d6e00084f1007e117c1ad910503ca184c39c46ed88f21f0a309c45f0ed604243e1435b820e0d6a278c001020e018402f813d00be2f0401f8001017a02ac27884468a870d1c26686df0d3913c6076805f098613745e38235835e108423084f1032508b602f822d172a02f40558543088d044e01a807301da068431780cb0c52189432286130c6208d408945438a860004083806100be19fe27281408c5b02f4055867e845b01ac1164409803a00342048390845b00fc1df806500c608b48978d9f1b8108b601f83b9077a02f405d80ab00c608b47128a991b7a091c1258d9b1bee0b947ee8293088e137c769422d845a0dcc364876e86e72efc5cc80bd017602ac7ee8445088e0b941ff8ed2845b00fc1df80bd015608b471e829987de1112116c03f077e00040318dc7049638041238da100c234140768065226a00c402a807908360dac11686430e2a35ac37981a106e608c431a422d80c234140318dc7017602ac02a86110c7e08bc1168df11e3a0a140d081ad05c235ac1a78e1e832706bc2308114807f0a64032803f032602f40558f6f1c590a660008061007e017c0838140807f064c01f80650c5a1bb43be82991c1e0f1c709806500c636d412386c91b210a663be86ed032600fc032806305321d841e3824b1bb91e9600e800d07de0e4214cc62d05311df6376803f032618b438a877d05331b2414c478584f2021a3bec62d00ca018c8848ddd0496384a376c03f0dda064a3b0c06500c61d82376c62d00ca018c09b90070dda1d861258dd88ddb019403183c3171919ce72c83c51ce518b61ab8e40865b06242f342db878a2ab20c9c03f0002019403181931ace354c16d8d61065a1f241488672865b01940318d530062303c064832d0c5a18a404382710e3619ce1238d4a8c5b01940308cd501da018c6a986451fee)))) (q (q (ReplayFast.packedGroup 6 0x1c541ff8cd2806302f40558447077206c41df806100c608d46768d1b0d9217243ac8ce3048a33e2000c0b900c200f4116803f0002018c14a803107720efc0d88355079601548828ced1a3617243ac839c80ab0f8c0d8806100c601542f085d7093a447408983ff07e233a46888bf3198e34241ad80730836116467a411387c6018c030823519da346c5fa8cc907ee1b24039862f01de345c0898ce287970d541e58409080a08d21e5c0bd0156111c1dc81b100c2018c11a8ced081628bc1cec24b19f10d5605e80ab003a00341a8c443072208d21a4c4a503350a5602f803d00c202e48828b1c84d305bc3c240b9807a08b401f800104d20a541dc80b9036200c426f84d509c613942618061017a02ac2f386d3177e334c6878bf3019e06947c483ca836301845cc8a528173135427280bb017201841a881b1033e068c0d28ccb0692341a0d8c061017602e466c81ab036233146688349860e0d2419e4351877e1394030806306a2333466d835b0496333a1a8c3bf0772018c030835106aa33a4688835b049633d21aac06100c618b45fb8bef06b6092c5f84351819e00c426183cb07c6455a14ac26909aa1394030805f007a08b401f8001142e2c3459083cd052a0c241aa835115a50d56210806100be02ac006862d212a13ac58b83e307ea2c2c1b38b1b01de05a41e886b502950d46030805f007a09a401f822d052a139426a8b21079a2c3426f84c3000200d4065816f06a209c47fe435180be00f403080631622285c11680bb01561c6c58782450dc22c4a14ac5e3177e1f32134c061007a017c58e803f007a08d40308063077e346c67686c9048e338a11ac061142a0ee4685423182f20272052c6bf0db21332051c035079500f611a8001045a00fc118803d01460292089c62506d6183a052c13700c6017c02a801d001a044c1348b6f168a02941f1839084d3044c5cc813718fe0f8c14a803500c6017c1348b3516da18bc20d836b0c4a0cc635083d084d3020c02f8055014a2ce45a1908d055a106c1b58269035e2d2426a912284d301540528035010601cc076805f00323c741aa82fb0c4e18fc59e8089166e059c8448b24814b00d403980ed0342032c052862e822704dc076806300be0154089862d18fe2b9c56b8adb07c601e420d836b034209a456f80d3055a0d5435983d084d32e6414a4113973204dc076806300be2ef45b78b4515d2106c1b581a10812044c5c38269022a192c35583a90a461dec5e2426980be11845e1912308122e6426b8d690662179a089c4090342017c5de841b00f2018c5b78b9901da015406982ad09b6101c78e846105f62e8c89184c30c0a07340e88d6902d20cfc2f3874b165d028e01e801d001a0e4401e8b99045a0fdc1fc8a2f0145029631486270c8a0d5408a80a5073a044a051c03d07f61e94118805f014601cc57440a3807a08d43d28231045a04dc02f8b45007a0fec1f187a50462017c0518ae8831b12340af40a3834208c400080ed007e018c02f805502de032c31d862706aa2dbc1568b86807b08c411a822d000200fc0c684cf06a2441409b826909e203b426184d50c220d9c01e91570342017c1f183f5090e028c21083cb15d9121e031805f00aa121c5b1811315bd121e0d080ed00c6017c06983cb15b6121c57646118342018c02f8b6917022ebc15680d308c2108478f44f181da02ac031805f001a286459a8b39055a13c488284d5169206bc21084611e3e42341fa909489e3371405e80ab06a7111c184c4df06110d4601f82350462133c134818d045a04dc00080ed00c6017c02a835106a6106c1b584f116d22cfc5c08b9d055a06840698f8e89e303b4031805f00aa00f42788b3516722cf415681ad1fee0bec78e8643211a184431f81f9166e3d7c59944f1807a03b4031805f00aa06842788b7f16c63fdc17d82b90c863c74308863f019607e45ba8adf1ebe2d42278c1a1076e03b4031805f00aa034c2788b7316ce17241a082af080e3db40e844f181a6068407680bd015601541568f1d09b611847ce8ba486a7018c02f805516862db45c28ba10342034c1568341080e0744261910486a300fc11a8231099e09a40c6822d026e0004076806300be015400d835116862db45d48b8503420d9c01e80d3055a0d5432786270c2218fc0fc8b7b16b20d4c7768b2d02d241c21a9c2710516404c5734351845a00fc11a8231099e063400080bb0172106c1a8834906a60cf42ef85d90bc602ac006831f21e90d4e2f285e304d204dc07680bd0156018c02f8415088613541a98b6917022ebc1568461167e136e0d080d31e3d0d4e2f185e5082a02e400c800d00361e9c1a984db060e12440ae85a1064e1376110851886a7041c02f8b2503221cd41c1873086a300fc11682350462133c134818d026e000426e910504d204dc02f84df09aa138c23f8351034206bc5a4435189e2179c1b5841b0176017c00d915707c640041358613076e0d4c5a5835116910d4e031805f0ca20d4c5b9465186d6106c02f805502262a6c57684611601184e031805f00aa2da459f811315c513c602f85db0b56289420a87a689bb106c076806300be441426a86d31462286450e8a1f090f06bc23080d3055a3c7a134c48704d201e405e80ab00be13741fa8a290da6111a26ec269017a02ac02f84430e3a1b4c38f83831449) (q (ReplayFast.packedGroup 6 0x1c0a21dc08f208e100c21d80c48e3701f400b8b68815702ac38d879d0ed51f26012844f165902e603180b909bb2d5418940ab89ba1f24055498b96de2d6226ec9bd13aa11cc4c540bb80fa0084583401d894a15d400e80ba8157268423589ea803b02ac00e40bb89ba02ea5bbd05f023602fc77b40bb964612942ba832114322ddc03d80950b3e17b405d831296ef12942ba8a1916ee01ec04a8b2d16b11dae4e2846f131d007605e801d088e103205dc76b0176099c5ac4b77864216842d2844f0a32054c77044dd8052005427b84dc964b16b41998b330c9610e426080b316490f7e1ef8b73886210cc53e4b6f817609aa5b6c55f119d2da618a831700fe2d525b3c07d00fe0c5a5b0c4391d912d6e19582fb062602e46e14b5986422d540158153160d2d5617682ef00552d2603e807b03312d1e27c8210966f0c5c18a807f0b3e2cda51dca3b16652d16199836096870b5c45a4a199432105259ec4151677036c2234b39857a09aa592c1bf16492cde30383331dee0c5c59ac2c90bf51d860ab832116460f5c2f585ef21321d8477b463d818613020e6c3131de6169a085c10b0c7a0732599c607066617f2597c36f07b92cb62d582ed09f2169a595c1e706c52ca62a0853d164f10dc7684b25817e071477b4b238b5615d47504b218406088258fc6890daa133a54cca9901892c6e22986c10df12c660848836962f08541794b158ac20fda586c8a712f62b8616b8a90846b16c411a4a7d8c0629f2390c31d0e42181c570474b8e961962585c47108f6264a583c319062a0b1c1354b0586560c5a580c3c10776396257fcf430b712bf613282a48ed71dac1354afb85a22a2a57cc4a51e052bd60c282a495db0e241c389828ed713e43b54ae988ea0e1c22945038432140a573c05307292b961c490448137035c04d4ae38b26165429d4ae18666138a56bc24517a92b560098f4682b3056419d84930b3a17f23dcc46b0f712b4e0e3902a957708cc1d18db4939f146c28a838d20751fe63fc89ce87f70c8424e83d502ae18b424985a10b4a3b8418a8519058e0fec13581971532006c86c4aada162414a54ec21b1537446c2dc4a99811e07840cb4a8b838e0d1a53ec5ad0bf1141679485048c5b127c190862c94f70dec87949e588da11dc4f24a6f8866031252fc59d0925296623b810920710276025809c907b11c441e4a53884e13a2524c46d11b9291e24d9030947f11340ad84929477167c35946c5884e0f7222bc68b0d8a115a518c375085e0f72271c4e30bf9212e236884a945f0c0c09d4a299dfa414a511c427088d28661f08427082d112626484490b69285e01383e0942b0c8c3b747b38c061c72000c0010f65265689f851a8fcf0094013826f01860f823e6c0bf01821f3200ec01d0fcd20362d486090bcd1fe623889be8fd7075406247e7817a0f823efc60521b91f7630385f88dd31b1437447d388660b243e6420f841e080428a47cd84de00a41f047cb88da11e44c947c988da27a23e3c54d0b691f0e2af85b48f7342bc22a47b581ca111a3d3d11b0b75186630c82f48e430ccc39047a58ace13d43d246638ace198a3d2c5af0a751e7e0ed830106c11e76238847b130d0d56084879c86a30d441aa479d83920bd434c83468f333d242db4785802a089a3bfc5930bcd1df600d80bb04dd1dee16f82a68e43181c390476f8b52413a3b5c2010a311d8605d802a8ebf11d423489928eb30e3410f85188e973bd417a4745871a105a39cc2bd05d11cd638385b48e63263423789c28e4317fc2fe85b107991c7e05780ad04de00940ae471d8b5a17f238dc47508ee11a44ca4717836607d238ac47508ee23422a4c5492179152e25190e88063152c018426981a609a2051c0cb01451c4e2ed90aa8e1703347a74703835e405237ec0370e411bce1df91528c571ee431541ab83560532377c0e720f1134e0dc84d28ddb0b0484346e1806a404a36bc32120851b4e15a825e87a7106c1e946c9856e1c2a35dc05d0e0518ee24f863a831b06fc0c6462f806a18ba35cc4a522491ad606d909480df037c03746b3863a3b7a081c1bf020519f630187128ca306fc748464b8c063bea308c3fd051a184404f863f8026005413580c307b918ee0ab84948c5b055c309c4930b4a0c62308c0af016209ac01483dc89e310e416480c489d710cc2fc44e38b3e0c4a26bc77309ae1f2c3da807900e60e0c1f586bb0d823b943ee44db83d6436a26bc4d70aea1efa26bc7ef09ae1d7c2bc87be89af01dc039821b0502134633e8ef505e5133e10c90b2890f0afc1204459804a0044113440981ae3dd2203c1ff047d10162d1854087ef164483a85ba879b10cc1648584879707f4878439d8c0a17f21b9c04f02210d461a886fc86b7037c1744355978a0d462688c7c852b158c2b089a48207040c87c42358b4e0dc4116c4fd005506c623b8e9a822714b487d40b9840e3baa02ac6b904962d5201fc52f048100f601e87f90432200201ec215042e2032018d0e10b6d003600687c708e21f0a006c47708da1f4a000c0610002018c01e803f001a0ef46778d19077234341b98cfa801b018402f8063163e2c441da83bb163a2c5c591837316261b241228b0e8003018402f803d045a00fc05c8001001a04dc586400d817a02ac00e800d06a20ee4018806100aa04dc66b405580c2) (ReplayFast.packedGroup 6 0xdbe040836e971b071418a498182aa26024a7c1bd1e112516012901e86df0dbc015447b88f6251423c894e88f711dc23d4b8b81da04525c4c2c704dd2e16165823c96ff118488f4b7d876e2eda5bcc49f16f12dee181814096f311340aa8b790f3a125a5bcc49f14da124c1ee815504092c160a884928db72c145a986db1b05250e10a825888f711ec4a14b0596f22c12221c42b08852de6128824516c92dde5cd8b439c02092c6e34b35825e0642595c099218d2c166d986db16f90dc6178837095db128c40640f781ee03e42d347eb83c21faa484c9091b66093c5be4ae1894a4002536c49f0921282616c858e935717247114989846628224c2c08d032d152e0ec80c5011a152a4c0c44d09252426126825716c921be22583dc8fd30b0c2fd47cb8f96263423989c28f4f1e9c23c846d13211e9e4dd847313111cc61f985e68d43055c24b463f89d213cc25c81d888cb0e2423245eb896a40f22abc60908fe412a27dc3210676053c18a4465870e261213ec5ad1401097619c8b35062508d621f843d018908b610a8a9a817313ec116401d895217fa006c00d003a2814006801d064202e448a815713f502e6006801d116202e400e800d13ae11dc4bf89fb0642055c24f88f305ae242205cc00d0172007450741b18d421892006c321001a24540ab89f9001a06c411a825d08ee0c8448a815704f90976190891502ae23aa11ac00d064224540ab80b9140106c60068321122a02ee0ab89ca801b00344e980bb036222b44f4821b08da2a6a0d8c00d11e102ee05c8a0a801b06c4006825d08ee02ec11a827d9536086c4534235801a06c412e88eb017711dc1908157093e09f42f59039218602ec083869f0b4a06540cc8497038e02541eb8235068909f61908157093e11dc43788e30b72430c383869f0d7e414c0838195038e3d6212ec0b9140206c405c832102ae23e445a8b4304363efc12e82f28363003413e88c91112086c2ab81b084fb02e44c0400d939602e44ed88d90c7e02ec00685570f4e086c44c400d82ae127c2d284970102003423240bb82ae02ea12ec32b0d120c5c112825d04f91bae59580c485db26ac33e40b985da02e400e8a0485db02e44fc82ed06421cc2176c0b912fa22b419082d705da23c410d87e91f7e15241958a070c96160c77b814f13d50bb657680b912fa02e4456832105ae055c478821b01760bb45828fbe86871bac372869f0dee0d0c570858a93d7180c38e8a99098125ee04a83488d0316b43018199032e04a409585ce88cb127c0ab832107ae11945aa42f78ab60bda140c21b222e0a0434086ea846b0cac11a4465821e02540cc40b9864227ac00e80b908ca23ac4fd897b114e0b5c10d899b0ab22ddc2c844658c0616a475084a50642055c53680bb0b4a0bb480c903d062e02041fe84a9097e0ce40cb846503c203125bbd0510ded1c0638085908d371a6c1a142ed85da0c2c5bb4b078466149a54cc6030c9610e438e40bb894a29b419080bb160e0c6418a801b058e0cec54c4a6d897a0f5424a45058862130205cc32113d6007405c850513ad26ae1798547217d141605c898d14da26ac1c2850515db007430185a906422de2282c8a704361412536c6030b5200745bf40b9803a16a4301832101722de44fd40b9871e16a4301832116f62bb4536847516f202e25bfc32116f223aa536c891119e086c1118a6c96f716a4301832112f62de624f857b0bcd2dde32582c904d52dbe16690f696b7014c110469b8c361a6a3b0c5470afa19f453e84670ec12d6606182c916492d262b082d907ed2cde21c84c0964b181c6364b0d8b6217ea570c57d0656192a4ead0270df216224ded0750b2110ee1bf913e803b007421d832113d51cc60ab891488770074190843b093e055c3988ee713aa19f2398c9bd003a180c591844115c22b043af873095c300743018b230b922a2e2208aa0887700743018b23151502e6453843b0d2e1b6426384a90f660cac05c4a8b88820b8c586444f804a00a422749bd803a0c844de89eb922a055c59249bd937a00724eac137205126f63018b2308820b8c4568ae112f926c6169858a93430b544c5c2d9110524561998b368f3b10c41ee463f8f3a18fa00ec01d0f9124262dc90c50e22041c34f8a8b03291f2624080ab08822b023b5c3831dc918fe4b885eb82ae127c19090c52186041c34f85eb032a004c0e38b07068a169419584970c7e0c5a3b0c4a9098d1d161008b388a2f13d428b471b88da26c21f3c4750706114c1f386bd8d7a1b0a2f6cee90b7117ae0ca819901ae027a2f4c01300520e4221dc6bf08a626d41c1899a87f712942ba80950e89099e2528575002a02541c68a18846b0c8418a83170e360bb44c540b985a60d0a030c91508f2242200ecb23094a15d4190801d02ae01842f78315062e16942d182ef00fe125c3b08095071a43b40cc40618aea0fec31d401d964612942ba85ab003a0e2c1c680611d96099c0008b5516b202e4012820f046a15c2133c07b010202a405b909e80c301845918607060502e61908b5516b20c4c2f687c880c3007424080b900be01840a040b986420e2c1c684a516922c8c055848116aa2d6401287c90b6217ac2f685e9075e02e45b4831316ee053c133843b06920c840f080c51c7e109c64e8d011c7238747238e2f1c96370c0768b5b0a4a))) (q (q (ReplayFast.packedGroup 6 0x2b7a13ac27504ee2d42397c7410aaa1cba5a7c9cf0f252b7627a85b10a8127be18f82a2880b167c20249cf80fe01f435d49c580fe01f47d446bb863a0c5a0d5c6bb1f1a06aa3f8c55b0fe126fe56e8b4f04f22dd246ec575139d2146014802705e11df62ba85128e2b0a94153877d1f0515762ae8c968dd70c9c375431987aa12cc248410b8b32177c18c8792807700ec2d4810b0e2a2352085cca3021611442d585a910a227bc10c85ab0b52141c4f74851807611dc4f4447981a22a3a01dc03b03ca214446e8ca308f22712472d09b05e511e601d81e510a2237423c8109106923762d488dd11a900ee4df803b0b522376472847911991c5638a88dc91eb23d410b887094d323bc10b886a8f5f014c7f1403b88ce041c01d813d0f5e417c64a48a98432085445447af937e11444288ca504321eba52bc2190a0d26fe651810b821626fa4e2c5b70e0e1a1408582f2937f16ac4df85a91d3a271201dcca3007611445278ab51e1a2b0a527c5ab0b5215ca085c5ab137e086446a403b8076042a366c5ab008a089c10082230bbe176c0208fb905451a8e35186cc821716a4055403b88ce17742e984c309e600ec0858fb714b9042e0708f2700823acc5348a39005a0484065816f0216293a01dc4c3194616ac2d4803b195e01042b98aa714820484065816f0216295a657c5ab0b5215cc53145079e52141a375c7830dd5187e30f8bee98b30fd406d8c58995707ac2764ca9834a028a5c5c1ad171521462d48850994b16ac65288de90a323942d489c502122142652c1091099328e2d585a90ac2156c4f74ca19b8e341417d8e1e928719bc4a14bb386662a643d9864b063a181c5d989bc86f70dec24483e0993b0ccc1af421b84363a724d5ce671356398a64cc2651db1325e10c8e9c8a2b15dc28a4baf88722eba5c6c1bf17192d7e64b910d16bd325e64b824b048e366264bcd8b04a236ea648c5e10bc6065a00dc0290042006c009832109b931d653e8fd10c95042e07681a1021521ee43d821910c52ff66488c7517f9146e2ba851a81f303d407c8492992b177c2ee8194992305bc5fe4c8f8b0a10e42fe4c8b859209ba644c429076132166428da11c0209146e34c85990a094c1248db2990b36341268d8298bf181c5d685fc981b13a407284ec97ff2ffc0b6816918192ffe5ff816f1a41302e62f8be08f17302c5ea47678ece1e2a635cea918cb00547594c5f98e205ac6324c0b98be05ac6354bfd981605a45fe4833876a11444194c7582da347a634cc7517d605ac6344a0d8ac22832641c16f02da349a63fc215042e23d263ec045164128362ad8551141931e686680c498ef092c6114c6d815e1112633c325032d081e103852f0479316e2d9857298b3109c2224c578a56169a629c2fb022d313e017806c988302b40608444987f109c5974c3b80ee01d45fd43718052009c1b84c37808a089c11085770a2530ce0708447008211042138414985f1824279485b902e08cc42d4c2b89ea159c28a4c29840e0b1478c4c1d884a131a17fc05900b60bfa60dc49b096a124a60bc2cd0481294e2598a5309211e762ea866286fb1684249849706fa1e725a1c06712122d0a290c5250a4238ca607c1b300fa0394791432d836605720c5c18b06592fde2bc82e28ba317442234bf3835e11745c54bf1884243f25f7c41b06d60e925e5c1af1f49110e07084d508851ab635f86ac979342bc82945498432152218ac1570b4a0c522fac59f0b3a055c81e83210be92efe2dc87110d3e33725ded05506c52e9e08482f4972f1c842484b458772399a570c47715fd187630e85b48f3f182c3cf4269806a09a24dec6071689260604c8ae08d43127c35044db8c1a136a3acc5790eb11bf606686fc89a7035c26946e181961b822afc6030abd24f624f8980924715dc5cb490f80b63c82485c0591e39104602c9150881f10442f0840e91ff06845c5478385be0b74062471d8c0a126c5d3456586660d8c16f89148abf16b42fc82cf0e39137e2d885830bf511ce4de90b6806311cc482803108fe137c49f403180622ef4302893d09d911ce4918473066623fa239c55f060224fc485856508e61e0c018860506c60b441fb4783863a23fa2afc55f006218145a288fe8f0340142ff455f8f0624fc2b08783127e157c384c6f90e1216da2afd0371209137e3c0860508ce135426f89191216248c3e187070e1a1afc30d876b121e157c74688770af22efc2c985f9178f15f42c447838c0a43423c0c0310c0a2ef449e84ee806318143c18781177a00c449e85f9073a06dc1678bc7127e2f2423f84e89793039479d4bc7806224f41ce81b70c0a17e416781f1120a0cac5de81c70f061e040f780c5085a13a4233902e9787098c18b493d896a24b2018c5ad127e07c448285b1127a164c5de81c70c0a15342db87110d3e3d6443b8031177f40c447f40318aee15e449c890f00620e2448c4bbd893624b25dcc3d509212ece1af8baf858642025d6c337066a03125d4c605066a17ec1618f3c974f12d42774b45863a2d125d2c1c909911dee046877a974701ec0408414974301f4040849696fb18ac5d68b7d17912e7e1cc8fe708192e762ce859f020914e629c85a697330c940f5900a972f13e410e8514841f083c1374b9382aa04340cc4b91836e064218cc07d00fe0c625c7c5d90335) (ReplayFast.packedGroup 6 0x9aa20ec2a9004a3c6420e44e18a6e14e220ecbd500322f94159c2bb17da000c21682b286a72f740d68bcd034609d608f8bd084db039c001805f04ea09245f68eb3002a09b45ea83531d522f821a9cb5f17a200245f481a515be2f3423086a884db039c56a424985863cea036c2451f6e2f4a019c36708460ed428e83a70d56188c019824917a201b45ea823701a32d345ec406d80660d9c21183b50a3a0e9c355862304da2f64068806c84db0ed401982491eae2f42124c0cf00d908de5af8ad101ce28dc5ea824717b62f4c273908305260a3c061820b89c2111a0fcc2b704bd0746161858480132c24070842b00be000c0048beb002e03140e881f9059a06720fccbd917d6161c5f641d1885603840018beb002e070e7bf819d833a2f52004c0e10856070c5f08b5f17a2017c001800917b209d40628f7f1fa20b0c5ea8bdd17da068c56f8bcd08be1aa2004cf0d1f6e038421581c317c2017c0018bdf06ce0ed40048be3010203145ed820716be2f440698bd302422f340d0845f03a2108c5f682cd15ad074620883a48013070c5f08bdf076a081c5af8bd101a601e420d8bdb02422f340d0845f0011070e5f2862101c231920cec249049a2f4c7dc8bd8822f09b41e5400397ca082c5ea80ad022e2b440018beb04923c9c5e94115849a2f52001c11715a22d7c5e8820b17aa28dc08a8bd9055a034c0014115818202b405f82e51fba111c74a8c408007082c5ea81c317d207440ce807500062f3c0dd81bd179a2f7408a82fb03f1070e11b81c3179908de0df8bcf038a2f741058bd505f63d740fcc64703f1074621081d117c107e61058bd5022e2b447db8bd303f202fc11b82450a3a2f6c5ec87511fba1e7c2b8419d822e2b441058bd500b60674053853115be2f341a98be9038a06fc5ee8f5d179d0d4e08b8ad116be2f441058bd5022a41ac0de8bdd06a6243a08ac11715a2067408a835388ba2c2208bc20b17aa045c5ee8bdb1fd22baa0e8c425083a2fb46408be2822f31845f5820b17aa067406080ad017e0ae408b8bcd0376070c0da8bcf17d22f4403a80cf06a62f6463b86310cba0742318c20b17aa016c0ce908f0c622f8c212842117da2f84640c375022531de19f8fdc86a7082c197c24b17a907467ef81d0822f082c5ea82fb033a030405680bf146e0cbc7ae8117179e06fc1258be9048e2f6422e8bdb17a63fbc3a88be705260d4a197c20b17aa0bec15c819d017e1924348824b17b23f7419f832e98c3082c1278bd498a708341374c3181a603445e88b5f15a1082e05f8f19002602b47598ad1015a02fc78c81ff17a609445ec82e915a22f6c1288bd906ae082c5e843599e322f52105cc3117d62b4406780c1015a02fc51b86fb1e3209045ed8bd3002600a410582090a3a14d4299852f04a2169c5f08bed17b2108c3d48bdf17ca3f743a8839106b20b9474b8446986330c45684c3f850a0b92618cf6904aa07fc5e941c18382046a60ccf4517a5302e6328eaa95ef14741628bd7057e2f641668bed00b20aa484b86d18da215fa333caf70889001e0d6805905f6001431a8f370cce001c11b4005800600146f44c0997c60e645f04bf988c22fe2354cf0d17be03847598f2718122f4c5f0824515ba2f6c5ec86a91fd214c46298bdc981300547548be49803017c06f80c497fb01dc15a863485670ab41598bd91f0e2f5a155c5f717d9081e15482ab055a0ac45eb8bd5040e2fb25fcc11b17992dde5e9825317b12dd60148ed096cb3b440588eb296c70d5c5ed4b5f82662f6a56acad51d650dee218837a96a7161c5f54b4d848a092c5e98ad116873edc5f24b0997ce04e45ed4b0587de30fa57bc3ef17bd2bbe1288bd295bf04845ed4add8a4a0d9c21183a895b70c9c046819a95b3398c1dc8bc093df2ff463049c5893e2c124dfccb707ca2f92484c5ab1d3d155603b85548fe3012408847b180a204423cbc5a906062a9a004cf1f082200241d2478b8f1636846e3824717351e2e3c5824f04922d4a3c5cd8304aa2d923b3c47f0b951d763ae876715be093456d4767849e095c60c475d986231dc577475592122dda3a0c1390e5d10163d884051612092c646410182020572202c405049a2bda397cb5f0e821e5c3978b5f0e821e5c5a8474196be094c12a824916c51cbe1268b4c8c9b03c4326472980263f8218dc08100fe01f418b831b0bca169424b467389463ed200bc561002d155615a890a880b093c12b8c80804715e47524017802e02dc0118ed084e7008c1d940b58b3e168c29d40b38a8e0efc339401784e61d743aa8547049e19f420280b50166005c05b80a918f201ec03e8131026e0644394807b00fa1d9c3c544058a8e19f41278755002e02cc05b80a9016a31e43a0807b00fe01f4098813703221fc476c84050aaa1cba3f8c0b50152003c01082e10fe11d5600b80b3016e02a405a8c790e82151c05a80a90ea91d063a087928fe308843cbc24f04ae09546c0475d84e61e5c3a080b7016a02cc00b80a90a8e31e4181875585d22d0a3a0c333139d15565fc878b02d205b4604427384e642742aa8793066627122aad0a704e709d413942779802302a13ac0a9001e3aca139c7f104ea1e4c139807b00fe15dc4f74273801e008411082730eba15543aa42758fe202d401085471e322b72139c07b00fe26fc13a8ad904e6)) (q (ReplayFast.packedGroup 6 0x5c02f800317ca10b408a414d820a2fb40048beb002e017c001801917c904660708be4822b03141668114820b00245f581050a3a147c5f08be501c2302a082c00917d604140ce4117857a30fa082c10500122fac243840716ed04160828be1084600245f58be51e1a2f7c1db8367074e1a9c02e857d16be2f4400280030a7e045c08d8bcd1e8a30a478981a117b22f5c5ee8c3117f9045e2be8009020a14fc614800917d62f947868bd3020a2f842118bdf076e0d9c1d386a50ce203845eb8b7703f60afc172827103f10416298800917d6005c02f8005020a2f64126825317aa2f4c02281ff00560db41bc8c36820b00245f580170006037c0e140eb8a6a41841d8400997ca00241368bd8801300240708c6a8013081c6188547007e2fb456f8bcd16be2f440048be9084a06845f08ead08c2004c023841117be2b741b38bd51eee0ea2036cbd703462ff201fc06d01c22b440758bd917d60cbc057803e80db03ac5ec8beb085a000c0828bd5049601b45684105859a14bc87140eb885a28dc07382c3088a03445ed80e71fba1f442bc82e481a3111425084468033039c12440078df62bba002c0270a662f840828bcf000a1064210841b04c22fa2002c00517d2001c0828bcf003203445ec8fa117c903460d5801f969a2f52003c01f03562f542998be1046e2f3420e80eb029a2fb4292800701a22f72075c0c3003e06ac5ea800517d214cc5f08237179a03ac0508c3117ca2f6432382c3057a04645f68bd70c92149408b414d803e06ac5ea8237179a107407582cf05922f745eb81ad05f63e4200fc1ab17aa00145f4853317c208dc5e6800308be2f9c00f8c3102b62f945ec80c309aa191c16182bd09822fb45eb8525079645040d3401f8a662f8411b8bcd08be2f9c0028be9020a2f3c00c801f029a06840d68bd117ba08bc7cc8be4845f136405780c31d920cd40aa871681a30b04068414d84d608dc5e681ab17aa09d45ed82ab17ba14cc5f0845f17ce04145e78059083a18cc338822f029a2f641a5905d17ae097c13882e2829b092c0a642ab846e2f340d58bd505f609d611b8bcd083a03ac485826b800a2fa40828bcf004e01e45f1823b886208ea130cbe3047712341f041ab8d2208dc5e6823b057e2f6461882cb17ba06b457b41a7820a2f3c2998be1091a0f4c5f1415b8032007c00180c7018a10ac5f24005800a2f541358bd9186208dc5e681af004a08fc57b8f18800b08dc5e6800505f6069c5ee4005969a2f642998be102b62fb429281ab046e2f340d78461083a03ac38180051e6d069e0d38bd1169a2f642998be102b62fb429281ab020a2f3c11b8bcd083a03ac5ed834b20ba2f5c03b8261019e0d6c5684261835e118478f41a7969a2f642998be102b62fb429281a7035714cc5f08237179a03ac15e82c117ae2f7417d82751795069e11b8bcd034e1c0c5f282fb0c622f720d3c53317c2056c5f68525169a2f6411b8bcd08c210740038bdd17b60d2c7a8415b969a2f6411b8bcd035e14cc5f08461083a03ac16185391e3e04145e78027004a01dc03c8bd717c610cc137815b07c104162998be1046e2f3420e8075034e2f64618810517d210845bf4105820a2f740d582aa829b04e45684105834e2f640828bd5046e2f3417d814c834f06ac5f68019003e000c16181a70ca603120d3c1ab0a6e2fb20a6c14d186204145ea86ab0032007c0018419018a2f940708622829b06ac5f6810517aa08dc5e681a701d60b3c1648bdd17ae09840a641ab820a2f5411b8bcd035614ec5ec8c310d521d4456882fb0cea2f7229dc1ab0a662f840828bd5046e2f340d380eb057a0b045eb8bdd05f61b2429d8664835714cc5f0810517aa149411b8bcd01d6006400f80030f3e031c0628be50856109c5f481ab17c51e7e0828bd501a208dc5e6810517aa1d445ed82fb17ba0d2c7ee8be48ea314cc5f084230d551c0e2998be1046e2f340758019003e000c06380c517ca10ac2138be90e062f8a082c1050d23009411f4105820a2fac29786908d5708dc5e68075034e03ac20e890a8d2314cc5f08bed084608dc5e681a700ea016420e80eb04d62f6461886330a77193c0a64105846e14cc0a38547020a0b3411d4105973a02d429d85a1020919d61608aea8cab02c47684647846e2f3400c801f00063f440738bdd1efe0bec5ea45339f9a14c62148be484eb191c1e5426b857e08ea130c6550d2219dc0fe82fb0da60b4c7dd423784d608dc5f682c317b20b345ea824b15be2b4211bc67504d603ec5e7807501fe03f420e8a370a662f6415f8bd504c209d456f8ad1049e2fac11b852917c108de5ea805b084618cc0678be5046e2f4213ac26104d614cc5ec82bf17aa016c07d8bcf0cea01d420e85310c662b7c5ed8ad1019e09d2130c26b0a662f6415e8bd7057e2f540fe841d0ce20982299cb4d17aa2b7c568802501fa03fc51b825717d608fc2998c568d5309145a18bd28ceb09ac06180fb179e006400f819f03522f445ee8b5f0dda0b2c5788ad08cbb2f64329c0e717c909ae1358bdd04762f545f28b4d17b218c67f48bda8c47092c56845398032007c00180c7018a14de2168be48a63108c20f8c0884d703ec5e781a9065608ec5ea80fd004a09ac5eb81fd0a621b4c5ed827102422b44123894517a514c607586750ca60532135c26f2202) (ReplayFast.packedGroup 6 0x178c1be85188c473d0408246198392042430c45d78b3e16642d28c5282c7058c24b437981ca0de22c5c49b14a514de01285368acb0c943bd4533817e14ca2abc41b2241070e2ca81c28a87039c16243a58c1a0e9229fc0df15a90c6624d83188a7701ec7c040c98192313a29cc45b17e107ce25081f284db181413641bb80e630ea0b2c1bb02c914de0088b788a670cd45ac4531863a24520acc4bf02b107ce30681f289fb3b341d584128463035c1184125891a0492208c04f0e310f9e1f38ad9077a0ed45d543e79cde39641e18bb48387166c2d181c2879f0b2c120436b8b6a1c1c35f8452820b10441e788f9020a23c446c847711d6230c30e85b5020e1c3c36f84cd06d6232408288f1038e0724885880e879f180c46784fd0a62234c46c8383020a23c41b588c911d6230c1f38453079e1afc36c84c7099a12a40e4863b101d14c608285a90a62230c28fc51f001914c6407836b1192041447881c909fa0b642a144fd89fa238a28fc5791d4113f608288f108d223621b5c7710eea0dac47c88c309a30c045d9448b8b4a1674599848b0d650dae1b588e3020a23c423886070ac216d438786df098e12a42ff833311850dae471810511e211c42be836a898b181c18e856488fb079c1b2426b8c0e09aa218c5af0f4a33fc7cf914c883b1b2c37c858e8823158c46743e18b5a155a1e9c1e5094611fc61741198c1a128c192905702310f2e2508fb4820b041425a88ea875341dc2db43a789463be2082c60502090e962518caa871315e481842878b56361a082c287020a11fc47c4105850e04142be846706d7233c5b687c3215a1c32082c5b3050e119c2fc90dd0b36238c47b81050f8e1c1c38686bf0d5e233c46c8e8b0ed60dfc1c388d311e60d662b8877c850f0d64276828703e22322143c28706b213a42768c0d0ee21dd41bc836b14fa23e21b5c7750ee20d6460684ed09d20de486e836b020a1e621bcc42d00c90dae1ac8ad309d90a1e3d985ff041623e42be8105050d0d6624d88ea86a72e14121831282e304240b8432f893a15d41eb838b08290b162168446856f13f413742b5854e0a7418f8c8a856701441ca42ab90a23faa135c26b0bf909ee13d82ab08d2223a155c27b11190a86199826b16650a660e4870084b344643368258851f181c18e8c9c850f1c242c4427b88ea11bc449427588e216e2139c52f182d09b62d884b90b0217e2135c60706c20d7c5d785fa82c705740b181bf092109867f58ed084bf0b2c7e94249804a00a42f488dd072908e60268fc6846f105c24e83e1081d08be21084c508b60e94351847c841716c42fe4207854217f2024c197009206520fdc04f009606620e1cfeb075d06ae25b89c4829700e4065816b20e6052a0d3c3890a010676193819482b71a6c2c540638102018c1668a6e829b0204218907e824b06fc28241198c1a0c9481f4115864a0c740ae41058a9a23da068c4d104f5033e2bb8518817b15e4006406d8af22caa032c2cf2109017e192836280af175c5c7403f837a2e42019c3f520920054362401781b20a1c83d40098606172409e4003800619740048ad104a2092c00b8bd303fe2f5200fc0af1e31005e00180af00122b441258358800f109c14c400589aa3aea001c003003e2f9400282cd17da000c5a980071f162f82003c00915a2001c001840715dd001e00282cd17da0b145eb807705962f7415480c3000608e400b8be305322f7c1b38006802f2fb45eb807706d6001e28e842318620024568805704a22f4c5ed906517be0ee401983a717ce1a9c0928635035a2f32002c0030012001c568400397ca2f64001801717d60014214805f17aa00fc22380d10dde2fdc171800915a2091c5e9828f17b62034181405f857e14d4871403f802e0014214803f17da000c0328f8317ae0adc06886ef07c6017c08283f308022f8c5ef841f06d20f4436886b6800b017c00b8be1000a2f9401f8bed00da111406880bd07c6108c0048ad1020a0fcc2008be317be0ee41e88f85074d02f61b583670cce2f8a036c0bd17ca00145f0800915a204545f1829917be0ee45f08017000a2f9408a8be305322f7c1b3803f17da108c02f800915a2015c1d386a70c6204641748bdd17a20af4067806c82332f94002800915a228dc12382e317a60a4c147820a822b2f8400b8be5007e2fb4211800500be0024568836b022a033c5e88119074e1a9433882e905c60af41388bd703fa07e208cc00915a20ef422384e517cd045603c801717ca00fc5f682bb17c2108c0048ad100ae18c417482e317b60af4138835317ae18e40fe8f2c817b3d345ea400597c2030c08a82e9002e04645ea8be500122b445b18bd1019e106406180bd016e015c0028003007e3e6c21382b317da2fa45f181a500f218d43538bf9212504667bd85e50bc230a47a282a4822b030c172841901860024568805704e20454174828905262f5c5e9807703f62f6c273834b17a22f7406781a3056a18e433b86d2822b030c1748105946e1f445ed405f80be2f5428e81051f2a2fb42928be107322f943778eaf08520b8c0689000820b147400b8beb020a3f5417282c10c9615c2082c2dd002e017c5ea8be50a3a000c01f8bed0a4a2f8421482730de1017e28e8486802f0024568824f04aa30645ea4009801205345ec4009823204145f6800917d6))))) (q (q (q (ReplayFast.packedGroup 6 0xb9e17382c10586180201fc057040e00fc2fe485190a20982454c8f703b2031406d900a906b0c0447c42ef8666181c5998b370bf50736328815f05de0732278c3a509e212ec41a463f896a22a2278c4a30c7d000600084f08f5300043d446f980021be2378c0010de10a8600082a08d97000436544118002104233ac0010ce923e60008bb286f300041bc411980020462135c00104d50536000814c8493000412448f78002439a05cc001017123ce0008f248033000400c406580020192375c0010dd523c6000903491c7000462f48dd800231d226ec00109b923660008c788f0700043c148d380022eb2467c001181d1fae00087ea86df00041b74235800208d22a5c0010a9523360008b54919700045b448c980022372448c00120d91bb600086ec90df000481041d98002076241bc001203920d60008f9a818b0004062402b800200aa3e4c0011d1d1f1e0e48f588f6f072466e463f8002181431f47a7896a306c43784948e6b40cc34346a19fe6125230cc00109b600640e945ed85b216322a6c5791da9133e00085b104da317a23ec579142911265728734858f09bc64582c70bf510260268408868715e404c82a4862b000413583370f521e0c23e42f786460d92164c321062a1a8213ac98d04ea266c1a187b3096a267c3af899b04ea0d0c3d984b5133e12a454c864b05ee26342248967128e0b242c285670cfa3b9c082833b026e04c488588368593266c13a87b3096a267c254864b131a11244b389470592041419d88370642055c18b434385ee2634224896704ea180c4cd8947065604141a1899f0c3220dc190849f050e00321a1c2750b5a266c25a854d0d0d0bde08289a3068609d4773867d131a266c4a381370262442c58c82f6868711244b382750a8e133c16c83428a9b00043db82750b5a266c24d847f0d9513461908d3886770424268427593521f2c224899b04ea12d424085ec84eb266c4c687a70a9a13d42d889a913260cec105839d0c0217544cf857d04ea1c1c38686bf0c36114c1bf85130a8e16222a6c9a9131a11244b3899b128e269c3e3854d0e1e187436f81070f9212a425a899f174a132441b81c722151f264d489a70a9a1f1c386861b06761f24240857115991f2622489671336251c302849b073a17fc2ce859f0afa12444d883cd062622423d3c9a9128e268c14a85b50c3a1c1c0838ae5020a260c54e810911221b5c41b4465931e11944d245ed86062a8a22ec3212081116e00084b521721b2c343433b88920c0c3d3894706760cac4cd845b08ce26a486185b90d3e1a3438383450d7e071c22e85ed154a120424d871d147e046c52887c908c22a7c7668ea9089612423e4c8cd106a2e9c4c345ed933612a425a85ed133d11764a3910b020e0bd422a88ca88b72a8c4cd845b096a02aa22dcaa3128e0cec4cd8aa51326117422d8a51153e417c8778ecd09311e9e22489668d0f12d483144d188aa1a1c5d2441d85b2107458344498f4e112425a899a8893266c00087c90f4e12fc25e84a9128e0ccc4e7831d0c0e267c26889a9161611242da81c70e0e0d8c342878311222c5c08244d1800213444a347c98002251c3e485b10542158418089a88f93251c3e4800109a30ccc4e784d08f931f244d448b796162bfa3e4c54d134d1e9e4a383330c0e082c3d388b711521f2245bc7b3133a15344cc47c9928e0ccc30387b30bfe082c83e8a3b20be0c742718243015612045648aab15022af452a846105f6241a3d3c9470666181c2ff857d0f4e22dc599859d06661ecc3908491093a1f2245bc7b3132e26444ce847113a91e9e4a383330c0e17fc2be87b3115226743d389d491532ccc2ce849b172d225625a860509d918b6000862d207a099437848938aea3b1239cc0e30e71223e0738f7e911b041c11441d38c1a0c9479941cf898e1624254857d0fb902860e980a1039d1ba6374850090cf091c67248298dca133a408c47115fd203e19380990af20a9a406c3270aee2bb23e8c60516191f0e0f3898485430c741998b6705411ea65d6826a8a832f145a28e72816b168c2cf85a50a822dbc05a479f858e175a3ccc47710cd1dee1a484a50bc6105a3bac8a914d11dc6628816f1af51d8614a8aa68ea330e40b78d6a8e332d940098718852b156c14a47199e32030c7684717872a0e442ba914c8e131f7419e465586da1952381c3b71cdd06b60d081ad1add1c06039807918051556076855486270c7c18946f98b4e1bc622686f0833b0794251819c8de3112c01546ef80b2017467b4555835a1552369cd7f1af214946ac46d19fba030c337458d8b221d842c646cb8c0a0e74276837909d11b261b987b10a311ade02582268d5f02b405784b5067a17fa355c43307b913c603f84f08d5306f418681008d4b02bc06190588d4702b406084468d370ccc348c31d062506be0d281af19b519de02c805b19e1007e00f8eb28847108c3d446758bf62ebc2fe416582ca0642338c1910336127c4a74165a1fe0592337c0e7088d19b613d88948aaf155c7c28bee8ccf181c199805e84b719bc12d4665813215e450c465d864e0c7c41446538ac616420b0c1bf02c1192609e8eb301be038470a46479e1a30ca31cc0dd1e4d05a66418c1302d2301a31ac1b7040d18ce2f285d908523c1a318c8b71022042447d417182121d2c0b8437d8bca) (q (ReplayFast.packedGroup 6 0x12f41ec40b798a60a72054c07b010202a405b8ade8cdf3df433748998ad21f02279c38f109513b627984ed01ce10ac22247d9848e377a315c90f11320f1c1e08baa860b2df431587d9060905ae13b8af307722ffc001896d02d6318a4bec9bf194d25b663783b918e1243e44c8e6707862f1247dc027072919c602b867106c522667318bc1078a3a0a44ac4370fb920c64188b7c8f03234c3c0488d8f4e09d2425c0b304e920ee73c911316ba092c6cb43d987b21262253c40f094d20c67548e828e8b0c2411a857a8a830a143a242059fd6081413040b381661502182c62b06091f1e0738ff08f832b4c72147a79c5a44b45ca47a39f8641f453e47a189361e9a38dc56721a51bfe37f85908e2338d46e485231c9d08a609390a08437009c0ae419d82aa00aa0cac2cd0bf502ee082856111ca08540828561033a08a405d88050212226205dc105033a1c4410d8561017616dc383868515e2181459140bb833a04142b085b70e0e1a145788711020a1584114810709460794190910b032a02ec4da47118e2206743d081048e23067408285610b6e1c1c342800d162e1e8a10dc5610b6e1c1c342819d020a1c4438d821b10be2e9c4eb421b8ac216dc3838685043620145d388988e371e842b08229020e16dc383868503ca442c57785610436229a388c19d0e3604143d085610b6e1c4434f800d0f82217c45887c714091f062b0821b0f4722b44028a5911311e862b085b70e0e1a14578471b92fe067444485610957086c08242b180fe01ec854419d895606742b081050e3608a41588623063e0f2a38dc105033a15842db82290e0e1a1438d810915d51c6e42f86398ac216dc38386850a032aac08244cd89362252255c19d056212ac26685610b6e1c1c3428105174e0bd431189cb063e181442544cd833a0ac425585770b5615842db87070d0a041417a88550c46181452344ab8ac216dc3838685020a0bd437284ab174e2baa255c5611076217c42284510a01112602082a68563067415885610b6e1c1c34281050e1e1b7c2248639169111265d389d31386072423884cc8563067441881050ac23d2c114419d8ac211242db87070e221a1434f819d11f604120cec4ab056215842db87070d0a26740ce894b02ae26d2255c2b10ac216dc3838685133a067405dc5610b6e1c1c35f87cb0f4202ec4aa42b18ac216dc3838685133a1c3c36f82b10f4626dc3e0871b095626d23d1c2b10ac216dc38386bf0f4627a43b5899e8f4715842db87070d7e11dc3d0c4530cd70e0c13a44ab95b2252a158c44913a6270c2388b48834b162426684c70b22307415881a50cd511262b08975095625f40f28449111a416a224c975095625f419384490b5615dc339444992da25d42b0897f12e211b422444ab8f461e840b3856108e216d4386870f0c361b7c26684c70b1206942c884ab056219aa46bc605121d23564f288d508e2235a3efc4b50fbd2bde2ba913f0a352236446810495e32c5c43e4aef962e22c2575c9d715570864179487f85aa21fa39cc80f0e720d0a4a3c6b906de01b2432c219042e219241dc83b10bd232604680c485d742e417541df8936077a41ec333128d18b6867862c8f870c8c3e14249804209223cfc76711911aa62cf86a8874f18341d3445d893e117229bc0270a6d1d9e27b8aaa8e0301d4380430b86161e7a326c6090ecd06a60d4864c8863159c2184249802609223a0c741190913765b384dc8c7318e423b883c9077158441d844910892b960de84948d5316943548c1a95bf111c20746358c6a0e7256ec1eb09462e6407a8c6695b3127c885845d038e024c26484a90c59294e0568a5291ef17542ec829e85d712d413686050fbe160c47b429185220baa524c5b108b50186030847708e224424f2c47714911e063c08362828710ac216870881e705140798142816b166405a47f993ca1fe256bc9d7140a296442f44b7893a05620efc1df096d027604e829e95ab16cc05546f381ae0a8a354c4b50d520e720e6c1bf039902ce05986f317692b4e5ca83bf1c590f2e2d585750795243e4878151096a081a568c12b02620d8231ec0bf0c792b261938286957b43ec7e285f895570e2c3be4aa58096013c0cd4aa389ea33fc1b68b28953b128c3068eee94df1bc42484a158baa28524e8c5771da5212e24d8286896f12dc277471b88ee1c6a41fc9d1107e11c442549d188ee11b42a989e69097154c4e8483f8aa6270231cc84b107d027604e82a2827f050431c813e94d302c406081f494ab126c2f3409f8022027a529c1d7064a127c0a88a518092027c6334a3b864a43fa51bc36d164d1ade14f86b7054508e620682390825286600880930ce128562f084f293ab10a413049b1838a03124d3c1ef00c9116e24d845a896712cc248831909b60f6436249a588721baa4d1c5830b0203124cec10705ea04124cdc4a109e526661938997813212940cb49938c1a07ac02f411983d642d408c83a49323323c2fd498d8b6202e42d34987815e3ada35dc1e703ae3b2400081570d7526167ff83609307181c1a7867492cf30d471b83e51c45251e3c988d2922b12ec2c285fe921f253c78484bb0739242e2fe8b610bf5241e7848c668a9712e425d83350a951a6634c8f5891f70bcc17a8213020e23ea365c5ad0d9629f247dd05b15f6203a1a1c3270685) (ReplayFast.packedGroup 6 0x11c1ca44b38b3a12ca26ec4bd177112e650b8f08829b0534275425d8c0e0c9419984fb04ba2ccc4d285fa895710d421b85fe88f712f42c090dc88230e94208447381c22be2236c10f12f50dae85a81eb0c1a0c9426d81f3099e10f43c0421b86d60b7410d43a580521e121b5c1eb216a0e944c984cd0cce152a041c36b01063c2220ec201058d1066611852518990f6600e80ba862b112c1ec41df8c1a077a15dc4390d750a3e1938a18843742d427841a78aa210720cfc6050d5d052e0cf814a8217086c362401d8ac20074085828f0666069c18a82df0f7a0aec2c0846c8577005c147831506960aea18ac28f034e17cc199810b002e158400e83250c0e4304239858111a60c540f3808d083228ec14e812d1852316c3974473851e069c00b8561003a16cc2b583350b0a10b421b81e3064a181c1b2847309e511b61998337064a234c03e807b19221c5215dc5610b6615ac55441a7851e005c2b082bb0666069a20cc32503ce159404685e11922066c07a894e85770a3c19983370216005c2b0801d064a181c2d9849f0a6e046c23682df0f7a0aec86e84bd11a601f480d42bb8f7a0d2c13881670ad60f3c3c986771ad62a9c6d08dc71c9e34143c183f70576068420c8289052e37c461c8077006e032c7b8446d8ac2007424f828f06660cd408583250c0e430423685b121ba12f446985650f8602342ed8103016d11b614783cf0b66005c2b58561003a0c9408590c1093e11b446984bd0fba16742488a31084e15ac642872f08e704e4381446d86660c9430381e7011a2b6c1b2829d171204c4096810f00520e5c182428f8ac2007430384cb051e15f416883a8874f1614647843308721674536428f802e1584303801d0996042c16e828f020a15744fd428f8c0e17ec2ce85ff093e12fc25e8ba10dd5042e2b0801d08da042c23d8607099642741618f6b00320b9406c828f001a2572147c325074e2b445cc410b88da005c2b0801d0c0e294c24f857b07ee165c08584ab066a17dc2488433018a11cc14744ab8c0e15ec1fb810b0b26294c19284cb04d60b0c00c82e501b2260c4a48a3b020e0414862855d0ff111ce1928c0d0c3204c4454446d802e158400e846d0af611cc23dc33312b911ce1928607099617ec7b58f7d0b2619cc592446d802e158400e86070af60fdc2c98687051f00340b3833f051e15742db870d0e1e186c36f87650ec611ec0d288be851f00344b1415f94be1f7200ec15f08da18e400b832315ae181c47790b708e61c3438782d10c361b7c460858906660a3c2be836311be11c400e446d88da157446184b902bd11b600b815f095611b425cc51505a212e42be83a889730ccc4e786070fa217fc48a84b90f0512ae460863f11cd057e26e815f0aba16d42558333063a181c43590b70e1a1c3c239861b0dbe0b442c4828f06c615f43cc801c82bf13b40af84dd0b6b12ac43144ed8aba137600b84dd216e28d4383868509d9137643682d508e5057e18e83330c7e14c428a8f6b02be009400880271672137228ac333063a181c21d446d904625444ab846d05fd06ae85a84a3096606aa141c2d5050513b644b886d174e2002265c1e300bd0fde1928d3886df0dbc53743ed8c0a17e480190da828b01543348b56813f04440a24083813e020a1b5c1eb09460c9452840f781ee1b220e7c5710a29020e0f584a315ba241a00bc0830176005c2bb85ab153a2b5400b8577010602ec1f685610b5616d4386870f0c361b7c54e836b019e166c0e789f886d70fb44e5837f0ac20daa1f6c0170aee020c2d5849f1daa02ea00bc105217621f4041800d017616ac54e81eb0946183419283330cce13b45688b99002e036434d82e50b3e2ea217fc1090c39020e17f803105fe246404182ff020a2964499408385fe02ec2b085b31026205c23b85bb07da0fdc38383230aee0b44358808285ff02ec17f84cb139618fc4aa44cb820a15842db87070d0a2e9c05d82ff0c1a16ac58b8805064615dc52a885485ff15842db870f0dbe1c3430d80bb05fe25544e98607066611cc2c4831d05a215f41b185ff038e132a17fc1050ac216dc3838685174e1c1434782ff0e1e1b7c386861b01760cfc42e874308ee069221dc1f106c50fb6082822d10ed020e153829f0106010461483ed08761cba51ac5b70e0e1a1458b4a23837e03124f4c60d14a9279624d849280db3f74247806c889f113c7824703871e15bc3818274860b09d41828fe70c5609d24ecc42d085617fa390c1250e4119a602a866916d5222e16c888a938b2a1454b824b1469270e1c58af68523012c148499f8c0e0cd426f488b85aa222a14cc2d9053125364f98a0b08d2276a264c4cd133e116a00ec607038e0d3400e84c89293126c25a86050e3a04dc27446e5823604f20d3c5b70e0e256c372894d034e25224dfc33702b9245630380bf01820cdc48a4665894a19924dccfed0bfd22662af858488cb226413a4385870a11921bec5e306fa146403e88f0832b08f45c28194845718dc11585fa936f0cf44c849ad897e27124cfc59d1fea306a0d5c1ab01890c2618484d507e61242423c46b108d18ce31983b0933b17942f18417082a1a8c07088f292db29a43da490f94461052381c7031602243c73347039d061c0c731490f876a39ca1c2c38513b20e0c1c389b8870b0e141c389ac87b3))) (q (q (ReplayFast.packedGroup 6 0x6264b28ad512822efc4b2417d80be26b42528ba302fa0c840c482071d7a105a0bec0c502a634e42d4817d09be15ac506879682fb16a444882c10606435454380bb111501f625a8687059e0e7202fc1e30c0e017c2528ba304ba0a8c75184dd07ee0c943b7880100fa0d8c41e8473052a02562b98a3314ea094454a407d894a2e8c19286070efe17dc30382e511a61fa202fc8010c0e176c2bc836b0686147c2ce85a10b4a08ac111805f1ed63df484e834b0b3a260c15f817c80bf01f42bc88010686181c2ed836b0a3e088c2ce822b089a112c192805f03c60d94338812d026209d414a8573015620c202fc59d0c0e01ec04780950de2440c0eb85fd0bf6017c25f84bd059a21ba0ebc60711a611ec1e7407d8c0e10744cf847b09e201f429d81e703ae236229dc32506020d9203ec4f10c0e107423d899f064a12941a185790bb60dac28f807d0b3a3dac4c1817d911e14ec41b817d0ef513c63038325094a0d0c2bc85db06d6147c03e88010446167411585a50b420d2a20ec325094a0d0c2bc86070bb60dac28f807d1002088c2ce822b0b4a1684333834ba20611b437c417d82fa123c2074343900215e42ed8343015e0f54111834a87ab09042d890f686970d0c0578ef1011e12945d089ad09ba10740738c01081e0f5c24683d514fa1ecc1a58ee7022622321eac80107aa0d2c2b9878a87ab181c10583d4883b0d0c19281e7011e0d24400860706ca04b439783010ae50d0e2528ba109ba0c941a185ad06021ea21a1c4a509ba26b45d080c50c0e234c26f85db06860dac2bc88010ad6283412e841d09e218e44a644f18ff2283a20ec41d100e18e44b1441d890236c21eac6070bfe074426543438bd6147a151c6070686203c2bc89810d72159475382bd135a23ca12ec801064a181c2528223013215e44c08ea709e21dfc1ea89ad04ba1e0c20e82a28a4b178c2ea89850a49166653c85218a421c422c0c30f171115165f98ecf0a71052e077814a8973034c7c9419381da064a208c3b504e90fee2078fad1e5503261de861f01910cbe85284108623144436d428381fa046a133c16f1e2a23fa10ec5110f5d083e296858483c3180c2d68a7d1fa617ea0ceca4d0bcd05562d486030a3d054e2d5858080fb01f403d868082831724707412984460b8c6cc40fb8b5e172a040c8cd0bad01b62d580230102416c193899701ea0a0c036834321aa087c10e89470da20a0c03690d506861bcc1938081132e01f47ad821f20b603d410e8947111e03ec47887990716260404c832f00323b742a28767101a15c2036c0fb0102416c193899701ea01f404c85ab00da1e641c5832f130229ec18887cd20d101b6040905b064e265c07a807d0506203c036826711e2033c1c5802b04ca0502036c80f057a0c9c040899701f60a0c2d5815700da314a07dc08120b60c9c4cb80f500fa16ac2ce859f0b361d64094879f0b7a03ea0a0cf5b1e1104a6040905b064e265c07a807d0f321d9c2de859b0eb2167c2ce85ab01f726342b840818506026425283270aee075407d83fb0d72431c040838b0252066439c821d0f32054c0aa819d0fce030c7a890d4825315dc07d86b907161294040810d097103ee04d81e103ca04a407d84a50aee191a094c1e5094a432c1418099064e15dc09481990e721e6433281530f6a1b44061820f21a903ee0f0881703ca12948658099064e1664086819901f612040a048178506079425290cb03c21ce4332c099094a0c9c2888799172619920f0c1e103ca026425285770716152a38fc0bb12c912e614187990e71067625c832f03390a0e25285ab0a99089658b82150d12089414143e787ce09d233bc6771039015602a883a812312d42bc84a10c0a165c2ef859309261a1c2fe81bd059e0c6411a80910e3e1c7407182a28ec315cc3b041b183620222409c42b136115762ae887084432a941104807900e31fc4594807843223d2401c5b31386005a400c3250b56181c2c047dd8c1243222ddc5af0b751e9627a85670b5e2ca437d80c3059a3b443d247d18aa20b541198943162d1f0e16c82d511091eae5a88d91077a365a3ccc21f043a00aa2f2c865118e0854442435b8bca178415282a7057a0d6a3c2c27304bd020603d808108251d8e4ff8233125d1c0e38183b7078a2d021b5c4b506d51d0e819845a8e63214476846af8b561aba33bc109123519a6296907c861b0c3483443f187e21cc202ac67700aa1d0c122866908be2c423a1cb5708be2c3a02ac05504a2092c3d541b9836e06e43d946778cee117c66f8867162513be83782c11ea5136626c832d13c9098613089d509dd1c1616c887e84bf192c12f8a7c8e0735c41df8b3e8de7030c7b946eb94f61b12374c23310051aee00888fa87b729ec1ed46af8aea3a4a347c2c10c9519de3348d908ccf0f3c60b864a8c333f0c83e85f88bef039c57c45bb8ace1732277c43509dd16d644c8a7c8b33248c015821f0f3d13e62bb84f9043a146204ec6f30139026e2d486030045012e025809a8b0312947d8457b90c204244ed455d9136042440340f181e2052a2a5c90f088114962ea85e306c914561c780b288db0c940f1846c89e711041c7848109e513f676684fd082913ee13a8ae90ab21ba2279c3850156398a278c599004513b603e807f00f63244152431989422e8418c80c489d7) (ReplayFast.packedGroup 6 0x126c25a86870b3a12442cd8a7d0e3a051c3029059000e0d620afc4b514fa024402586050bfe020c343859d183606f482f849b09221c7419c88f302a30384517414d895e12b41cf84251cf9051e25a849b084e10b439a40918122012c38e84cd096a181424d8147087a049c2ce859318360c240a685ff037a0c1c826414d80961c740a3849b096a10f42da84cd012204bc07c8083200a16141668373044d051e048804b0e3a051c343842d024d051e38e84b509361674248813f9d721b12093c07d0b0a1a1a048c04b099a1c7404184b5093602442ce85930bea124460d842702fe0c24093819f0889049e025871d093612d42ce8491084e18142f98c6d074d045651980b3957e0ee455a4091809601f425a83ec809742e425a86050936012c04881e902ee306c24a859d00fa05340eb4091893612d402580f90106181404886350992167426c40918096019424d84b501f2049c30280910b3a166c2488c1b016613a446783390bfe0f342718b050bc63ae4364856b060902ce095804a8123012c095845a80cb126c25a90b908fe1b2a025c04b010612d4302849b00ca1ecc1ce85ff0b3a124460d905f0366024403180b3141a00c42b58ca081671ecc181409180ca12d41ce859d0c0a17fc24d8491086602bc2c2406583de012c85c84b50c0a126c048806506f210dc274847f129204d42324091836e012c04882cb06721a1c2ce8c1b20be126c25a8491073229f4025808303ca0cb40598133017628442b48598816702cc2728b7a82170fbc7d140b384ea15a435d80b28123126c25a86870b3a12441cc8a7d21721814062831911e6162c09a82750ad21452025c083096a181424d804b01c6042c143831f0f7a17fc16180e3010612d4302849b03ca0774812809082173f5c4dc4091892a1244350859d0bfa0b9c1838286809716ac0e38083096a181424d804b0e86125424884e5028e06cc2ce85a5089617f41038abd02ae0c1c52a86af017611fc09b8135022a17a428683530ea9012e04184b50c0a126c0258a7d0d0e17fc1cc859d1836417c0858090822b1e9c4c788d102e220e2048c605060619fc048410b83ca181409a84e9119e0ce419680111d59012e2198585010612d4302849b0abe01f42ce859b0732306c82f804b060602442728b05027e033a048c4e9026a09d42b887c0809710cc03e859d183612d42af859b0b3e0b3416783cd0c0a012c1ee8b2f004e024427181e50659024600a80271e1e0df2025c083096a126c1e5857502f60ca451f804b01222c141ac4091896a181424d84e9129204d4048404b8096102428c4091a17212d424d8893071a0dbc5a385110ea9020e0f88083096a18fc302849b0e3a0544048815f0bfe0cdc41e81f3021502460a8871d010618fc25a849b012202b40f9810b0f4102460d584cd0106024425a90b90c0a133c41e88e30f660d8c2ce8c1b03a602fc16681150ae225143a041d3896a020c85c84cf0b0906ae38e809105863fba0a8c71d096a18140a88993073a17fc16180e70355054638e8083107a133485c8335064a181425a83371152039c0e94083812212d431f86050936030c05880c102a21c74213843d13b210b404186a082a3181423d80c10162030c04884b50c7e126c0f586a1084e10cc0a684e90bfe167426c834d069e00945c28135128a1b6a048c4b50c7e42e4302849b06460a1c20e81510862024424881df0182109c219815d0e3a17fc012801104620d3c5c484590539086e2b08a1083bf054485c809103bd054620e8605064612d431f90b90436136c0a88417066a1134454878303a704c40e944739af235d41dc8b4a889b126c2598142812318fc24d80910a99077e24d84b50c0a18fc20e843109220c8c1ee802702ba0cb405681df099e1e02218c59d089a26fc2fe441d864612d4302849b183612540af844b1d2e1aaa20bc605132627643c143d984160e9c2ff43d787c60f621b5c43511290d2e3038dfa86871e9461540fb8ace03ea085c10b1fe50cbe4d483a313e50afe33b88bc854713dc28c425d807a1dd40e485e4844f0c0c36d4097863e0a9c47b809704ca00aa041c709010606ae2ce81aa842f032c0668d6483f716ac4e841e78aea16ac036800d153a02ea0ecc23314f1062e27a85131f7a10c20c4c663185610c40298f6682fb085c43440f189420f6202fc18902fa129402f83e3082a062c25f848d03220b8c05d888b06063f3c078418b894a105c02f818905c605f45d183e30316124c0cb859d0bb217f42fc8fb301760c0c44580f19bee309c6ae8cf301e234ca0c5c93d094a10541eb8417031205f45d1805f02ce0f8c0a880c50552062c03e854a83170b8c2d883b301760c0c08d888b1bee309c6798d5d1bfe37e43778073019600e40d084211e5d06260be84a51746017c193806d0132260404d899707ae055c0a8848d0e2a03145528227040207fc86a82c3058218042d883b30ad6283405d83031b8e1484508417d894a2e8c02f81c702fa16740eb818b03120c9c4c087390912123c0fd862d0e3d062e2528ba30b2e180c0c587eb082a12242af41d780fa07620c4c05f001a06220bec1c700be12940be85ad0bea075c3bf817b183606220ebc5ad038e18140c4417d894a2e8c4d680c500be01f40be85d30c06075c03680990e721164197845d0e3d075e006805f038e)) (q (ReplayFast.packedGroup 6 0x1e40b981c90cb2196c77a869d05e62e9c1a3834504260b4419587b30f120c7c81882a7090a120c2698d2480e3001c04c807500e603e4345865b00e103e60038ba713a5026601987f50c061c9c2d4807900e61cdc26b9031093a1ccc39d872d0ed60e0c0ba4071a05a274a019c7f5000203e4038800d00ea01dc08180710132049c0dd80331a61049e30185ad0455040e04c81250f66157c0de833c813301c430185ad00ea01e403b8099045634ba04cc0710132180c2d48183030a07ba04cc6030b5a01e4039807704563092038c07900e601dc0388099029e040c0938c250e021ecc2af894f004a09ba093cb730206026403885a9038a06ec2d6809b0f66049c1ed41c58206053c04c87d314f9040e0a7809900e201d40398077020606fc0e2870117f61f4c32541038132053c03885050b5a16a43808f0920d2040c01285a7098201cc03c8077184a030c21c8435056e07a43f9414f82aa01c40398079042e01dc61282650e0216040a7809913d5085e04c83de83d3311c11e8c1e81330c9c2d4860303d101c619385a90c0607a43c78603042e02642d4807100ea01e411483df14b508a60468093064e127c0ac84d10c5a0a3425e8227862e0ce406242178c06061419385a903df135c2f340f983de0c9c07c41ef8ee611fc0f780f8841703ec3e141ef8c1201cc03b83210e9a1e243c3878d08d607bc2d780fb0b961e442a38387050107be19087870f1a01d403987f30c660e8c62581831a85000600083e10fe903e626b8aec8003000407c87e482eb1af41f440f980e20c0447c878e800307bc0ba87950c0e0c74199848b0fc2082c3a381570bea40f44d683170bf6000407c84c484171ddc03a80730f9e0424514902c82eb05d42d6830105421d920f9c073044905d626b85ad0b52181c1fb817506020a84393417580ea01cc0f9874b02e907ce2d6810906020a843c441ef80ea01cc3f6810503de1cfc4e98109205a1f543d686590d8206aa0f7c5a90c0e0c940f4c4d71a71077e24e854c83bb00340f589bc83af3d8415341d38056233464c41cd9852121c14f417d815e3d8a0bbc17702fa237a0bbc21902ed06de1a88f110c5506ce2008440835711ac22a416387ba058a0cfc1d902ff0f3c243835e82f71bb433a4177842a22720b8c2d9105905ae296862114f90586161868e82bf3c6478d84de82bb0c9c2f08af482a30bf417a414d89462b220a3c70308e5050e36b800c827f068c25c408180fe0202048c0c1012104ae19384ec824f06f41864119839a0582085c12d045103e60f582ba8123030c0a1408b860211fc08c4083931224d203ec3011dcd01961718e0e80c70c8426882c902ae1174308831680bf16ac888404b8aee0a9201fc2d50073085412d8b168063326c2e48cba800f020c05d804b000e1f7c2c184b50c0a082c13690b90062306c0de803e80630194041804b0062001c3ef84b50c0a082c13685b12172126c2cb805f00720e2474b865d134e1c7410381bd092a0fd44f740398096001c3ef8583096a1814105826d2172126c01c8159007f08d401f40398b2e00e4041804b096a1814003820b0fbe09b42d890b909360ca44d3871d040e0fc4572405f8b2e012c01c86a90062019400387df0b0612d4302820b149216c404190b9093604dc4a4813904c208d40ac81bd092a0fd458283f1065209d40b5865c809700c403284b50c0a001c1058a490fbe160c13685b1010642e424d87a1037a03141038a3f0382012c2728150809742e4003826d0fbe12d4302820b007f269c38e40398062001c25a826d0b62020c85c893d03ae442c01c85a511ae306a01cc031000e16c485c826d03ae442c1758083096a00e402583f5007d012e01c800705d600c43ef8583096a1814105826d0b6242e43d086eb037a177c4544039800e12d485c849b092a00c42d8826d03ae442c041893d11ad00c600387df0b0612d4302820b149209b42d880832172126c07c805f009612540de80c5007200c431d8206806304443d88373008604c4018851680bf126c25a80f9000e1f7c2c186050416292413685b1010642e4095871d0096125424881bd20ba165c06282070032036c0ab830706e60a743a2404b800e2924095871d093642e404184b50c0a03e403287df0b0609b42d88c59160a012c2cb85a50dd610fc11a84b707e20fcc02f837302220ca400982e90569012e00387df0b0612d4302820b0b62020c85c8c1b037a081c11a85eb027d00e607180e70e3900c629786da800f001c02584b50e3a051c2da40078072012c38e8147011600e4025871d093602440a38083096a00c4031859d0be6124460d905f0ae2001a031d0b900961c7424d8091028e020c25a86050bfa01f406280e1067a28fc08d8a2e8063012c38e81470b36049a003c3030c0a04ec070806320b2001c3be8a0d194200c2045c0bf0b0900e625a860501061a1c2ce849b092229f4025871d028e024401c910b033e416462c800707e6017a01cc04b012212d430285ff01061a1c2ce8c1b037a417c24d8491073229f438e815f067a057483782cb0022009c0b882750216022c01c83f50d69022e24d84b50b3a164c38e84cd0c0a0c24352403989860ca413880bb0d8a28441f18569141a376c36981af029a1b3c3138177042e1b840458039195905de20c8c5482e3020c0af819f0096) (ReplayFast.packedGroup 6 0x6ac65986c7025a1a3404e824705f103d600c88dc81df09d44748853139203465d381090f7102960a08e12813b2edc2e48bba80eb041413a855909fe01d410c83870a0d006e1998607029a006a038c59f0d3614cc2d883330c0e16142ff8b8d1649006e18e899303d6128c2a0801b0441015e11982d9034e29dc53f857d11b9010e16a82d9110100b601680e11c8500b6000804118723acc7938ff9008636847148c9f005a393402b8e33084201c43148661013a392409181351a0a06bc6b5875101da118406582690dc2072c78f8e0104e20cfc15482e0813b0d9c22883b50a8a08bc682811d1ad5015e75980151d52390a016ceb3002a00b43108e32805b01047fc8eb300220054021809d005a38a45538e430822392409a844309aa015c0c884a512f6147c0df85e31e12123420a409d993e38a461c81670ea205b409a811d1a7a3924682818d1c7a0f943108e33076a117c2ab402d9d66005404e802d1da238ca016ceb30086327c7fc8e29005a00440208c3906ce02946b580cb01a234f40c68e3d08360f940d883d081a300040208c391d66004c7fc8e290086327c72180a51ad6032c1b3809d1e4e368401680ef01a2392409184431a0a0f8c04486250352183c70f8f1b14f103462338451076a174425883d71071029609a88331c9102762158e4280e31a9c32285391c92048c0c98d0480c316c42d68a110aa208cc03885f100c20412038c59f0d22098c191809d0c0e16c42ff858513b216b42d885711bc501860418323013a16b403085b1169e181c50882330aa2167c2ff80a501ea0b7c081813d220201c4068856b1bc504f604183230b5a01844af410385a2084c12c40f58c0e0c8c03085ad013a16c4508855106c607c40ed8b25095615c41978ddc814b0c8c16e843b0c79027603086070b62164c2ce848707aa305c1b180c30bfe07c476440838b6216b4508859f060607641e78c2906261c7a030c5ad000e12042ce809d097a181c2ff84330932417c2c980c307aa276405881730bc2020c08180a50b5a0074030800703be166c0b1836301ea3fe400385ad09e63ee44ca40f5827a03d436484f282c704cc1ab910e813b05cc2f085930106077c08180a500c2001c2d88b4f0c0e058c1b1809d026604dc7638243221d05ce00e85930106077c00385ad00be13ca0b1c60705ba0b7c2c280c5097e17fa081cb4f0c0e167426589ad05ba1e0c25e83d8814b001c2d680aa803b164c04181df000e16c400e8213014a235441f88e4814b164c04181df003a084c54d8104810702942b085b70e1a186c2c480070b26181c05285ad00c21f2c071801d010616c42b0856b02c61dd42db870f0dbe15f42ff84a9177a16dc386861b0205058e2db870d0c3636c409b836302070b442c840e3842615840b940a58b6216b4508893f020a1f4445a4083893a3ec2030c1030132001c30385b102fe29e41b0835f01c616b42c9859f0b3a018402f85e705ca3df415e869103c615d453c81c7014a0074508823301050296787894502c5018600382d1038e16b42d8849f02ea020c0308b148107020c49282bf1236414c23480a482eb16b42d881750466086a0bac49d0b5a16c41198a11003a084c0b9c8e50209040e08186070b6205fc1b085ad0ad62834650811d036a046c22c878a8207181c1b081e30132001c30385b102fe29e41b085ad0206020c49d88bd124a08640b94103800e16c431c8103124224dc45d881908e2154c17f89168133181c1b081f10c0e16c40bf8a7906be0b442d68099095217fc2be8763024f15841d44103940608cc49840f98a22129a04cc5b10b5a181c0bf8a79024e020c1b081c7013203e40818233117a21e410a8173917a246c0b981e3057d05ce5e482f8824f181c1b081c70b6205fc04c85ad01f2040c53c8233024e2b8448941278c0e0d840e385b102fe02642d680f90206154c53c8233020a16c44e9806105fe216c0ee8960820704142d885ad1422040c85d88aa820711c411688a481f305fc07c8173142103e653c80f90466247c570891081f3076449240998c0e16c40818639024e03e404c89ec81f3071c2d880f902e722dc4f340f98aee181c2d685b101f1053e4ef81d91239049e08181c70b62204449381d913ed040e2d685b10c0e284404c857701f315c453c85b10b36144c08184ab0b3217c407c41039d920eb407cce4d0a4638c204cc5ad0b6228342b580991c9a12ac76440d18b5a16c42cd81ce813316b42d88a0d0ad639342f8859880f3181c4cf847b018901de30385fb134615c203ac9c7163e2aaa039cb3305de0c745c640718856288a025c323009500ce1d082748003000485b87070066000431c80710fde017c358807900e61f8c24e83eb0f7d01c603a80010c721c1c32b807300e21d6c03b80170e921d5c816874d03ce1c8a03bc7070d0a084c179874880e31c1c33d827e806702ec000c03300021da403881f30ea500ce03880770e9201dc019807101321d5a03bc077042a041203bc10505ae01cc03b80d0806701c4019807300ee1c8c39280f9042a034207cc03300021cac03882d30e45026603a807301f101c604c86591dea01c4019873d0eda2e9c3e2409980e200cc03a80730e7a1db481687c480e30414000807500e60264038879b01f340b4084874a80e3026403884d70fea180c2d4800100ea)))) (q (q (ReplayFast.packedGroup 6 0x172454940b39226005c00c809b101a243449383830ca611d458d407f8a9e09d2029c043002f005c029401984ea006405989e310ae01fc06889cc80ff006403f804311d902ce021807e812b0e1c13a4019803202ea03fc9f910aa006403f88c512e20424556897280ff215413a85630531014e05d8a008033006400bc017140100ee00e82a08033003c03a83010c1616b400c89dd0e36017c0a74019860216b415080750c1600642dd895a803303bc007860b0b5a017c18085ad0542076447e400581c20012007c019001e177c2ed8053089200ea029c6cd003100ee00c80410032014c096813900fe09d403085dd0bbe16a40cd809501f202cc52e8a3914e605bc423803a81f3003c5218a4504f2000a04ac2750b52226c2ae8a4b08d6228203fc0530266006203cc0e1058901de47f86410c5d014e2d585a90ec1006600c85ab0b5203e40298a1d00fe15cc51940538b5616a412b824b0ae62a0a00cc00f0b5616a400c856b141a090c5198a9500ee003c2d585df0bb607fc03c401980a6025400c85351585014e00c8a2b00322adc04a801900a614bc561405381f2147400c8053001e11e45638423155d014e029825114e103e600c800f151d02ce2d585a901f10256007809500322a3a04ac2570129014e0298908812b28ac00cc0b300320254007825704aa2992059c095001e287c00c82531435025600c800f0b5616a404a407784a229d200cc01900ed01fe007824f049a287a03cc6b7044501de13a8a4f022a16ac21483a51da10066029800f0b56177c2ed8223074a40441cb840303ad003e03f85ab0b5215cc00780790a7e28ca007c0790b2a164c0078a4f165228cc00a8eb4801f02cc00785ab0b2616a42b78ac3003210b42a18f5b00ee3daa059c07904ea16ac2d480b30ade283451980df1ff63acc55a8015075e2afc1da8acb02722a9a059ca4f00f216ac2ca85930b5214f457180b3052a28ca059c0df1d66005438c4079816604640738429088a02cc08c8a4f0b5209d41d581650282120464480e7001e01e408b4119949e16ac2d48295158502ce0598ab7016609d42d585a9077e15cc56140b380ce09d42ee85ab0bbe174c2d485db149e02cc1c7840307c6046403f8abf154e0ef4565848109aa13942618131159e298c654819c8167019c09380b282cb0f1c1e18ab482832acc1e28aca822b0454093c12705b6289a093c3b7077e289208cca41147a0efc509407f8b5616a414a400f801e01fc010807b0e26427208bc5930ba60ba416087e881f3018440340f78d2e1eda079c51d033d0216042822481e33cfc34a8efe81c7007418082a112a9027e2ad81050133140434486d50a05020e1bf8ee4805b04e40164073800e280200ec061003a001c13e4061802e02ea00ec061003a02ea030c1050b5a16c45088073126a1f44457806112c101ce03985ad0102020c2fa8a00810716b44b2408193e615ec55640738b5a276a030c0830666018202fc44f0329005e0938017003a017c07180f080e3142c005401d813e049c303801700be0c8c00e83330ac21f2c039859f0b3616c403880990d361acc4ec872101020a14145834b099604dc07c8e82810316cc0e74073824e005c199860706460074599890b05de01cc31e8ed71bde06fc2d1831701ee020408b8802802f00744ae8127002e200408c4017802e027e00e895c803703cc04f4017824e005c00d800d024e04660a08607066617ec59985ab063a007408c401b8282181c19985fb1666049c2d5831d003a006c08cc1190a6105062d8801d020a229c49687d113f904f62168fa680ef1e0c16f8076824f18e400e89fa80f309b44cf85b1087e08d403bc4bb11c5007603b863912c60ccc303831d003a17ec2be807906960b44093407980ee0c74199831b003a2ccc25f813d0b6607b409b8079141a15b43e58acc827b00741354077800e16cc24081410c0e16ac09e83f70b66059418e83330636437c00e85fd097e121403b81ed098905962a387cb12aa188c30e41418f961584566413d8aea005c2b087cb0a1e2b3203ec07d142204f431c89ec827b28440a0889f064604f44f385ab0aee27a44ef413d91c228444e08477067e1f5c2dc8a590e1a1c3c30d86df0ac204f203ecd850fb601f42e488f912b1058e0b189e704ea158c14c884f093e277a0b1c49b13bd053634c8b16828316cc0a0800713bd050650888e1042a279c0a08a9a814f068c157813f0c2a029a0a0c477138103de10f8759002d002e2d580f680030004005413d8002069208ec0011e3d029e00080a68207101c0e640a5861e059204ec5bb0baa30aa021c04300cb01d44fd404387c2180c2d6847f0c9a03ec3d18667013a2784052804300ca09d455d88a511d200fe2a38215007e019c80385110f5501961f080a50086180c23f80fb04ea24ac1d1811d00c902962d6864d0a8e180c23f80fb0fba09d4081890112560b641d180a5023b11ac489410384ea11fc30180fb0cce040c4bc823307463764235896e8207180c0a6847f01f6199c13a80ef074608cc16c8db4813b09d4301847f01f61e8c2d683e105c63d6c379814d214e05ec07a899b013a26ec4d788db10922e9c084838308ad027607a866704ea027423580ef12260e8c3bc409d8b5a19342a387dd08fe199c13a80ef0746376413a83a3046622e448988150212) (q (ReplayFast.packedGroup 6 0x12c16a8a88809700ec43e4037806e00ec008804b00d206d441140698076004440f404b800e012c38d87a30076004441280f7153d012e01d8011104100de0bd803b12c100460f18153034a110400383250c160d940088fb9172a01a40358153052230d40b38037111a388c766801912ce38dc334808906d23914312841f066100de003815300220e3c2888ee680333b9c0034011800e06c40a9810f00321104192860b06ca0b7c0958361058200440ce818f02763f6c01b85ad06d6223201bcee303810046008804b000e0c943058365021e0a2401b404b800e06c40a9810f0032110409583250c160d941b082a5009632441c781bd0f062234217896712950046192810f00220a940498c908023001c0878d85064a182c1b081b1014a0434008815300321104614830b04ca1e2c2df80e3024e2232052c19b032204ec052815c8363001c192860b06ca043c16f83611b0a04bc0208eb30376066c147830f02b9043e003860b064a0d841b282c11e16001c0a9860b064a0d947be87c7021e0e3c0d885af007605b444641b182a60e3c0d8410f821e001c0a983e100220e4400680070b5a03ca087c0070e36001c192860b06ca3df40a987c70361004600380110c160c941b0810f038204ea0a9c0070c160c940db83651ed60d8416081531efa427460083e10cde045c23685ad02da06244464037800e182c01b41bb80822cd20dbc0070c16008a0dac09509f506ce59e844083630ec4446415582aa38b20bbc0070b5e159c2dd8aa30f390516120823f017e3e5a04ec0070df63c6404e87288193001c1118d8505c6051441d80550e0a05dc6c98c1501922d42042c883020a20ac042896880c304b403041af800e172c2d78060831711041f3407f88a61ab407b807f0315014e766840d00a611020aace4302aa2e520d5c579007e104a0d4cb03197a055465840bb9e1e02ea08cc3210232003203dc07b1191069e1fd83e6819b033464941a587c2001a0cec36500be036414b852483332bcc0aa827683170f2413a4187873e09d20b2c39b04e905661c0827482af0ef413a406980d209d2035c06b04e905561df8274828f0f0c13a4143877609d20a0c3c504e9042e1e0827481ef0e8c13a40d388de09d200bc495002d032e24b8016818b12fc00b40ab891a005a049c157002d023624f80168103032c133407382f6055202cc5c90315000602c800080c7051c13a4061836e09d2003c061020a001c0318a0b0102276a031c06100e501265d3868501ed001e0308965002e018419087f7000e055c24f800d00c6024c4cc8049032e14dc0e9862d011a0c5425f85ef17860312049c061000e00344f981570fee071c069845d028602ac049853703a60c54763819c81a70184082800701a6282a031c06113e6001c505849f02ae0c8408280630332034e0838aad13b5018e03087f7000e00341908141093e056408b853701a6071c0ab8187011a0a34031861301560ce4409819c81a7127c0ab83210092065c0e9808d051a0c5411340bb8aea0e2c15140a781a6029a050c2d505b2221a045c2d910e5021e3b88cba806f059400b402f9a5a34d41258b308033022c0d28019005e01841c2402f834a00641c7860d011607ac25184c304e20c940b3833f052a15cc6ba80a10176197c31381a7173231140658087006e00bc6d1810b1761069e020807d052e2ec46d182511c15069625181fa833f11ac13a419d94c22a8409b8ac0832b442c00b4193883e0bec2aa418d8366017a0c4c0f307290616284805683070b5437487fa82ff158c13a417b800e005a007c00f164105d600782aa80c7003c0314173801e0f520b6c00f0e61059600783f682c7003c11c40b7801e02da0a7c00f0a5105060078d38824f003c1024119801e19ca08bc00f0a3d0456007838881f3003c27040f3801e0dc2077c00f18f9008e007802281c7003c1ae40d1801e40c205dc00f1da502ce00790f68107003c106407d801e0a6a032c00f0405017e00785e680af003c2d3405389fa10a459d403f893a005a00cc00f0c1a008a00bc057007e005c0298976802f005c02b803f12e2019413a84c308ea017c22086a30aea25cc00c8463098e25e436c86630d7e020a00cc4c300ae005c00c84a90b5a180c0aa820680bf003c13a8057007e005c480897300fa25e41d185ad0c06186402f877880fb019400b856700eb09d42b18ac480af005c071807d00ea015c00b860b00320c9413a892703c60c0448e83650ed60b4436186bf0c361b642c6407d816602ec00b860b00320c9418080f30b7601f205dc05704ea0e0c1f18017071e0c0405d40b380ae09d400b860b00320c943b586c303c60c0430d836505a202ca05dc07500ae0f8c2208e228167194c13a4075802e022c00c4057802e0064045895d001e006400b860b0a3e1eec41a403f807e23aa021c55b10520b6486b403f80ea09d4021833f002e0064029803f13ea271c16c856308ea015c04d89b308820e3c1c189aa80af0b8c4518223042a299a01fc017067e006401f8327013615dc1588189020609d400b80190136180c2bb818915920b644da86530dee015c35f81630ed6272201fc27500a60b6419f801705c627e42b18a89152e2a442b385c919122a4c01f84750cd9010e19f8017125209d416c856301660b8c0218913002e249c23a8a971512) (ReplayFast.packedGroup 6 0x1b4004856d00da02c4014800907660094010801311e2006c1f3800f0a32074c02ac17b0881003e0bd801b016200a400483b307ce01b42878441007e06cc27c8013003a07c41bd800e8037004c010802500da01ec0328051005217a4288850d00aa10fc04181b7012e003400d4083804a004c03285e900aa10fc08b811100a202b437240558bd201ec02880ad004a03a402a87f10dc901ee0368065016200a400483b301ce03641f387290a221434086831f15f901b60048029060a17a40368923002600940328051015a15d408c81110dc901b600480290e520c12032c0ad015e049c004801d0362264202ac06d011e0434074400980aa002402380d700ca169403d85e1021e032c1f9814080ab002402380d700aa0714032808300f615e4104810f015a009408080ab011e046c0644065801201ec2bc80af010601940234083801201ec0e780550bc600840128013017206740288029119a232c02b8083087e02f432881c4810717840588a1501d202f41fe840b1da2069a02ac05500f7011c087802900260e4c0bd80d7031501560fd80730012011c0ce85d501ee0144056807a801302c40148ed1008e043c3948055008e067402880ad004a004c1f380e701b6020c0eb85d9064e03dc87781110011020e1f380550b4a011c02880ad015e06c40bd80690882019408b807b804a004c088811b0011019608782230042009400980b90406078431b821080ab011c06b8025015e05cc056819d00ca043c08d807b021a1ca404180550425020e041883b0822051c5c140839702380c0ab8e0680f701a40288047004a02b408d8009033a004c0328083022202c405680af00f63f92028c0e501ba011c028810f01ae050639483e681af02c45ba405181ca0374058802907660f9c023856d0a1a01442f4405b8096210a028c1b1003a039406b80b1015a02bc01f841303e207b41bd8b2c809f2a84001812d009e01445588147145901465508003025a04c40288f11043d01465508003025a04c402d81af0352043c028404f80062a84098812d00b606bc550812d178208741f3804f221e14d400a404f954204b45e0821d1cc60f9c0f1810d000e083c2a3810f0a5a14d40f0804f0281087610e8dab04a2091c70a8ddf1e8e121c0878728843f28b456081571571014602886bb02220e3c039818883a715d42b64181963a051c68c4141828e1f6410f406182860254335814080b7000c550805b036e05fc550812d178a3a0c0ab81471ce6399c1b682b300a201840ff8716809f0c7c02783a508b20a4c1b981d30302017a10fcaa11b5e042c6d5401180222682042c01101090586008825c800f0584003421b8022262a045c0110115028600880a0842f0bb4003421380221c12107c011214d05ae0b5800681f703ec0034171802205c2106c343000d082e008896c8013004400442078bda001a02cc059000d0816008835a80e701cc0034203800e00443c241e18022078400341ff8f4a001a094c011025107ee0088fc083eb0044379409b8136001a0f9c01109dd07c62da8006837306e400341ef80223d6a0f6c011136d07ae008825f000d07a600886d083cf16ec00341e38f46001a0efc011130d07761e9800683b7004410341d9802217920e7c01117ed073654c800683972dcc00341c994fa001a0e2c7b3000d070e008905c8383192c00341bf80221bd20dec011065106ee23f8006836f171400341b18c06001a0d4c5c1000d06962df8006833b16bc003419b802220aa0c7c01112fd05a6008882e82bb0044482415380221d3a0a1c01112e10506008896a825700440fa412780220cf2087c567000d043600882e28217172400341038b9a001a07bc5cf000d03d6008888681df004444140eb80222222066c011120501be2e1800680b7171c00340478cfa001a018c01105c6088c6ca40158cce001a001c00701ea32f401880151962055c58180031ff6324c00f8c87043a01ba00fc0071ff202bc023801f0482159c394401580063c4400380f5197a14d4643856700060054581836d15ce44ca00ac6551ff1000e0038aa101ea32f40188ca7082232c40a38b0301d6321c00a8c93055a010400180cd00b6170407b81331d66048463980af016231740d0810306ee0dd465b897d01de083c65f40efa046107c312900d0dfa09c40778c7a8207001c07a8cbd0062329c0a38b031d6602c42088ed1196103de0038015192603d465e8031194e051c5818411196203ac643804500df091463d4015800e004465380f5197a00c40a38b03082232c403780150de63b4207acaa1020603dc07a8c9300221bcc7de40f78a8e2a8465881a9028603da07acaa101ea040e653814102162c0c07bc139197503d651b8587197d038e0038011041502a60258840814b00444ba409d800e2a845e285c91781024602588088113027444640698d06001a025c01112e205ec0bf829913a500460038301002100ee0b48c68806f001c2d68091153100460088037044600ec0828a6b042a21ea01bcaa1000e05ec220847d07fe02a40524011800e00ec38d804b064615dc0818793014a001c38d80370076004453c80690111029600385ad064609ac19b803b02f6182c07a80910f6a0bda044c0070e363b9c2d680111b0a326c005812f0a12070c4464069820a18c4084823312a5012e550817b0cde))) (q (q (ReplayFast.packedGroup 6 0x740238027002e06540d880310072008c233817b13a6009402485750056004c254817f0dfd012600e803102da043402440458036011c0138017032a06c401c8023008901263948040803700740238027002e06540d8803102da00e401f802902f60064351844703b6036c00d8349024a178c20a4045803a06c4018816d021a011c233817b01e60104124872903fe004c22984a90d7e1b6426389608083011c014804116b61cba020c01503d602d43e480f88077029403f8168807305ec2208074806f05ec082809f031e217c19d8a04806b05ec0d883ff031900c606180c1024e0732002c04b1089000e001800480570164002402982720012013c137000900860d48004802f04c4002401182160012000c005000200a40138133021e042c28e838f00420f9c29a80111b9e00ac702810d09ce0af413882a9146239a46f98e6103fa07e420f8016805700140088027026600a40878001071e092c5d540178cf21a4c2bf4011800a0044013810f000200ac085813300520e3c1f385350042151c0278e15013a377c74284e7041e07d4376806b1d32395c518811f1cfe064c0c04011800a009c0878001005600a40998147170e001c273400182f6001400b80010052009c09981bf03be0044025881e80230014087810b12c21d7c00883e70a6a443a008c7291e32443a000c005004e06dc0bd8001007e0452000c027037e00a4000802d000a043c08580110eea076413d82d91c290046002810f036e042c01880e3036a0042016c04b0ff90006002802703be06fc01481330216071c0dc812b00023c640168143029a0242016c10f000a088c08582d5107600c43af8774802f005c013802d06da05aa016c0050052009c09980050216087a00bc005004e042c099802907ce06dc252819d1d9a103c0bc81dd022e05d4310801680570b64030402980aa00a40bd820a805300140138ebd036e06740f281d5022e076a013c005026e011a012c2d902850086296813d0031006e07280db0321006600283e70216212a007c1c9085a07c2006c1f503a1002e0cc803a800b003c002801b0042003400c856d00160094188888c804b01a40078021003215b400581a5000a006c0dd86a321de046c07e80570a161b6a010c01900d200140dd802102361a8c5504021801e01a400d81770376001407e80ff0d7611640a7888d03d21b6a00dc0690376003c002801b033a00642958535004243bc05f86a3011100860598057017e0a0a00dc1450009003e002812300d100361d783b1004e030408d400b80d206ec00281ef03ea07a408d90ef076203f40aa888d034a0612002c00b000a0034034800f02fe2a8401681e902fa006a007c10f00d201bc550844103d205f408b8021026a01040978f0d001d0086034806f0046088c10186da80372e6c3aa8e0104a21bec6d0400b801a2a2c00284a5001a002c00c8021002a026c0e9810d01761b6c288801b173e223200dc0730362007401b8447015e07ec4c8400b80d20034002812f026a002c0708aa080173fe4020800b01862a2c007c99d0691002e2238aa0800b01a4006801b02fe003c0058005025e2a840f484410aea00940be8240804b01a43aa86db034a01c2005c19d03ce13d408785d50016327a00dc01b004315b400c401b8362067400681030a8e003c08280990152006c00fca05155a0124052401b909a2ab442c400f820e0016034800d1542082c09d8079000a0722006c1bb00d100267938d1d1e1e251402280010055000e0238009000605ec02081c500420cac00d800d0242151c0d880fb025a04cc0f181c90afa009400f800e804b0214008815a804302ec2ba840f039608da00fc04b0ebe021a00dc1a9036203ec009c1db018207c2004c041001206a400180cf0b4206c42bb820501a2076c05f81ef016d000e0d880fb00063fe2007c067001e01ec7378e8108c23462007c2130ffe00e44054009836203ec7938003816207c2000c0470012037c07080510052035c0008d7b1aee358c2088d7309d6144400f8d4d048a3552000c0d7001203840078003003600d400980ad00a23e5c0bd81f700ba05bc0008e570c9234643858df50402070c6d58d451e7209a2000c01b00120384000800f000605bc06b8035008e02b47cb817b01be01ec010806d034203b447f80810c861d7c30b402182de2a840db802900260084466802509d617a4288801f11e2043c1f18b23042201dc1328ced030633e200dc02901623b4400480e101aa01446088001001e000c01280ad0052004c01088cd02f6314403d8f9717ea23fc321864f029230140238c490822310c2758511003e23c41088065038630f2007c00f001100060238009015a02bc014812702f601a400781e1022609cc090801b001203540708051018e07dc00180651af6335c6aa8c111aee01ec0d680ed057200d408e81650001019600480d501be038402e8c2118a230b45fa82fb0682050c3af80cc80bb00240708003002601440b7806500f639bc324818700ba029a03dc19f01a6274a032c03502de068c00480df01c207dc03283e30bd201b45c580ed000219140ac8661027e3812036cd191a2610446854065834601dc0518d1919f21d7c1a08142803700240238029015e078408981b1003a02b409380e1003613ac08781ec8037395c72a84111ca1003e09680688013) (ReplayFast.packedGroup 5 0x1a24345861b0dbe081c502401d8432085a00dc1050012010c4eb401983620342009c1b10bf9002e009885f002602a4082817b0015004e08280430013063c00385470286025452b8104800b002400c8005031d00260d8800900262b2404680138a3a004c00a817b000e00442a38233000a050c082801b03361d7c540401382ba001600e8023103605ec28e801d0046005400380110466147416c80f10656070442e8005001a004a011c009004600960d88327011a0a1a011c0190a3a005449c82330a3a0b640788a77065600340e0401d820a012c084801d0afa07041958f3f0d2e1a1417a401f85b2056a00ec04b02120bd4344861b000e151c504401b809604241198ba702a21a2419586e7038215f42934009820a0024075801b100a041400d802d02f600741aa88ac803b042410d8aad0425006e082801b00131f440828007021a0854004815c803705ec0038011021a006c43a808b04f62a4a00dc2330a3a00540bd810d0036050c07781530362147400a817b000e008400881670ebe36e46ef817d0882322435181171bb2076c09380331d7a372c0538d56803708cc16c8a768033152408240178ada001a009c75f1b71002600882d71526299c7988a8d028e0024510400f812602340cb40078036001401c803f07c6011c0138029002e06c40bd801d000e0dfc009851b0aea1d9c106840700a6017c00c80630d4607a40be800f03da264475d830701b605fc3ae8405029600ba009c007012a006c01c803f036205ec009817f02e2007c08a8822803f00f40944013820a002e084801e800f006c003800b0026002c003801b007200fc02380290362119c0bd801d0af2045402980190d4600940ed401382fe088c023802702f635d40b08da28017001c00d8039007e011c0138029002e06c4233817b003a15d43b3820d00a6017c00c86a303d205f4007899103da3aec18380db001600ec0bf9114800f00e401f8047005206c40038115021a004c2ba8767041a00540bf89c4802706c401c803f000e0454086804700521ebc00980150e5d004e3d78729036200e401f8007022a043402380290e5e06c40af4007803600e401f8047005206c40bd801d0062008c2ba802b00be005400981bd018a07b40be8007006a104c03e872e806b00740d88013006205b40798047004e00a400b90470476002c4134023803a06c400d8039007e011c23387290f5e0624163804d00460fe402f81bd053a07cc2fe8025895200da011c01d0312013439486bb05e21ebc0d8803102da006c01c803f004600d402f81ab039e0102011c17b003a178c0de816303d20a7200dc01b00460dfc02240238036)) (q (ReplayFast.packedGroup 3 0x2c0078b17000612a426386e30d3e003479f8143174e00940b4400d800a3cfc07a40038002041458b8007021e151c00281c90afa004c00180a102b603d2001c1c90002001c08780150022026c2208003001a443a009c005020a016c5d3801f02d1003e00385470d121a2c30d86df098e12a45e381c880170cac00080070042004c25481c10afa043c00a80110a8e041426386d90dba1a1430d82f30b1e09141288ddf00f22dc2004c07b13e1000600b80070022006c000800b020a002400e8023042a02340bd80070022258c50288b100e60c8400c800f05b21d7c22082971c29008e0828009000e004400e817b05e6) (ReplayFast.packedGroup 1 0x17b0002001c0878005001200040018005000e043c50340038002001c0878105000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26120 : (runProg 6 (evenMask 217) (s26120,get4 s26120 0) p26120).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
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
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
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
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h46 h54 h56 h61 h64 h76 h84 h90 h91 h100 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s26120 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4931,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R (R (R Z5833 u45 45) u53 53) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1962,Z6925,Z1962,Z1962⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7695 u28 28),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5239 u45 45),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R u61 Z6435 61),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u107 107),Z7096,(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107)⟩,⟨Z3534,(R Z7843 u40 40),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5435 u45 45) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u76 Z1439 76),Z6742,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R (R Z2581 u49 49) u54 54) u58 58),(R Z7253 u28 28),(R (R (R Z2581 u49 49) u54 54) u58 58),(R (R (R Z2581 u49 49) u54 54) u58 58)⟩,Z3832⟩,⟨⟨Z685,(R (R Z5648 u53 53) u117 117),Z685,Z685⟩,⟨Z1713,Z6831,Z1713,Z1713⟩,⟨(R u127 Z2868 127),Z7490,(R u127 Z2868 127),(R u127 Z2868 127)⟩,(R (R (R Z4354 u53 53) u91 91) u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4970 u29 29) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R u61 Z5987 61),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),(R Z6966 u40 40),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3353,(R Z7741 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z304 7),(R Z5283 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1125,(R u61 (R (R Z6551 u28 28) u40 40) 61),Z1125,Z1125⟩,⟨(R u126 Z2388 126),Z7138,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3620⟩,⟨⟨(R u76 Z580 76),(R (R Z5475 u91 91) u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u126 Z1536 126),Z6761,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2620,Z7299,Z2620,Z2620⟩,(R Z3939 u107 107)⟩,⟨⟨(R u7 Z710 7),(R Z5691 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1771,Z6850,Z1771,Z1771⟩,⟨(R u121 Z2961 121),(R Z7529 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4453 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5015 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z968 u84 84) u91 91),Z6094,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R (R Z2077 u100 100) u120 120),Z7009,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3422,(R (R Z7760 u28 28) u40 40),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5334 u29 29) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),(R u61 (R Z6675 u40 40) 61),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2449 u107 107),Z7168,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3710⟩,⟨⟨(R u76 Z596 76),(R (R (R Z5517 u29 29) u53 53) u117 117),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1614,Z6786,Z1614,Z1614⟩,⟨Z2663,(R Z7372 u40 40),Z2663,Z2663⟩,Z4104⟩,⟨⟨(R u71 Z748 71),(R (R Z5756 u106 106) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1832,(R Z6874 u40 40),Z1832,Z1832⟩,⟨Z3106,(R (R Z7592 u28 28) u40 40),Z3106,Z3106⟩,(R (R Z4540 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5052 u53 53) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1049 u29 29) u53 53),(R u61 (R Z6331 u40 40) 61),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨Z2207,(R Z7058 u28 28),Z2207,Z2207⟩,⟨Z3471,(R Z7803 u40 40),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z5385 u90 90) u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1229 u84 84),(R Z6721 u28 28),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2495,(R Z7205 u28 28),Z2495,Z2495⟩,Z3763⟩,⟨⟨Z649,(R (R (R Z5568 u29 29) u53 53) u117 117),Z649,Z649⟩,⟨Z1655,Z6806,Z1655,Z1655⟩,⟨(R u56 (R u20 Z2684 20) 56),Z7437,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,Z4246⟩,⟨⟨(R u76 Z795 76),(R (R (R (R Z5792 u45 45) u53 53) u107 107) u117 117),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1923 u117 117),Z6894,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z3207 126),(R Z7624 u40 40),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4615 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4942 u90 90) u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),Z5845,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1968,Z6933,Z1968,Z1968⟩,⟨(R u126 Z3302 126),Z7709,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z269,(R (R Z5243 u53 53) u117 117),Z269,Z269⟩,⟨Z1106,(R u61 (R Z6495 u28 28) 61),Z1106,Z1106⟩,⟨Z2332,Z7103,Z2332,Z2332⟩,⟨Z3568,Z7852,Z3568,Z3568⟩⟩,⟨⟨Z459,(R (R Z5447 u91 91) u100 100),Z459,Z459⟩,⟨Z1481,Z6746,Z1481,Z1481⟩,⟨Z2589,Z7266,Z2589,Z2589⟩,Z3860⟩,⟨⟨Z692,(R (R (R Z5664 u45 45) u100 100) u106 106),Z692,Z692⟩,⟨Z1729,Z6835,Z1729,Z1729⟩,⟨(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64),Z7497,(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64)⟩,(R (R Z4383 u29 29) u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4977 u29 29),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z915 u90 90),Z6006,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2010 71),Z6984,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3375,(R Z7746 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z318 71),Z5292,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1129,(R u61 (R Z6563 u28 28) 61),Z1129,Z1129⟩,⟨Z2401,Z7148,Z2401,Z2401⟩,Z3647⟩,⟨⟨(R u76 Z584 76),(R (R Z5482 u45 45) u91 91),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1547 u90 90),(R Z6769 u28 28),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2642,Z7313,Z2642,Z2642⟩,(R Z4068 u29 29)⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5703 u53 53) u100 100) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1791,Z6857,Z1791,Z1791⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7550,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4478 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5021 u45 45) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z974 20),Z6142,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z7017 u40 40),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3428,(R Z7764 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5348 u53 53) u90 90) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),(R u61 Z6691 61),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7183 u40 40),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3716⟩,⟨⟨(R Z620 u29 29),(R (R Z5534 u29 29) u45 45),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1633,Z6790,Z1633,Z1633⟩,⟨(R u56 Z2667 56),Z7400,(R u56 Z2667 56),(R u56 Z2667 56)⟩,(R Z4191 u90 90)⟩,⟨⟨Z774,(R (R Z5763 u45 45) u106 106),Z774,Z774⟩,⟨(R Z1839 u40 40),Z6879,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z3117,(R Z7596 u28 28),Z3117,Z3117⟩,(R Z4566 u106 106)⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z5199 u90 90) u107 107),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1070,(R Z6362 u28 28),Z1070,Z1070⟩,⟨Z2243,Z7066,Z2243,Z2243⟩,⟨Z3503,(R Z7811 u40 40),Z3503,Z3503⟩⟩,⟨⟨Z386,(R (R Z5392 u45 45) u90 90),Z386,Z386⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z6726 u40 40),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2501,Z7219,Z2501,Z2501⟩,Z3782⟩,⟨⟨Z653,Z5601,Z653,Z653⟩,⟨(R u1 Z1666 1),Z6810,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z7450 u28 28),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,(R Z4263 u90 90)⟩,⟨⟨Z799,(R (R (R Z5798 u53 53) u107 107) u117 117),Z799,Z799⟩,⟨(R (R Z1946 u40 40) u46 46),Z6898,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u127 Z3242 127),Z7630,(R u127 Z3242 127),(R u127 Z3242 127)⟩,(R (R Z4660 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4952 u29 29) u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z859,(R (R Z5864 u53 53) u117 117),Z859,Z859⟩,⟨Z1973,(R Z6941 u40 40),Z1973,Z1973⟩,⟨Z3319,Z7715,Z3319,Z3319⟩⟩,⟨⟨Z289,(R (R (R Z5254 u53 53) u100 100) u117 117),Z289,Z289⟩,⟨Z1114,(R u61 (R Z6515 u40 40) 61),Z1114,Z1114⟩,⟨(R Z2342 u125 125),Z7121,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3611⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R (R Z5464 u91 91) u106 106) u107 107),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1490,Z6751,Z1490,Z1490⟩,⟨Z2602,Z7270,Z2602,Z2602⟩,Z3864⟩,⟨⟨Z699,(R (R (R Z5672 u45 45) u100 100) u107 107),Z699,Z699⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z6840 u28 28),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64),Z7515,(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64)⟩,(R Z4399 u29 29)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4987 u53 53) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z922 20),Z6018,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u71 Z2018 71),Z6990,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3382,(R Z7751 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z5299 u53 53) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),(R u61 (R Z6611 u40 40) 61),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2426 u63 63),(R Z7153 u40 40),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3661⟩,⟨⟨(R u76 Z588 76),(R Z5488 u91 91),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1579 u29 29) u63 63),Z6777,(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨Z2647,(R Z7338 u40 40),Z2647,Z2647⟩,Z4078⟩,⟨⟨(R u7 Z725 7),(R Z5718 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6861,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7562,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩,(R Z4494 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5027 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z982 20),(R u61 (R Z6195 u28 28) 61),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2151,(R Z7027 u40 40),Z2151,Z2151⟩,⟨Z3445,(R Z7771 u40 40),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5361 u90 90) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1182,Z6713,Z1182,Z1182⟩,⟨Z2482,Z7193,Z2482,Z2482⟩,Z3754⟩,⟨⟨Z629,(R (R Z5545 u29 29) u106 106),Z629,Z629⟩,⟨Z1643,Z6795,Z1643,Z1643⟩,⟨(R u56 (R u20 Z2673 20) 56),Z7415,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,Z4202⟩,⟨⟨(R Z783 u12 12),(R Z5769 u106 106),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1893 u45 45),Z6886,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z3123,Z7608,Z3123,Z3123⟩,(R (R Z4590 u45 45) u107 107)⟩⟩,⟨⟨⟨Z194,(R Z5206 u90 90),Z194,Z194⟩,⟨Z1076,(R Z6382 u40 40),Z1076,Z1076⟩,⟨Z2248,Z7075,Z2248,Z2248⟩,⟨Z3519,(R Z7824 u40 40),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5399 u53 53) u90 90) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1282 u90 90) u91 91),Z6731,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2505,Z7225,Z2505,Z2505⟩,Z3823⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5613 u53 53) u106 106) u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),Z6814,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z7461,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,(R (R (R Z4298 u53 53) u90 90) u117 117)⟩,⟨⟨(R u76 Z803 76),(R (R (R Z5807 u53 53) u107 107) u117 117),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1952,Z6906,Z1952,Z1952⟩,⟨(R u127 Z3254 127),(R Z7650 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R (R Z4680 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4960 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z879 20),Z5970,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1977,Z6960,Z1977,Z1977⟩,⟨Z3333,Z7727,Z3333,Z3333⟩⟩,⟨⟨Z293,(R (R (R Z5273 u53 53) u106 106) u117 117),Z293,Z293⟩,⟨Z1119,(R Z6538 u28 28),Z1119,Z1119⟩,⟨(R Z2347 u125 125),(R Z7130 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3616⟩,⟨⟨Z519,(R (R (R (R Z5469 u53 53) u91 91) u106 106) u117 117),Z519,Z519⟩,⟨(R Z1498 u125 125),Z6757,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2611,(R Z7283 u40 40),Z2611,Z2611⟩,Z3881⟩,⟨⟨Z703,(R (R Z5682 u45 45) u100 100),Z703,Z703⟩,⟨(R (R Z1764 u100 100) u106 106),(R Z6845 u28 28),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨(R u121 Z2953 121),Z7520,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5000 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z956,Z6046,Z956,Z956⟩,⟨(R u71 Z2023 71),(R Z6999 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3388,(R Z7755 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5319 u45 45) u90 90) u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1146 7),(R u61 (R Z6635 u40 40) 61),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u127 Z2435 127),Z7161,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3672⟩,⟨⟨(R u76 Z592 76),(R (R (R Z5495 u53 53) u91 91) u117 117),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u127 Z1594 127),Z6782,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2657,(R (R Z7357 u28 28) u40 40),Z2657,Z2657⟩,(R Z4086 u107 107)⟩,⟨⟨(R u71 Z740 71),Z5741,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1822,Z6866,Z1822,Z1822⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z7584,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩,(R Z4514 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5036,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u20 Z992 20) u28 28),Z6266,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7042,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3454,(R Z7798 u40 40),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R (R Z5378 u53 53) u90 90) u106 106) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z6717,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2487,Z7199,Z2487,Z2487⟩,Z3759⟩,⟨⟨Z641,(R (R Z5554 u29 29) u107 107),Z641,Z641⟩,⟨Z1650,Z6800,Z1650,Z1650⟩,⟨(R u56 Z2678 56),Z7421,(R u56 Z2678 56),(R u56 Z2678 56)⟩,(R Z4218 u107 107)⟩,⟨⟨Z788,(R Z5777 u106 106),Z788,Z788⟩,⟨Z1908,Z6890,Z1908,Z1908⟩,⟨(R u126 Z3203 126),Z7614,(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5220 u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R u61 (R Z6411 u28 28) 61),Z1088,Z1088⟩,⟨Z2256,Z7084,Z2256,Z2256⟩,⟨Z3525,Z7830,Z3525,Z3525⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5413 u53 53) u90 90) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6737,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2542 121),(R Z7243 u40 40),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3828⟩,⟨⟨Z680,(R Z5627 u45 45),Z680,Z680⟩,⟨(R u65 Z1701 65),Z6822,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2818 126),Z7472,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4322 u91 91) u100 100)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5819 u45 45) u53 53) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1956,Z6919,Z1956,Z1956⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z7690 u28 28),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩,(R Z4921 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4932,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),Z5838,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1963,Z6926,Z1963,Z1963⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7705,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z247,Z5240,Z247,Z247⟩,⟨(R (R Z1102 u30 30) u54 54),Z6442,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2323,Z7099,Z2323,Z2323⟩,⟨Z3563,(R Z7844 u40 40),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z431 65),(R Z5436 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z6743 u40 40),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R (R (R Z2582 u49 49) u54 54) u58 58),(R Z7254 u28 28),(R (R (R Z2582 u49 49) u54 54) u58 58),(R (R (R Z2582 u49 49) u54 54) u58 58)⟩,Z3854⟩,⟨⟨Z686,(R (R (R Z5659 u53 53) u100 100) u117 117),Z686,Z686⟩,⟨Z1723,Z6832,Z1723,Z1723⟩,⟨(R u127 Z2869 127),(R Z7491 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩,(R (R (R Z4356 u53 53) u91 91) u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4973 u29 29),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5990 u28 28),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),Z6969,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3359,(R (R Z7743 u28 28) u40 40),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z306 7),(R Z5286 u45 45),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1126,(R u61 (R Z6555 u28 28) 61),Z1126,Z1126⟩,⟨(R u126 Z2390 126),Z7143,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3642⟩,⟨⟨(R u76 Z581 76),(R (R (R (R Z5477 u53 53) u91 91) u107 107) u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u126 Z1541 126),Z6762,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2623,Z7300,Z2623,Z2623⟩,Z4055⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5694 u53 53) u100 100) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1773,(R Z6851 u40 40),Z1773,Z1773⟩,⟨(R u121 Z2962 121),Z7544,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4455 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5016 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z969 u91 91),Z6114,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z2078 u100 100),(R Z7011 u40 40),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3424,(R (R Z7761 u28 28) u40 40),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R (R Z5336 u29 29) u53 53) u90 90) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),(R Z6682 u40 40),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2454,Z7170,Z2454,Z2454⟩,Z3712⟩,⟨⟨(R u76 Z597 76),(R (R (R Z5522 u29 29) u100 100) u106 106),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6787,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2664,Z7379,Z2664,Z2664⟩,(R (R Z4107 u53 53) u117 117)⟩,⟨⟨(R u71 Z749 71),(R (R (R (R Z5757 u53 53) u106 106) u107 107) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1833,(R Z6875 u40 40),Z1833,Z1833⟩,⟨Z3114,(R Z7593 u28 28),Z3114,Z3114⟩,(R (R Z4554 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5194 u29 29) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1051,Z6342,Z1051,Z1051⟩,⟨(R (R Z2210 u41 41) u59 59),Z7060,(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,⟨Z3472,(R Z7808 u40 40),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R (R Z5386 u53 53) u90 90) u107 107) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6723,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2497,(R Z7210 u40 40),Z2497,Z2497⟩,Z3764⟩,⟨⟨Z650,(R (R (R Z5573 u29 29) u53 53) u117 117),Z650,Z650⟩,⟨Z1656,Z6807,Z1656,Z1656⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z7439 u40 40),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,(R (R Z4257 u29 29) u90 90)⟩,⟨⟨(R u76 Z796 76),(R (R Z5794 u45 45) u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1924,Z6895,Z1924,Z1924⟩,⟨(R u126 Z3208 126),(R Z7625 u40 40),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R (R (R Z4635 u45 45) u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4943 u90 90) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z853 65),(R (R Z5848 u53 53) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1969,(R Z6936 u28 28),Z1969,Z1969⟩,⟨(R u126 Z3303 126),Z7710,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z270,Z5245,Z270,Z270⟩,⟨Z1108,Z6502,Z1108,Z1108⟩,⟨Z2334,Z7104,Z2334,Z2334⟩,Z3569⟩,⟨⟨(R Z462 u12 12),(R (R (R (R Z5450 u53 53) u91 91) u100 100) u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1484,Z6748,Z1484,Z1484⟩,⟨Z2590,(R Z7267 u40 40),Z2590,Z2590⟩,Z3861⟩,⟨⟨Z693,(R (R Z5665 u100 100) u106 106),Z693,Z693⟩,⟨Z1744,Z6836,Z1744,Z1744⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),Z7499,(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩,(R (R Z4384 u29 29) u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4984,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z6010 u40 40),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2012 71),Z6985,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3376,(R Z7748 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z319 71),Z5293,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),(R u61 Z6587 61),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2406,Z7149,Z2406,Z2406⟩,Z3651⟩,⟨⟨(R u76 Z585 76),(R (R Z5483 u45 45) u91 91),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1553,Z6772,Z1553,Z1553⟩,⟨Z2643,Z7325,Z2643,Z2643⟩,Z4071⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5713 u53 53) u106 106) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z6858 u40 40),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7557 u40 40),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4486 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5022 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z976 20),Z6154,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u121 Z2126 121),Z7018,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3430,(R Z7765 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5353 u90 90) u100 100) u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),Z6694,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z7185,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3719⟩,⟨⟨(R Z621 u45 45),(R (R (R Z5538 u29 29) u53 53) u117 117),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1637,Z6791,Z1637,Z1637⟩,⟨Z2668,Z7404,Z2668,Z2668⟩,(R Z4198 u29 29)⟩,⟨⟨(R Z779 u12 12),(R (R (R (R Z5764 u45 45) u53 53) u106 106) u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1843 u40 40),Z6881,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z3118,Z7601,Z3118,Z3118⟩,(R (R (R Z4575 u53 53) u106 106) u117 117)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z5201 u90 90),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R Z1072 u117 117),(R u61 (R Z6363 u28 28) 61),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2244,Z7069,Z2244,Z2244⟩,⟨Z3505,Z7812,Z3505,Z3505⟩⟩,⟨⟨Z387,(R (R (R (R Z5393 u45 45) u53 53) u90 90) u117 117),Z387,Z387⟩,⟨(R (R Z1234 u84 84) u120 120),Z6727,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2502,Z7220,Z2502,Z2502⟩,Z3783⟩,⟨⟨Z654,Z5602,Z654,Z654⟩,⟨(R u1 Z1672 1),Z6811,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7451 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨Z800,(R Z5800 u107 107),Z800,Z800⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6899,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u127 Z3243 127),Z7631,(R u127 Z3243 127),(R u127 Z3243 127)⟩,Z4666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4955 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z864,Z5954,Z864,Z864⟩,⟨Z1974,Z6944,Z1974,Z1974⟩,⟨Z3321,Z7716,Z3321,Z3321⟩⟩,⟨⟨Z290,(R (R Z5268 u106 106) u107 107),Z290,Z290⟩,⟨Z1115,(R u61 Z6519 61),Z1115,Z1115⟩,⟨(R Z2344 u125 125),(R Z7123 u40 40),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3613⟩,⟨⟨(R Z514 u12 12),(R (R (R Z5465 u45 45) u91 91) u106 106),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1495 u125 125),Z6753,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2607,(R Z7273 u40 40),Z2607,Z2607⟩,Z3866⟩,⟨⟨Z700,(R (R (R (R Z5676 u53 53) u100 100) u107 107) u117 117),Z700,Z700⟩,⟨(R Z1761 u100 100),(R Z6841 u28 28),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2949 121),Z7516,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R (R Z4408 u29 29) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4992 u100 100) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z926 20),Z6022,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u71 Z2019 71),(R Z6994 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3384,(R Z7752 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z324 71),Z5301,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),Z6614,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2429,Z7154,Z2429,Z2429⟩,Z3663⟩,⟨⟨(R u76 Z589 76),(R (R (R Z5490 u53 53) u91 91) u117 117),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u127 Z1583 127),Z6779,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2648,(R Z7343 u28 28),Z2648,Z2648⟩,Z4079⟩,⟨⟨(R u71 Z733 71),(R Z5726 u45 45),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1817 u107 107),Z6863,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z3071,(R Z7578 u28 28),Z3071,Z3071⟩,(R (R (R Z4498 u53 53) u100 100) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5031 u45 45),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z983 20),Z6202,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R (R (R Z2157 u41 41) u46 46) u58 58),(R Z7029 u40 40),(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R (R Z2157 u41 41) u46 46) u58 58)⟩,⟨Z3446,Z7773,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5369 u53 53) u90 90) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u20 Z1193 20),Z6714,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2484,Z7194,Z2484,Z2484⟩,Z3756⟩,⟨⟨Z631,(R (R Z5546 u29 29) u106 106),Z631,Z631⟩,⟨Z1644,(R Z6796 u28 28),Z1644,Z1644⟩,⟨(R u20 Z2675 20),Z7416,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z4203⟩,⟨⟨(R Z784 u12 12),(R (R (R Z5770 u53 53) u106 106) u117 117),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R (R Z1897 u45 45) u53 53),Z6887,(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,⟨(R u126 Z3200 126),Z7609,(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5209 u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,Z6386,Z1077,Z1077⟩,⟨Z2250,(R Z7077 u40 40),Z2250,Z2250⟩,⟨Z3521,(R Z7825 u40 40),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5404 u53 53) u90 90) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z6732,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2506,(R Z7238 u28 28),Z2506,Z2506⟩,Z3824⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5617 u45 45) u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1695 65),Z6816,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z7463 u40 40),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,(R (R (R Z4299 u53 53) u90 90) u117 117)⟩,⟨⟨Z804,(R (R (R Z5812 u53 53) u107 107) u117 117),Z804,Z804⟩,⟨Z1953,Z6909,Z1953,Z1953⟩,⟨(R u127 Z3255 127),(R Z7662 u40 40),(R u127 Z3255 127),(R u127 Z3255 127)⟩,(R (R Z4695 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4962 u53 53) u91 91) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,Z5974,Z882,Z882⟩,⟨(R u7 Z1990 7),Z6963,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3335,Z7728,Z3335,Z3335⟩⟩,⟨⟨Z294,(R Z5275 u106 106),Z294,Z294⟩,⟨Z1121,(R u61 (R Z6539 u28 28) 61),Z1121,Z1121⟩,⟨(R u126 Z2377 126),(R (R Z7132 u28 28) u40 40),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3617⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z5471 u91 91) u106 106),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R Z1499 u125 125),Z6758,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2612,(R Z7285 u40 40),Z2612,Z2612⟩,Z3907⟩,⟨⟨Z704,(R (R (R (R Z5683 u45 45) u53 53) u100 100) u117 117),Z704,Z704⟩,⟨Z1766,(R Z6846 u28 28),Z1766,Z1766⟩,⟨(R u121 Z2955 121),(R Z7523 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4431 u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5008 u53 53) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R u61 Z6051 61),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2024,Z7002,Z2024,Z2024⟩,⟨Z3390,(R Z7756 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z5321 u90 90) u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),Z6638,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u127 Z2437 127),(R Z7163 u40 40),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3674⟩,⟨⟨(R u76 Z593 76),(R Z5497 u91 91),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u127 Z1595 127),(R Z6783 u28 28),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2660,(R Z7359 u28 28),Z2660,Z2660⟩,(R Z4087 u107 107)⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5753 u45 45) u106 106) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1826,Z6867,Z1826,Z1826⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7586,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R Z4524 u45 45)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5037,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u20 Z996 20) u28 28),(R u61 Z6271 61),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z2194,Z7046,Z2194,Z2194⟩,⟨Z3456,Z7799,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5382 u45 45) u90 90) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u56 Z1202 56),Z6718,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2488,Z7200,Z2488,Z2488⟩,Z3760⟩,⟨⟨Z644,(R (R Z5560 u29 29) u45 45),Z644,Z644⟩,⟨Z1651,(R Z6801 u40 40),Z1651,Z1651⟩,⟨(R u56 (R u20 Z2679 20) 56),Z7427,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,Z4231⟩,⟨⟨(R u76 Z790 76),(R (R (R Z5784 u53 53) u106 106) u117 117),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1919,(R Z6891 u28 28),Z1919,Z1919⟩,⟨(R u126 Z3204 126),Z7615,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4604 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5229 u29 29),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1097 u30 30),Z6418,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2259,(R Z7090 u40 40),Z2259,Z2259⟩,⟨Z3528,Z7831,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5421 u29 29) u91 91) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1358,(R Z6738 u28 28),Z1358,Z1358⟩,⟨(R u121 Z2547 121),Z7244,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3829⟩,⟨⟨Z681,(R (R (R Z5628 u45 45) u53 53) u117 117),Z681,Z681⟩,⟨(R u65 Z1703 65),Z6823,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7479 u40 40),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R (R Z4334 u91 91) u107 107)⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5824 u45 45) u53 53) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1957,Z6920,Z1957,Z1957⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R Z7692 u28 28) u40 40),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩,(R Z4922 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4933 u53 53) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z847 65),(R (R Z5839 u53 53) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1965,(R Z6927 u40 40),Z1965,Z1965⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7707 u40 40),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z267,Z5241,Z267,Z267⟩,⟨Z1103,(R u61 Z6443 61),Z1103,Z1103⟩,⟨Z2325,Z7100,Z2325,Z2325⟩,⟨Z3564,(R Z7845 u40 40),Z3564,Z3564⟩⟩,⟨⟨Z436,(R (R (R Z5439 u53 53) u91 91) u117 117),Z436,Z436⟩,⟨Z1475,Z6744,Z1475,Z1475⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),(R Z7255 u28 28),(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩,Z3858⟩,⟨⟨Z687,(R Z5661 u100 100),Z687,Z687⟩,⟨Z1724,Z6833,Z1724,Z1724⟩,⟨(R (R Z2874 u117 117) u120 120),Z7494,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R Z4362 u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4974 u29 29),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z913 u84 84),Z5998,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1997 7),Z6976,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3372,(R Z7744 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z316 7),(R Z5287 u45 45),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1127,(R u61 (R Z6559 u28 28) 61),Z1127,Z1127⟩,⟨(R u126 Z2394 126),Z7145,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3644⟩,⟨⟨(R u76 Z582 76),(R (R Z5479 u91 91) u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u126 Z1542 126),Z6764,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2632,Z7301,Z2632,Z2632⟩,(R Z4059 u90 90)⟩,⟨⟨(R u7 Z714 7),(R Z5696 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1787,Z6853,Z1787,Z1787⟩,⟨(R u121 Z2963 121),(R Z7547 u40 40),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4462⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5017 u53 53) u106 106) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z971 20),Z6126,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R Z2079 u100 100) u120 120),Z7014,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3425,(R (R Z7762 u28 28) u40 40),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z5344 u45 45) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1167 71),(R u61 (R Z6683 u40 40) 61),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2461,Z7173,Z2461,Z2461⟩,Z3713⟩,⟨⟨(R u76 Z598 76),(R (R Z5525 u29 29) u100 100),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6788 u40 40),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2665,(R Z7388 u40 40),Z2665,Z2665⟩,Z4114⟩,⟨⟨(R u71 Z751 71),(R (R Z5759 u106 106) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1834,(R Z6876 u40 40),Z1834,Z1834⟩,⟨Z3115,(R Z7594 u28 28),Z3115,Z3115⟩,(R (R Z4559 u45 45) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5195 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1054,Z6358,Z1054,Z1054⟩,⟨(R (R Z2212 u41 41) u59 59),Z7061,(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨Z3500,(R Z7809 u40 40),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z5388 u90 90) u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6724,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2498,Z7216,Z2498,Z2498⟩,Z3776⟩,⟨⟨Z651,(R (R (R Z5582 u29 29) u53 53) u117 117),Z651,Z651⟩,⟨Z1658,(R Z6808 u28 28),Z1658,Z1658⟩,⟨(R u20 Z2686 20),Z7442,(R u20 Z2686 20),(R u20 Z2686 20)⟩,(R (R Z4259 u29 29) u90 90)⟩,⟨⟨(R u76 Z797 76),(R Z5796 u107 107),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1931,(R Z6896 u40 40),Z1931,Z1931⟩,⟨(R u126 Z3209 126),Z7627,(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4643 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4946 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z854 65),Z5855,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1971,Z6938,Z1971,Z1971⟩,⟨(R u126 Z3306 126),(R Z7713 u40 40),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z287,(R (R Z5248 u100 100) u106 106),Z287,Z287⟩,⟨Z1112,(R u61 Z6503 61),Z1112,Z1112⟩,⟨Z2336,Z7105,Z2336,Z2336⟩,Z3570⟩,⟨⟨(R u76 Z467 76),(R (R Z5456 u45 45) u91 91),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1485,Z6749,Z1485,Z1485⟩,⟨Z2598,Z7268,Z2598,Z2598⟩,Z3862⟩,⟨⟨Z695,(R (R (R (R Z5668 u53 53) u100 100) u106 106) u117 117),Z695,Z695⟩,⟨Z1757,Z6837,Z1757,Z1757⟩,⟨(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),(R Z7512 u28 28),(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64)⟩,(R (R Z4387 u29 29) u107 107)⟩⟩,⟨⟨⟨Z35,Z4985,Z35,Z35⟩,⟨(R u20 Z918 20),(R u61 (R Z6011 u40 40) 61),(R u20 Z918 20),(R u20 Z918 20)⟩,⟨(R u71 Z2013 71),(R Z6987 u40 40),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3378,(R (R Z7749 u28 28) u40 40),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5294 u53 53) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),Z6602,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2424 u45 45) u63 63),Z7150,(R (R Z2424 u45 45) u63 63),(R (R Z2424 u45 45) u63 63)⟩,Z3653⟩,⟨⟨(R u76 Z586 76),(R (R (R (R Z5484 u45 45) u53 53) u91 91) u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1574 u29 29),Z6773,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2645,Z7330,Z2645,Z2645⟩,(R Z4075 u100 100)⟩,⟨⟨(R u7 Z722 7),(R Z5715 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1814 u100 100),Z6859,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7558 u40 40),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩,(R Z4487 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5023 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z977 20),Z6162,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u121 Z2128 121),Z7020,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3441,(R Z7766 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),(R u61 Z6695 61),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z7189,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3725⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R (R (R Z5543 u29 29) u45 45) u106 106),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1638,Z6793,Z1638,Z1638⟩,⟨(R u56 Z2671 56),(R Z7406 u40 40),(R u56 Z2671 56),(R u56 Z2671 56)⟩,(R Z4199 u29 29)⟩,⟨⟨(R Z780 u12 12),(R (R Z5766 u45 45) u106 106),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1844 u40 40),Z6884,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z3119,Z7605,Z3119,Z3119⟩,(R Z4582 u106 106)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5202 u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1073 u117 117),(R u61 Z6371 61),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2245,(R Z7072 u28 28),Z2245,Z2245⟩,⟨Z3509,Z7813,Z3509,Z3509⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5395 u45 45) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),Z6728,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2503,(R Z7222 u40 40),Z2503,Z2503⟩,Z3787⟩,⟨⟨Z657,(R (R Z5604 u53 53) u117 117),Z657,Z657⟩,⟨(R u65 Z1689 65),Z6812,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z7454,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,(R (R Z4283 u45 45) u90 90)⟩,⟨⟨(R u76 Z801 76),(R Z5802 u107 107),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6900,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u127 Z3244 127),(R Z7645 u28 28),(R u127 Z3244 127),(R u127 Z3244 127)⟩,Z4667⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4958 u45 45) u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z875 20),Z5958,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1975,Z6948,Z1975,Z1975⟩,⟨Z3323,(R Z7723 u40 40),Z3323,Z3323⟩⟩,⟨⟨Z291,(R Z5270 u106 106),Z291,Z291⟩,⟨Z1116,Z6526,Z1116,Z1116⟩,⟨(R Z2345 u125 125),Z7124,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3614⟩,⟨⟨(R Z515 u12 12),(R (R Z5466 u91 91) u106 106),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1496 u125 125),(R Z6754 u28 28),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2608,Z7275,Z2608,Z2608⟩,Z3868⟩,⟨⟨Z701,(R (R Z5678 u100 100) u107 107),Z701,Z701⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z6843 u28 28) u40 40),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u121 Z2951 121),(R Z7517 u40 40),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4415 u29 29)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4993 u100 100) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z928,(R u61 Z6023 61),Z928,Z928⟩,⟨(R u71 Z2021 71),(R (R Z6996 u28 28) u40 40),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3385,(R Z7753 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z5308 u53 53) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),Z6622,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u127 Z2430 127),Z7155,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3666⟩,⟨⟨(R u76 Z590 76),(R Z5492 u91 91),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u127 Z1588 127),Z6780,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2649,Z7351,Z2649,Z2649⟩,(R Z4082 u106 106)⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5728 u45 45) u53 53) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1820,(R Z6864 u40 40),Z1820,Z1820⟩,⟨(R (R (R Z3092 u58 58) u59 59) u64 64),Z7581,(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R (R Z3092 u58 58) u59 59) u64 64)⟩,(R (R (R Z4499 u53 53) u100 100) u117 117)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5032 u45 45) u53 53) u117 117),Z88,Z88⟩,⟨(R u20 Z986 20),(R u61 Z6219 61),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R (R Z2159 u41 41) u46 46) u58 58),Z7036,(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,⟨Z3447,(R Z7777 u40 40),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z6715,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2485,Z7195,Z2485,Z2485⟩,Z3757⟩,⟨⟨Z632,(R (R (R (R Z5547 u29 29) u53 53) u106 106) u117 117),Z632,Z632⟩,⟨Z1646,Z6798,Z1646,Z1646⟩,⟨(R u20 Z2676 20),(R Z7418 u40 40),(R u20 Z2676 20),(R u20 Z2676 20)⟩,(R Z4208 u100 100)⟩,⟨⟨(R u76 Z785 76),(R Z5772 u106 106),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1899,Z6888,Z1899,Z1899⟩,⟨(R u126 Z3201 126),Z7610,(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4595 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5215 u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,Z6394,Z1079,Z1079⟩,⟨Z2253,Z7080,Z2253,Z2253⟩,⟨Z3522,Z7827,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z418 65),(R Z5406 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z6733,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2535 121),Z7240,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3825⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5621 u53 53) u107 107) u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),Z6818,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2815 126),Z7466,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R (R Z4300 u53 53) u90 90) u117 117)⟩,⟨⟨Z808,(R Z5817 u45 45),Z808,Z808⟩,⟨Z1954,(R Z6912 u40 40),Z1954,Z1954⟩,⟨(R u127 Z3256 127),(R Z7678 u40 40),(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R (R Z4715 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4964 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,Z5978,Z897,Z897⟩,⟨(R u7 Z1992 7),Z6964,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3337,(R Z7737 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z295,(R Z5279 u107 107),Z295,Z295⟩,⟨Z1123,(R Z6542 u28 28),Z1123,Z1123⟩,⟨(R u126 Z2382 126),(R Z7133 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3618⟩,⟨⟨(R u76 Z577 76),(R (R (R Z5473 u45 45) u91 91) u107 107),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u126 Z1530 126),(R Z6759 u40 40),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2613,Z7294,Z2613,Z2613⟩,Z3931⟩,⟨⟨Z705,(R (R Z5685 u45 45) u100 100),Z705,Z705⟩,⟨Z1767,Z6848,Z1767,Z1767⟩,⟨(R u121 Z2956 121),(R Z7524 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5012 u106 106) u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z966 u84 84),Z6074,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2058,(R Z7004 u40 40),Z2058,Z2058⟩,⟨Z3413,(R Z7757 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z5325 u90 90) u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),(R u61 Z6639 61),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u127 Z2441 127),(R Z7165 u40 40),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3675⟩,⟨⟨(R u76 Z594 76),(R (R (R Z5499 u53 53) u91 91) u117 117),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1600 u91 91),Z6784,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2661,(R Z7360 u28 28),Z2661,Z2661⟩,(R Z4091 u45 45)⟩,⟨⟨(R u71 Z745 71),(R (R Z5754 u106 106) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1827,(R Z6869 u40 40),Z1827,Z1827⟩,⟨Z3102,(R Z7589 u28 28),Z3102,Z3102⟩,Z4530⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5038 u53 53) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,Z6294,Z1023,Z1023⟩,⟨Z2196,(R Z7048 u40 40),Z2196,Z2196⟩,⟨Z3469,Z7800,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z5383 u90 90) u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1210,Z6719,Z1210,Z1210⟩,⟨Z2489,Z7202,Z2489,Z2489⟩,Z3761⟩,⟨⟨Z646,(R (R (R (R Z5562 u29 29) u45 45) u53 53) u117 117),Z646,Z646⟩,⟨Z1652,Z6802,Z1652,Z1652⟩,⟨(R u20 Z2681 20),(R Z7434 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z4236⟩,⟨⟨(R u76 Z791 76),(R (R Z5790 u45 45) u107 107),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1920 u117 117),Z6892,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z3205 126),Z7616,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R (R (R Z4607 u53 53) u107 107) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5231 u29 29) u53 53) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6422,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2264 u12 12),Z7091,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3530,Z7832,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5423 u29 29) u45 45) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z6740,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R u121 Z2548 121),(R Z7250 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3830⟩,⟨⟨Z683,(R (R Z5634 u53 53) u117 117),Z683,Z683⟩,⟨(R u65 Z1704 65),(R Z6829 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2825,(R Z7481 u40 40),Z2825,Z2825⟩,(R Z4342 u91 91)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5828 u45 45) u53 53) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1960,(R Z6922 u28 28),Z1960,Z1960⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z7693 u28 28),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩,(R Z4927 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4935,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R (R Z5843 u53 53) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1966,Z6930,Z1966,Z1966⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7708,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z268,Z5242,Z268,Z268⟩,⟨Z1105,(R Z6494 u28 28),Z1105,Z1105⟩,⟨Z2330,(R Z7102 u40 40),Z2330,Z2330⟩,⟨Z3566,(R Z7846 u40 40),Z3566,Z3566⟩⟩,⟨⟨Z440,(R (R (R Z5445 u91 91) u100 100) u107 107),Z440,Z440⟩,⟨Z1476,Z6745,Z1476,Z1476⟩,⟨(R (R Z2586 u54 54) u58 58),Z7262,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3859⟩,⟨⟨Z689,(R (R (R Z5663 u100 100) u106 106) u107 107),Z689,Z689⟩,⟨Z1726,(R Z6834 u40 40),Z1726,Z1726⟩,⟨(R u56 Z2885 56),(R Z7496 u40 40),(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R (R Z4375 u29 29) u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4975 u29 29) u53 53) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z6002,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2007 71),(R Z6982 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3373,(R Z7745 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5288 u45 45) u53 53) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1128,(R Z6562 u28 28),Z1128,Z1128⟩,⟨(R Z2396 u106 106),(R Z7147 u40 40),(R Z2396 u106 106),(R Z2396 u106 106)⟩,Z3645⟩,⟨⟨(R u76 Z583 76),(R (R Z5481 u45 45) u91 91),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u126 Z1546 126),Z6768,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2635 u49 49) u59 59),Z7305,(R (R Z2635 u49 49) u59 59),(R (R Z2635 u49 49) u59 59)⟩,(R Z4067 u29 29)⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5698 u53 53) u100 100) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1788,Z6856,Z1788,Z1788⟩,⟨(R (R u121 Z2964 121) u125 125),Z7548,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4470 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5019 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z973 20),Z6138,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R Z2081 u100 100) u120 120),Z7016,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3427,(R Z7763 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z334,(R Z5346 u90 90),Z334,Z334⟩,⟨(R u71 Z1169 71),(R Z6686 u40 40),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z7180,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3715⟩,⟨⟨Z599,(R (R (R (R Z5528 u29 29) u53 53) u100 100) u117 117),Z599,Z599⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6789,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2666,Z7398,Z2666,Z2666⟩,Z4115⟩,⟨⟨Z758,(R (R Z5762 u45 45) u106 106),Z758,Z758⟩,⟨Z1838,Z6878,Z1838,Z1838⟩,⟨Z3116,(R Z7595 u28 28),Z3116,Z3116⟩,(R Z4562 u106 106)⟩⟩,⟨⟨⟨Z141,(R (R Z5198 u90 90) u106 106),Z141,Z141⟩,⟨Z1060,(R u61 Z6359 61),Z1060,Z1060⟩,⟨Z2242,(R Z7063 u40 40),Z2242,Z2242⟩,⟨Z3501,(R Z7810 u40 40),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z5391 u45 45) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1232 u120 120),Z6725,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2500,(R Z7217 u28 28),Z2500,Z2500⟩,Z3780⟩,⟨⟨Z652,(R (R (R Z5594 u53 53) u100 100) u117 117),Z652,Z652⟩,⟨(R u1 Z1663 1),Z6809,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2694,(R Z7446 u28 28),Z2694,Z2694⟩,(R (R Z4260 u29 29) u90 90)⟩,⟨⟨Z798,(R Z5797 u107 107),Z798,Z798⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6897,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7628,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩,Z4654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4948 u53 53) u90 90) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z856 65),(R (R Z5858 u53 53) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1972,Z6939,Z1972,Z1972⟩,⟨Z3317,Z7714,Z3317,Z3317⟩⟩,⟨⟨Z288,(R (R Z5249 u100 100) u107 107),Z288,Z288⟩,⟨Z1113,(R Z6514 u40 40),Z1113,Z1113⟩,⟨Z2339,Z7120,Z2339,Z2339⟩,Z3572⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5460 u53 53) u91 91) u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1487,Z6750,Z1487,Z1487⟩,⟨Z2599,Z7269,Z2599,Z2599⟩,Z3863⟩,⟨⟨Z696,(R (R Z5670 u100 100) u106 106),Z696,Z696⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z6839 u28 28),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),Z7514,(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩,(R (R Z4391 u29 29) u45 45)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4986,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z919 20),Z6014,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u71 Z2016 71),Z6989,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3380,(R Z7750 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z321 71),Z5296,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),(R Z6610 u40 40),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2425 u45 45) u63 63),Z7152,(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩,Z3656⟩,⟨⟨(R u76 Z587 76),(R (R Z5486 u45 45) u91 91),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1578 u63 63),(R Z6774 u40 40),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2646,Z7337,Z2646,Z2646⟩,(R Z4076 u100 100)⟩,⟨⟨(R u7 Z723 7),(R (R Z5717 u45 45) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6860,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u121 Z3046 121),(R Z7559 u40 40),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4490 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5024 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z980 20),Z6178,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R Z2131 u106 106) u107 107),Z7026,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3443,(R Z7768 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R (R Z5359 u53 53) u90 90) u100 100) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1175 71),Z6702,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2481,Z7191,Z2481,Z2481⟩,Z3752⟩,⟨⟨Z628,(R (R Z5544 u29 29) u106 106),Z628,Z628⟩,⟨Z1640,Z6794,Z1640,Z1640⟩,⟨(R u56 Z2672 56),Z7412,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z4201⟩,⟨⟨(R Z781 u12 12),(R Z5768 u106 106),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1871,Z6885,Z1871,Z1871⟩,⟨Z3120,(R Z7607 u40 40),Z3120,Z3120⟩,(R Z4583 u106 106)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R Z5204 u53 53) u90 90) u117 117),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1075 u117 117),Z6374,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2247,Z7074,Z2247,Z2247⟩,⟨Z3512,(R Z7823 u40 40),Z3512,Z3512⟩⟩,⟨⟨(R u1 Z392 1),(R Z5397 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),Z6729,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2504,Z7223,Z2504,Z2504⟩,Z3789⟩,⟨⟨Z663,(R (R Z5609 u45 45) u106 106),Z663,Z663⟩,⟨(R u65 Z1692 65),(R Z6813 u40 40),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z7456 u40 40),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,(R Z4294 u90 90)⟩,⟨⟨(R u76 Z802 76),(R Z5805 u107 107),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1951,Z6904,Z1951,Z1951⟩,⟨(R u127 Z3247 127),(R (R Z7647 u28 28) u40 40),(R u127 Z3247 127),(R u127 Z3247 127)⟩,(R (R Z4679 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4959 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z877 20),Z5962,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1976,(R Z6954 u40 40),Z1976,Z1976⟩,⟨Z3326,(R Z7725 u40 40),Z3326,Z3326⟩⟩,⟨⟨Z292,(R Z5271 u106 106),Z292,Z292⟩,⟨Z1118,(R u61 Z6527 61),Z1118,Z1118⟩,⟨(R Z2346 u125 125),Z7126,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3615⟩,⟨⟨(R Z518 u12 12),(R (R Z5467 u91 91) u106 106),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1497 u125 125),Z6756,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2610,(R Z7278 u40 40),Z2610,Z2610⟩,Z3875⟩,⟨⟨Z702,(R (R Z5680 u45 45) u100 100),Z702,Z702⟩,⟨(R Z1763 u106 106),(R Z6844 u28 28),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 Z2952 121),Z7518,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4416 u29 29)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4998 u53 53) u100 100) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z943,Z6030,Z943,Z943⟩,⟨(R u71 Z2022 71),(R Z6998 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3386,(R (R Z7754 u28 28) u40 40),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5313 u29 29) u90 90) u91 91),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),(R Z6634 u40 40),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2431,(R Z7158 u40 40),Z2431,Z2431⟩,Z3668⟩,⟨⟨(R u76 Z591 76),(R Z5494 u91 91),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u127 Z1589 127),Z6781,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2652,(R Z7355 u28 28),Z2652,Z2652⟩,(R Z4083 u106 106)⟩,⟨⟨(R u71 Z739 71),(R (R Z5734 u53 53) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1821,Z6865,Z1821,Z1821⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R Z7583 u40 40),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64)⟩,(R (R (R Z4500 u53 53) u100 100) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5034 u45 45),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z989 20),Z6226,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),Z7040,(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,⟨Z3452,(R Z7787 u40 40),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z5375 u90 90) u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u56 Z1197 56),Z6716,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2486,(R Z7197 u40 40),Z2486,Z2486⟩,Z3758⟩,⟨⟨Z635,(R (R Z5553 u29 29) u107 107),Z635,Z635⟩,⟨Z1649,Z6799,Z1649,Z1649⟩,⟨(R u56 Z2677 56),Z7419,(R u56 Z2677 56),(R u56 Z2677 56)⟩,(R Z4215 u106 106)⟩,⟨⟨Z787,(R (R (R Z5775 u53 53) u106 106) u117 117),Z787,Z787⟩,⟨Z1902,Z6889,Z1902,Z1902⟩,⟨(R u126 Z3202 126),(R Z7613 u40 40),(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R Z4601 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5218 u53 53) u91 91) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R u61 Z6407 61),Z1082,Z1082⟩,⟨Z2254,Z7082,Z2254,Z2254⟩,⟨Z3524,Z7828,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5408 u53 53) u90 90) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z6735,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R u121 Z2541 121),Z7241,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3827⟩,⟨⟨Z679,(R Z5625 u45 45),Z679,Z679⟩,⟨(R u65 Z1700 65),(R Z6819 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2816 126),(R Z7469 u40 40),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4307 u90 90)⟩,⟨⟨Z811,(R Z5818 u45 45),Z811,Z811⟩,⟨Z1955,Z6915,Z1955,Z1955⟩,⟨(R u127 Z3257 127),(R Z7689 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R (R Z4716 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4969 u29 29) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z909,Z5986,Z909,Z909⟩,⟨(R u7 Z1993 7),Z6965,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3351,(R Z7739 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z296,(R Z5280 u107 107),Z296,Z296⟩,⟨Z1124,(R u61 (R Z6543 u28 28) 61),Z1124,Z1124⟩,⟨(R u126 Z2384 126),(R Z7135 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3619⟩,⟨⟨(R u76 Z578 76),(R (R Z5474 u91 91) u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u126 Z1535 126),Z6760,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2619,(R Z7297 u28 28),Z2619,Z2619⟩,(R Z3935 u106 106)⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5689 u53 53) u100 100) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1770,Z6849,Z1770,Z1770⟩,⟨(R u121 Z2957 121),(R (R Z7526 u28 28) u40 40),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4450⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5014 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R u61 Z6075 61),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2071,Z7006,Z2071,Z2071⟩,⟨Z3415,(R (R Z7759 u28 28) u40 40),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z5333 u29 29) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),Z6646,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u127 Z2443 127),(R Z7166 u40 40),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3708⟩,⟨⟨(R u76 Z595 76),(R (R (R Z5504 u53 53) u91 91) u117 117),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1606,Z6785,Z1606,Z1606⟩,⟨Z2662,Z7370,Z2662,Z2662⟩,Z4095⟩,⟨⟨(R u71 Z746 71),(R (R Z5755 u106 106) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1828,Z6870,Z1828,Z1828⟩,⟨Z3105,(R Z7590 u28 28),Z3105,Z3105⟩,(R (R Z4539 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5043 u53 53) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1044 u29 29),Z6318,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2198,Z7055,Z2198,Z2198⟩,⟨Z3470,Z7801,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5384 u90 90) u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1222,Z6720,Z1222,Z1222⟩,⟨Z2491,Z7204,Z2491,Z2491⟩,Z3762⟩,⟨⟨Z647,(R (R Z5564 u29 29) u45 45),Z647,Z647⟩,⟨Z1654,Z6804,Z1654,Z1654⟩,⟨(R u56 Z2683 56),Z7436,(R u56 Z2683 56),(R u56 Z2683 56)⟩,(R (R Z4239 u53 53) u117 117)⟩,⟨⟨Z794,(R (R Z5791 u45 45) u107 107),Z794,Z794⟩,⟨(R Z1921 u117 117),Z6893,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 Z3206 126),(R Z7623 u40 40),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5238 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R u61 (R Z6431 u40 40) 61),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u76 Z2287 76),Z7092,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3531,(R Z7833 u40 40),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R (R Z5427 u29 29) u53 53) u91 91) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z6741,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨Z2560,(R (R Z7252 u28 28) u40 40),Z2560,Z2560⟩,Z3831⟩,⟨⟨Z684,(R (R Z5639 u53 53) u117 117),Z684,Z684⟩,⟨Z1712,Z6830,Z1712,Z1712⟩,⟨(R (R Z2851 u53 53) u63 63),Z7488,(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩,(R Z4350 u91 91)⟩,⟨⟨(R u65 Z840 65),(R Z5830 u45 45),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1961,Z6924,Z1961,Z1961⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7694 u28 28),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩,(R Z4928 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26120 ok26120)
