import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s37930 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490135) (lf 57349) (lf 57349)) (node (lf 10625612834976808796176) (lf 8264979100320919928860) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 864796144299262110) (lf 1117002666804428872) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1044961022799544484) (lf 127555698081814) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 9731907717) (lf 85770967089180) (lf 9731907717) (lf 9731907717)) (node (lf 127005338427555) (lf 7379562415175108132908) (lf 127005338427555) (lf 127005338427555)) (node (lf 47834058006599) (lf 7231754255613330292744) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407076245678) (lf 7305703376888051138596) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 9731940489) (lf 900819990360948790) (lf 9731940489) (lf 9731940489)) (node (lf 4228243499) (lf 1026932871938015284) (lf 4228243499) (lf 4228243499)) (node (lf 1062962225558880396) (lf 1044931879700398088) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3195139) (lf 7969876242132420296752) (lf 3195139) (lf 3195139))) (node (node (lf 972878685320429704) (lf 1035940071326973963) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 100617327796375) (lf 8412580091001303466042) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272265) (lf 855785093665898508) (lf 15101272265) (lf 15101272265)) (lf 3522857))) (node (node (node (lf 1204357) (lf 3359079) (lf 1204357) (lf 1204357)) (node (lf 15101075617) (lf 8412616103305648078876) (lf 15101075617) (lf 15101075617)) (node (lf 106115557105825) (lf 8486511192379956658252) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407277777063) (lf 828753601236353050) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81000833945388945089052676) (lf 85769020735499) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1400875) (lf 8486421102795223040044) (lf 1400875) (lf 1400875)) (node (lf 4899528773) (lf 6493929528659879837704) (lf 4899528773) (lf 4899528773)) (node (lf 958565) (lf 828755801064947750) (lf 958565) (lf 958565))) (node (node (lf 10403111059) (lf 1026922976333217799) (lf 10403111059) (lf 10403111059)) (node (lf 3288719405) (lf 126450951569460) (lf 3288719405) (lf 3288719405)) (node (lf 14966972615) (lf 1044942874816839688) (lf 14966972615) (lf 14966972615)) (node (lf 3195149) (lf 1071964475802632260) (lf 3195149) (lf 3195149))) (node (node (lf 1286173) (lf 1035951068658057312) (lf 1286173) (lf 1286173)) (node (lf 34638576115755) (lf 1035930175722405946) (lf 34638576115755) (lf 34638576115755)) (node (lf 6376054815) (lf 828750302298767380) (lf 6376054815) (lf 6376054815)) (lf 3506485))) (node (node (node (lf 1409359877) (lf 3539313) (lf 1409359877) (lf 1409359877)) (node (lf 12013887651) (lf 8486529180390187106332) (lf 12013887651) (lf 12013887651)) (node (lf 13624713411) (lf 126450951569494) (lf 13624713411) (lf 13624713411)) (node (lf 128108608659657) (lf 7305703374689027883040) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 385035) (lf 1116987273641295883) (lf 385035) (lf 385035)) (node (lf 11068262641749675245580) (lf 900819985864507444) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 128107668906181) (lf 828750301493461000) (lf 128107668906181) (lf 128107668906181)) (node (lf 136356019617974) (lf 1044939578295173158) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 10256632915856606773254) (lf 1026926274868150279) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105564995960976) (lf 864791191127326774) (lf 105564995960976) (lf 105564995960976)) (node (lf 1769668) (lf 6493920523659648335884) (lf 1769668) (lf 1769668)) (node (lf 3162391) (lf 8191327250706466537534) (lf 3162391) (lf 3162391))) (node (node (lf 103914386186381) (lf 1117019159478976523) (lf 103914386186381) (lf 103914386186381)) (node (lf 855787295844155546) (lf 9150485886046581620800) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 141302345490649) (lf 127555698065428) (lf 141302345490649) (lf 141302345490649)) (lf 3350935))) (node (node (node (lf 11074183301) (lf 3391869) (lf 11074183301) (lf 11074183301)) (node (lf 88255274414894044026257412) (lf 1116987273641361452) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13490495683) (lf 101165808132128) (lf 13490495683) (lf 13490495683)) (node (lf 15906676941) (lf 7969876233336327274528) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695879) (lf 125351036878859) (lf 1695879) (lf 1695879)) (node (lf 103915728511117) (lf 918839882200645684) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893198019) (lf 7231871349203642138632) (lf 13893198019) (lf 13893198019)) (node (lf 1153058409375531192) (lf 127555698245674) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 14563860617) (lf 1008916276754251848) (lf 14563860617) (lf 14563860617)) (node (lf 11363716796102272647188) (lf 1035927976699150390) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 103367511405016791359471638) (lf 8781343810401557757964) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3490077)) (node (node (lf 4228112407) (lf 1026906483658752028) (lf 4228112407) (lf 4228112407)) (node (lf 4362592303) (lf 8486529200181396406336) (lf 4362592303) (lf 4362592303)) (node (lf 15369789603) (lf 6494001593950499291158) (lf 15369789603) (lf 15369789603)) (lf 3293511)))) (node (node (node (node (lf 548869) (lf 3178845) (lf 548869) (lf 548869)) (node (lf 10625756967207516225552) (lf 9150422815860589019164) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 35738356162593) (lf 9150593976835685220424) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029808365639) (lf 8191210135125922136086) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1138699) (lf 864776894657298443) (lf 1138699) (lf 1138699)) (node (lf 1035923583015338118) (lf 8486367059599694495788) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217785703672605851654) (lf 5534689829625983565832) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 958563) (lf 8781442902787499622436) (lf 958563) (lf 958563))) (node (node (lf 11879456905) (lf 1026920779659116598) (lf 11879456905) (lf 11879456905)) (node (lf 7449600047) (lf 123151745466420) (lf 7449600047) (lf 7449600047)) (node (lf 647239) (lf 891813890416492552) (lf 647239) (lf 647239)) (node (lf 3318163) (lf 8781541988576371720240) (lf 3318163) (lf 3318163))) (node (node (lf 10404098780955983101962) (lf 1117004867103031372) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 7010591510958326464662) (lf 900822185827434554) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1818826) (lf 127555697999884) (lf 1818826) (lf 1818826)) (lf 3260715))) (node (node (node (lf 1204359) (lf 3359083) (lf 1204359) (lf 1204359)) (node (lf 2617548835) (lf 8412634117704157593628) (lf 2617548835) (lf 2617548835)) (node (lf 7121298999747529801888) (lf 1026932872340865100) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407143526599) (lf 891813891624452122) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112710479126669) (lf 94561490010119) (lf 112710479126669) (lf 112710479126669)) (node (lf 90068884532267569981440010) (lf 1035922479141011500) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 4899528713) (lf 7453160220494521352200) (lf 4899528713) (lf 4899528713)) (node (lf 8121147495) (lf 7305703377987562766374) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 102261695397899) (lf 1220629) (lf 1220629)) (node (lf 4362477613) (lf 7527109351664846848054) (lf 4362477613) (lf 4362477613)) (node (lf 6510207049) (lf 8781541966586139164680) (lf 6510207049) (lf 6510207049)) (node (lf 3326221) (lf 1071965575314260038) (lf 3326221) (lf 3326221))) (node (node (lf 15944730714125) (lf 1117015861950873696) (lf 15944730714125) (lf 15944730714125)) (node (lf 1414164371814629402) (lf 1008908578226700346) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123160269275294) (lf 6493992585651732906004) (lf 123160269275294) (lf 123160269275294)) (lf 3424567))) (node (node (node (lf 2483134469) (lf 3506547) (lf 2483134469) (lf 2483134469)) (node (lf 3557072931) (lf 9150620974244193681436) (lf 3557072931) (lf 3557072931)) (node (lf 15235375299) (lf 1026943867457142880) (lf 15235375299) (lf 15235375299)) (node (lf 136355080093924) (lf 882806692772347936) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 647215) (lf 105557411659787) (lf 647215) (lf 647215)) (node (lf 1351106279510409228) (lf 1026920777309929524) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 972888033719779464) (lf 8191075019440519381000) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1693419988264583256) (lf 8191246172719034187814) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 84023517546408279781031942) (lf 105562176831552) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3959857203) (lf 8265042165009354391606) (lf 3959857203) (lf 3959857203)) (node (lf 14497120404) (lf 7305577262904345001996) (lf 14497120404) (lf 14497120404)) (node (lf 3293463) (lf 8781541999571487998020) (lf 3293463) (lf 3293463))) (node (node (lf 846764701413228692) (lf 774704901304713244) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12685107357) (lf 8486421113790339317824) (lf 12685107357) (lf 12685107357)) (node (lf 123709958062240) (lf 7969876226739257507860) (lf 123709958062240) (lf 123709958062240)) (lf 3473729))) (node (node (node (lf 1105927) (lf 3506557) (lf 1105927) (lf 1105927)) (node (lf 125355869642914) (lf 819749695953223724) (lf 125355869642914) (lf 125355869642914)) (node (lf 15369543875) (lf 1071953476190060592) (lf 15369543875) (lf 15369543875)) (node (lf 1957999) (lf 1044943975939096608) (lf 1957999) (lf 1957999))) (node (node (lf 7600842271574581133446) (lf 9060565044) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 6936768500368374268044) (lf 1035933474257109044) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6241755211) (lf 8191102041038283653128) (lf 6241755211) (lf 6241755211)) (node (lf 2105533) (lf 855785096081817648) (lf 2105533) (lf 2105533))) (node (node (lf 14563942549) (lf 1026930672914726923) (lf 14563942549) (lf 14563942549)) (node (lf 11437512784544503578662) (lf 1008906379203444790) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426882121) (lf 8781370831999322030092) (lf 66526426882121) (lf 66526426882121)) (lf 3244321)) (node (node (lf 10805829783) (lf 6863008536317934354460) (lf 10805829783) (lf 10805829783)) (node (lf 4228309039) (lf 9150620994035402981440) (lf 4228309039) (lf 4228309039)) (node (lf 1603345245797105732) (lf 7305676347593705472022) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3195211)))) (node (node (node (node (lf 286731) (lf 3440993) (lf 286731) (lf 286731)) (node (lf 12953329823) (lf 8265006121918684200988) (lf 12953329823) (lf 12953329823)) (node (lf 106115691421881) (lf 9150620998433449492552) (lf 106115691421881) (lf 106115691421881)) (node (lf 13208400242012121219142) (lf 8191246163922941165590) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 614411) (lf 918820090991050763) (lf 614411) (lf 614411)) (node (lf 3288653861) (lf 900814489246040108) (lf 3288653861) (lf 3288653861)) (node (lf 127007083520195) (lf 7305577260705321746440) (lf 127007083520195) (lf 127007083520195)) (node (lf 811059) (lf 972878685588357156) (lf 811059) (lf 811059))) (node (node (lf 1543675923) (lf 1116992772206690358) (lf 1543675923) (lf 1543675923)) (node (lf 16040468655) (lf 136347495612468) (lf 16040468655) (lf 16040468655)) (node (lf 6375989323) (lf 127555697967112) (lf 6375989323) (lf 6375989323)) (node (lf 3547567) (lf 891817192172601406) (lf 3547567) (lf 3547567))) (node (node (lf 10671595675) (lf 126452897726550) (lf 10671595675) (lf 10671595675)) (node (lf 9076653869361651826838) (lf 900822187169611834) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321741) (lf 7969885229540465754124) (lf 6510321741) (lf 6510321741)) (lf 3440941))) (node (node (node (lf 1335435) (lf 3506539) (lf 1335435) (lf 1335435)) (node (lf 6644129827) (lf 1026906483659030556) (lf 6644129827) (lf 6644129827)) (node (lf 9445602264933327044768) (lf 1117004865827848268) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407143297191) (lf 7305649331493499338784) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552966797) (lf 900814492534374444) (lf 112711552966797) (lf 112711552966797)) (node (lf 783720904639398026) (lf 1008900881645305900) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5973286921) (lf 6125012661583527231496) (lf 5973286921) (lf 5973286921)) (node (lf 974935) (lf 855785095410728998) (lf 974935) (lf 974935))) (node (node (lf 10537312403) (lf 900825487650652224) (lf 10537312403) (lf 10537312403)) (node (lf 401425) (lf 8486340043499488362550) (lf 401425) (lf 401425)) (node (lf 794701) (lf 8781650052977196253192) (lf 794701) (lf 794701)) (node (lf 3260687) (lf 127557845844056) (lf 3260687) (lf 3260687))) (node (node (lf 51129505521677) (lf 125351439925255) (lf 51129505521677) (lf 51129505521677)) (node (lf 105016045559963) (lf 9150620990736868098106) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690051105) (lf 8191102047635353419796) (lf 53332690051105) (lf 53332690051105)) (lf 3440955))) (node (node (node (lf 4630814725) (lf 3424633) (lf 4630814725) (lf 4630814725)) (node (lf 3020201989) (lf 864785690750517292) (lf 3020201989) (lf 3020201989)) (node (lf 55530236715075) (lf 1117015860944126048) (lf 55530236715075) (lf 55530236715075)) (node (lf 136355080077512) (lf 999900283084193824) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1302673) (lf 109955995041803) (lf 1302673) (lf 1302673)) (node (lf 103915460059301) (lf 864793387331960884) (lf 103915460059301) (lf 103915460059301)) (node (lf 1044953874296242312) (lf 7231862342004387381256) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 141303956185305) (lf 8781623047872106397734) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10805764245) (lf 1116998270033264704) (lf 10805764245) (lf 10805764245)) (node (lf 12282388643) (lf 9150485880549023481910) (lf 12282388643) (lf 12282388643)) (node (lf 52232641470535) (lf 1044916486805815308) (lf 52232641470535) (lf 52232641470535)) (node (lf 3244315) (lf 1044953874094030918) (lf 3244315) (lf 3244315))) (node (node (lf 1302559) (lf 8264916049926136627228) (lf 1302559) (lf 1302559)) (node (lf 864795044787617948) (lf 1026926274868330560) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1859683) (lf 1044943975133790228) (lf 1859683) (lf 1859683)) (lf 3178821))) (node (node (node (lf 581639) (lf 3408255) (lf 581639) (lf 581639)) (node (lf 125355869642884) (lf 819749697295401004) (lf 125355869642884) (lf 125355869642884)) (node (lf 13490495621) (lf 1071978764957499486) (lf 13490495621) (lf 13490495621)) (node (lf 7449927759) (lf 6494001601647080685604) (lf 7449927759) (lf 7449927759))) (node (node (lf 3288473613) (lf 136347495333899) (lf 3288473613) (lf 3288473613)) (node (lf 8707709974640019669132) (lf 109956934729780) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6241755149) (lf 7231889363602151653384) (lf 6241755149) (lf 6241755149)) (node (lf 210014640652382) (lf 972878686393663536) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 12416458889) (lf 1035937872303685643) (lf 12416458889) (lf 12416458889)) (node (lf 101717107957911) (lf 9150611981338590085174) (lf 101717107957911) (lf 101717107957911)) (node (lf 1549304248956297288) (lf 7305658327697637818380) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 3162407)) (node (node (lf 12819095707) (lf 8264961085922410414108) (lf 12819095707) (lf 12819095707)) (node (lf 106115691405487) (lf 8412634141893413404744) (lf 106115691405487) (lf 106115691405487)) (node (lf 128108474425541) (lf 7305703369191469744150) (lf 128108474425541) (lf 128108474425541)) (lf 3490125)))) (node (node (node (node (lf 548899) (lf 3391845) (lf 548899) (lf 548899)) (node (lf 106113677893777) (lf 9150449837458353291292) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691323553) (lf 1035940071327055948) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608643271) (lf 8781623039076013375510) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1663115) (lf 1035913685262712860) (lf 1663115) (lf 1663115)) (node (lf 162730942447652) (lf 900814490588217388) (lf 162730942447652) (lf 162730942447652)) (node (lf 1035937878814244998) (lf 5903633718300100444168) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2023603) (lf 7969885242734605287460) (lf 2023603) (lf 2023603))) (node (node (lf 1812127763) (lf 102263641784378) (lf 1812127763) (lf 1812127763)) (node (lf 12819226791) (lf 1117015860944044084) (lf 12819226791) (lf 12819226791)) (node (lf 7449862223) (lf 7969849198544423469064) (lf 7449862223) (lf 7449862223)) (node (lf 3227913) (lf 1071961177267748926) (lf 3227913) (lf 3227913))) (node (node (lf 102815008776339) (lf 136347495612427) (lf 102815008776339) (lf 102815008776339)) (node (lf 16711622839) (lf 8486421110491804434490) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 1071984264059142156) (lf 1826911) (lf 1826911)) (lf 3375413))) (node (node (node (lf 1597603) (lf 3408241) (lf 1597603) (lf 1597603)) (node (lf 15235063971) (lf 8412724189696705167388) (lf 15235063971) (lf 15235063971)) (node (lf 5033730115) (lf 1117015860944044118) (lf 5033730115) (lf 5033730115)) (node (lf 9076843046387410583718) (lf 7305676353091263610912) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7527046286980976582794) (lf 1026915279751708679) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055131685) (lf 9150611975841031946284) (lf 26941055131685) (lf 26941055131685)) (node (lf 110514274869385) (lf 7969687068957837836296) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986667575) (lf 972878685722574886) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312389) (lf 105562176667712) (lf 10537312389) (lf 10537312389)) (node (lf 864788446912544912) (lf 864791189785149494) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12396644405983100600336) (lf 5903624713299868942348) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 3195157) (lf 130857454469230) (lf 3195157) (lf 3195157))) (node (node (lf 10478164980977407000588) (lf 1117018059967332363) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105015911211163) (lf 8265042170506912530496) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321753) (lf 1044931880505704468) (lf 6510321753) (lf 6510321753)) (lf 3244351))) (node (node (node (lf 13221568645) (lf 3539321) (lf 13221568645) (lf 13221568645)) (node (lf 6778298373) (lf 1008900880973856812) (lf 6778298373) (lf 6778298373)) (node (lf 97926681079912863791333380) (lf 1117019159479009382) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1630363545429098570) (lf 7305766425083811184672) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1433739) (lf 123154362794036) (lf 1433739) (lf 1433739)) (node (lf 130303739125901) (lf 1026922976333217844) (lf 130303739125901) (lf 130303739125901)) (node (lf 12175328513094859710474) (lf 6272640657369000624136) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 1153058410315186392) (lf 7305703380186586021930) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10805764233) (lf 109960223178824) (lf 10805764233) (lf 10805764233)) (node (lf 837769598262853778) (lf 918834386655871030) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 65427317907479) (lf 8781325796003048243212) (lf 65427317907479) (lf 65427317907479)) (node (lf 3375389) (lf 1044957173836922968) (lf 3375389) (lf 3375389))) (node (node (lf 6375612447) (lf 864776894657495068) (lf 6375612447) (lf 6375612447)) (node (lf 35738356244511) (lf 8412724209487914467392) (lf 35738356244511) (lf 35738356244511)) (node (lf 6778806307) (lf 828750302432985110) (lf 6778806307) (lf 6778806307)) (lf 3162439))) (node (node (node (lf 1630343) (lf 3539327) (lf 1630343) (lf 1630343)) (node (lf 6912598055) (lf 8264979109117012951084) (lf 6912598055) (lf 6912598055)) (node (lf 125907840311429) (lf 5903588682303826657288) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040902862) (lf 828755800930730020) (lf 16040902862) (lf 16040902862))) (node (node (lf 139273) (lf 864791188308672523) (lf 139273) (lf 139273)) (node (lf 3288719399) (lf 109958276907060) (lf 3288719399) (lf 3288719399)) (node (lf 130305886822541) (lf 7231916385199915925512) (lf 130305886822541) (lf 130305886822541)) (node (lf 17249018049) (lf 7305766433879904206896) (lf 17249018049) (lf 17249018049))) (node (node (lf 828750302433935496) (lf 1117002667811340360) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 135802102669479) (lf 7379562422871689527354) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885001) (lf 7231916387398939181068) (lf 16711885001) (lf 16711885001)) (lf 3309863)) (node (node (lf 14966841503) (lf 9150404801462079504412) (lf 14966841503) (lf 14966841503)) (node (lf 105015911309471) (lf 1008916274136924232) (lf 105015911309471) (lf 105015911309471)) (node (lf 128108474179749) (lf 8781442895090918227990) (lf 128108474179749) (lf 128108474179749)) (lf 3260753))))) (node (node (node (node (node (lf 90117) (lf 3227993) (lf 90117) (lf 90117)) (node (lf 10625756950164884652048) (lf 8412553052910864777244) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 864796144030826654) (lf 8412724213885960978504) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1062975421309026468) (lf 1071957876451164182) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 13490004101) (lf 819740903148535836) (lf 13490004101) (lf 13490004101)) (node (lf 127005875298467) (lf 864785692227010604) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630687899719) (lf 7305541231908302716936) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407076245678) (lf 7969786163542802956324) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10805715085) (lf 918834388602028086) (lf 10805715085) (lf 10805715085)) (node (lf 7449468971) (lf 1035940071326974004) (lf 7449468971) (lf 7449468971)) (node (lf 129756131000460) (lf 8781442887394336833544) (lf 129756131000460) (lf 129756131000460)) (node (lf 3227907) (lf 7453376415266868084784) (lf 3227907) (lf 3227907))) (node (node (lf 972878685320413320) (lf 112157300195339) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 105015642742935) (lf 8486367067296275890234) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711950553) (lf 882806691430170636) (lf 16711950553) (lf 16711950553)) (lf 3162411))) (node (node (node (lf 1335429) (lf 3408231) (lf 1335429) (lf 1335429)) (node (lf 123708011454609) (lf 8486403079600620503068) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115288670369) (lf 1008918473831350348) (lf 106115288670369) (lf 106115288670369)) (node (lf 135805324288199) (lf 7305658335394219212826) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 81000834017446539126980612) (lf 1116978477548142599) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 58827831877675) (lf 918828889097732140) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933166964805) (lf 828744803935240200) (lf 48933166964805) (lf 48933166964805)) (node (lf 958517) (lf 828759099599880230) (lf 958517) (lf 958517))) (node (node (lf 12013723795) (lf 1026922978682372154) (lf 12013723795) (lf 12013723795)) (node (lf 35737416622125) (lf 1117019159478976564) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040714439) (lf 7969885227341442498568) (lf 16040714439) (lf 16040714439)) (node (lf 3244301) (lf 972886383511928902) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236565) (lf 1035951066443415563) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576050203) (lf 1116994970223034426) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913153249393488019486) (lf 7231844334202947633172) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3522869))) (node (node (node (lf 2483101701) (lf 3359091) (lf 2483101701) (lf 2483101701)) (node (lf 15235113123) (lf 1026906484061798428) (lf 15235113123) (lf 15235113123)) (node (lf 15235326147) (lf 1117019159478976598) (lf 15235326147) (lf 15235326147)) (node (lf 136904835915977) (lf 7969786161343779700768) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 385031) (lf 100064618266676) (lf 385031) (lf 385031)) (node (lf 1351106279510458404) (lf 918834384642424884) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 119310502109321) (lf 7231844327605877866504) (lf 119310502109321) (lf 119310502109321)) (node (lf 2039929) (lf 7305793449980110340134) (lf 2039929) (lf 2039929))) (node (node (lf 10256777031044682629126) (lf 1026926277217255488) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105564995944592) (lf 9150449851752004452406) (lf 105564995944592) (lf 105564995944592)) (node (lf 1769620) (lf 828743704692031500) (lf 1769620) (lf 1769620)) (node (lf 3211543) (lf 1044953873557159998) (lf 3211543) (lf 3211543))) (node (node (lf 88521223348365) (lf 1117019160754192486) (lf 88521223348365) (lf 88521223348365)) (node (lf 846779546229620890) (lf 918839882871832640) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123710025179297) (lf 1071957876316946452) (lf 123710025179297) (lf 123710025179297)) (lf 3375425))) (node (node (node (lf 13221666949) (lf 3416479) (lf 13221666949) (lf 13221666949)) (node (lf 125905692565667) (lf 6863008545114027376684) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907571876035) (lf 101166210785318) (lf 125907571876035) (lf 125907571876035)) (node (lf 15906676909) (lf 8781532972581023940640) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433759) (lf 125353654517812) (lf 1433759) (lf 1433759)) (node (lf 130304007577741) (lf 105558888153140) (lf 130304007577741) (lf 130304007577741)) (node (lf 927853687049044106) (lf 7305658325498614562824) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 958557) (lf 8781541985277836836906) (lf 958557) (lf 958557))) (node (node (lf 14564139159) (lf 1008916277022687304) (lf 14564139159) (lf 14564139159)) (node (lf 1387172460461588500) (lf 1116992771199778870) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1777753) (lf 6493974566855176880140) (lf 1777753) (lf 1777753)) (lf 3522845)) (node (node (lf 6375596055) (lf 1035913683047710748) (lf 6375596055) (lf 6375596055)) (node (lf 4362592287) (lf 1026926275271098432) (lf 4362592287) (lf 4362592287)) (node (lf 15504007363) (lf 828753600967917590) (lf 15504007363) (lf 15504007363)) (lf 3342663)))) (node (node (node (node (lf 155655) (lf 3277151) (lf 155655) (lf 155655)) (node (lf 10625756967207516209168) (lf 7379562406379015110684) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 175926223028272) (lf 1026930673317609544) (lf 175926223028272) (lf 175926223028272)) (node (lf 56631493189671) (lf 8781505945485701529622) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 106507) (lf 900805692213133319) (lf 106507) (lf 106507)) (node (lf 1035927981061849222) (lf 864785693569187884) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217821735768226848774) (lf 5903624711100845686792) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 974947) (lf 855785095276511268) (lf 974947) (lf 974947))) (node (node (lf 11879587985) (lf 1035927978913873974) (lf 11879587985) (lf 11879587985)) (node (lf 11879702699) (lf 125351037157428) (lf 11879702699) (lf 11879702699)) (node (lf 778319) (lf 909828288926007304) (lf 778319) (lf 778319)) (node (lf 3350935) (lf 1044953872617635888) (lf 3350935) (lf 3350935))) (node (node (lf 10404224882845128286218) (lf 123154362794070) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 9076653869361651925158) (lf 8265042167208377647162) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1818778) (lf 1071957875780075532) (lf 1818778) (lf 1818778)) (lf 3309867))) (node (node (node (lf 1335431) (lf 3391851) (lf 1335431) (lf 1335431)) (node (lf 2885984291) (lf 8486421093999130017820) (lf 2885984291) (lf 2885984291)) (node (lf 9445602264933595545776) (lf 9150611993433217990732) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407143526567) (lf 7305793443383040573466) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112711552868493) (lf 94561490010123) (lf 112711552868493) (lf 112711552868493)) (node (lf 102816082665643) (lf 1116987273641639980) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933166964745) (lf 7969669054559328321544) (lf 48933166964745) (lf 48933166964745)) (node (lf 8121147479) (lf 7969786164642314584102) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182836931262867980292) (lf 1116994971229945914) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 401453) (lf 837769592020877366) (lf 401453) (lf 401453)) (node (lf 647241) (lf 8191327221019652587528) (lf 647241) (lf 647241)) (node (lf 3162383) (lf 127556906319946) (lf 3162383) (lf 3162383))) (node (node (lf 51129237069845) (lf 1117015860944044043) (lf 51129237069845) (lf 51129237069845)) (node (lf 1414164371814563866) (lf 9150593969139103825978) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1843297) (lf 7305649324896429572116) (lf 1843297) (lf 1843297)) (lf 3522871))) (node (node (node (lf 4630618117) (lf 3252619) (lf 4630618117) (lf 4630618117)) (node (lf 6778298403) (lf 1116978477548781596) (lf 6778298403) (lf 6778298403)) (node (lf 1017924579749298371) (lf 9150612004428334268512) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 128108541542600) (lf 891813892027105312) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 81605370723245044590002182) (lf 105562444922932) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292645) (lf 1035927976698888244) (lf 97318390292645) (lf 97318390292645)) (node (lf 1044945627757707400) (lf 1044923083607244808) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 206716307144792) (lf 1044943976341749798) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 12282159251) (lf 105560230330379) (lf 12282159251) (lf 12282159251)) (node (lf 3557187603) (lf 8412616117599299239990) (lf 3557187603) (lf 3557187603)) (node (lf 52232775721031) (lf 7453151215494289850380) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326231) (lf 1044953873959813188) (lf 3326231) (lf 3326231))) (node (node (lf 846764701413228684) (lf 6715389547731715719196) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953559213) (lf 918839884214009920) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564909216) (lf 8781532965983954173972) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3506497))) (node (node (node (lf 73735) (lf 3539325) (lf 73735) (lf 73735)) (node (lf 1026915284114751620) (lf 8264961094718503436332) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758963909) (lf 130854232694894) (lf 13758963909) (lf 13758963909)) (node (lf 7449960551) (lf 8781541979780278698016) (lf 7449960551) (lf 7449960551))) (node (node (lf 1187857) (lf 7113965579) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488486564) (lf 105560230330420) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5167996941) (lf 1044926382142177288) (lf 5167996941) (lf 5167996941)) (node (lf 1941693) (lf 882806693846089776) (lf 1941693) (lf 1941693))) (node (node (lf 12416360585) (lf 1026930675532202056) (lf 12416360585) (lf 12416360585)) (node (lf 11437512784544503578646) (lf 9150593966940080570422) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769417) (lf 6493992581253686394892) (lf 66526963769417) (lf 66526963769417)) (lf 3277089)) (node (node (lf 12819112095) (lf 7084369465202851627036) (lf 12819112095) (lf 12819112095)) (node (lf 4228309023) (lf 1116998268758081600) (lf 4228309023) (lf 4228309023)) (node (lf 1603345245797105700) (lf 828759098526138390) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3244363)))) (node (node (node (node (lf 548875) (lf 3490145) (lf 548875) (lf 548875)) (node (lf 10805813393) (lf 8412580074508629049372) (lf 10805813393) (lf 10805813393)) (node (lf 106115691421873) (lf 1117002666804592712) (lf 106115691421873) (lf 106115691421873)) (node (lf 13208400242012121219110) (lf 1044943975268007958) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1155211) (lf 85770967367708) (lf 1155211) (lf 1155211)) (node (lf 2617548809) (lf 8265042159511796252716) (lf 2617548809) (lf 2617548809)) (node (lf 127007486189767) (lf 7969660047360073564168) (lf 127007486189767) (lf 127007486189767)) (node (lf 679987) (lf 999900283352629284) (lf 679987) (lf 679987))) (node (node (lf 1812111379) (lf 1116992771199516683) (lf 1812111379) (lf 1812111379)) (node (lf 11745452199) (lf 1026943867054456884) (lf 11745452199) (lf 11745452199)) (node (lf 7449731147) (lf 1071957875511640072) (lf 7449731147) (lf 7449731147)) (node (lf 3383707) (lf 972881985465417790) (lf 3383707) (lf 3383707))) (node (node (lf 102814874558611) (lf 126453166162006) (lf 102814874558611) (lf 102814874558611)) (node (lf 9076653868811560468630) (lf 9150485882748046737466) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321693) (lf 1044943974596919308) (lf 6510321693) (lf 6510321693)) (lf 3457325))) (node (node (node (lf 1597579) (lf 3539307) (lf 1597579) (lf 1597579)) (node (lf 11208532131) (lf 1035913683047989276) (lf 11208532131) (lf 11208532131)) (node (lf 9445602263833815416992) (lf 1026943867054456918) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9076870068535266394310) (lf 828753601639006240) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 6346382602072256233604) (lf 918828887084204039) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 837765199746654346) (lf 9150593961442522431532) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12101460469257547055112) (lf 6493947543058389352456) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 974903) (lf 882806693175001126) (lf 974903) (lf 974903))) (node (node (lf 10537312389) (lf 900825483422728203) (lf 10537312389) (lf 10537312389)) (node (lf 4362477585) (lf 9150422830154240180278) (lf 4362477585) (lf 4362477585)) (node (lf 630801) (lf 1071984263790706696) (lf 630801) (lf 630801)) (node (lf 3293455) (lf 1071975470918910040) (lf 3293455) (lf 3293455))) (node (node (lf 51129237020685) (lf 125351439925259) (lf 51129237020685) (lf 51129237020685)) (node (lf 103916399583387) (lf 1116994970223198266) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510338137) (lf 7010555462912068419604) (lf 6510338137) (lf 6510338137)) (lf 3473723))) (node (node (node (lf 9463472261) (lf 3449251) (lf 9463472261) (lf 9463472261)) (node (lf 6778363941) (lf 900814488306352172) (lf 6778363941) (lf 6778363941)) (node (lf 55530505183301) (lf 1035953265735155812) (lf 55530505183301) (lf 55530505183301)) (node (lf 61030076801099) (lf 127555698163744) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1433745) (lf 112155286732811) (lf 1433745) (lf 1433745)) (node (lf 95119232770189) (lf 900822184887795764) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 7305649318299359805448) (lf 1663051) (lf 1663051)) (node (lf 141303956185273) (lf 1044957170481479718) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10134659209) (lf 918844280247222279) (lf 10134659209) (lf 10134659209)) (node (lf 12282388627) (lf 918834385313693750) (lf 12282388627) (lf 12282388627)) (node (lf 47834326425623) (lf 8781316788803793485836) (lf 47834326425623) (lf 47834326425623)) (node (lf 3277083) (lf 8781623065464292442182) (lf 3277083) (lf 3277083))) (node (node (lf 2214846491) (lf 8412490002516081475612) (lf 2214846491) (lf 2214846491)) (node (lf 1564735) (lf 1035933474257289280) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 8781541973183208931348) (lf 6913040483) (lf 6913040483)) (lf 3195205))) (node (node (node (lf 1122439) (lf 3441023) (lf 1122439) (lf 1122439)) (node (lf 1368103) (lf 9150404810258172526636) (lf 1368103) (lf 1368103)) (node (lf 125907571875973) (lf 5460866824533992112136) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449927727) (lf 828753601907441700) (lf 7449927727) (lf 7449927727))) (node (node (lf 139277) (lf 136348770959412) (lf 139277) (lf 139277)) (node (lf 8707709976289488437388) (lf 1008916274136809524) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12249052438445024641036) (lf 7305676339897124077576) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 210014640652350) (lf 999900284157935664) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 14563942537) (lf 109958276907015) (lf 14563942537) (lf 14563942537)) (node (lf 105015777091751) (lf 1035927976967716918) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272265) (lf 1044926382410612748) (lf 15101272265) (lf 15101272265)) (lf 3211559)) (node (node (lf 14966579355) (lf 8412535038512355262492) (lf 14966579355) (lf 14966579355)) (node (lf 106115691405471) (lf 8486421118188385828936) (lf 106115691405471) (lf 106115691405471)) (node (lf 125909316706469) (lf 7453277321781414592534) (lf 125909316706469) (lf 125909316706469)) (lf 3178833)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424613) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123705863938193) (lf 7527172387765978988572) (lf 123705863938193) (lf 123705863938193)) (node (lf 141300197744817) (lf 112157300277324) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108608643239) (lf 1071984264730230806) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1155085) (lf 1035913683047514123) (lf 1155085) (lf 1155085)) (node (lf 162730271342600) (lf 9150485875051465343020) (lf 162730271342600) (lf 162730271342600)) (node (lf 1035941177416278150) (lf 6051207670890045292552) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1859763) (lf 1044943976207532068) (lf 1859763) (lf 1859763))) (node (node (lf 10134659219) (lf 1008908580172857402) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 1035953265466703924) (lf 16040452263) (lf 16040452263)) (node (lf 13893198023) (lf 7305793433487435923464) (lf 13893198023) (lf 13893198023)) (node (lf 3260681) (lf 891820490707484740) (lf 3260681) (lf 3260681))) (node (node (lf 12550660251) (lf 1026943867054456839) (lf 12550660251) (lf 12550660251)) (node (lf 16711688377) (lf 918836585679126586) (lf 16711688377) (lf 16711688377)) (node (lf 6510338135) (lf 6493929535256949604372) (lf 6510338135) (lf 6510338135)) (lf 3391797))) (node (node (node (lf 7158066364012550996100) (lf 3441009) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 8486511165991677591580) (lf 11476983971) (lf 11476983971)) (node (lf 5033746499) (lf 1035953265466703958) (lf 5033746499) (lf 5033746499)) (node (lf 9076870068535266164902) (lf 828759099197227040) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7527046286980775231620) (lf 1026915279751708683) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941055131661) (lf 9150620983040286703660) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107668906183) (lf 6051252706886319079432) (lf 128107668906183) (lf 128107668906183)) (node (lf 16712130791) (lf 999900283486847014) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 105558888153099) (lf 1237015) (lf 1237015)) (node (lf 105564995961004) (lf 8265006136212335362102) (lf 105564995961004) (lf 105564995961004)) (node (lf 5839151171) (lf 6051198665889813790732) (lf 5839151171) (lf 5839151171)) (node (lf 3227925) (lf 7969885257028256448574) (lf 3227925) (lf 3227925))) (node (node (lf 88521223397525) (lf 1117018061242564708) (lf 88521223397525) (lf 88521223397525)) (node (lf 102816351084699) (lf 8412616123096857378880) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321697) (lf 855785094202769428) (lf 6510321697) (lf 6510321697)) (lf 3277119))) (node (node (node (lf 10000375941) (lf 3187075) (lf 10000375941) (lf 10000375941)) (node (lf 29140078338053) (lf 1026915279751774252) (lf 29140078338053) (lf 29140078338053)) (node (lf 11953940559313576148996) (lf 675614718748180488) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1630363545429098538) (lf 7969849211738563002400) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1695883) (lf 123151745187851) (lf 1695883) (lf 1695883)) (node (lf 103915728511141) (lf 102261695397940) (lf 103915728511141) (lf 103915728511141)) (node (lf 12175328513094792527882) (lf 6494001586253917896712) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1153058410315186360) (lf 1044931881982099498) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12416458903) (lf 109956934729739) (lf 12416458903) (lf 12416458903)) (node (lf 1387137825643986964) (lf 9150503894947532996662) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 65426780905495) (lf 6051225687487578062860) (lf 65426780905495) (lf 65426780905495)) (node (lf 3391773) (lf 1071984269159415896) (lf 3391773) (lf 3391773))) (node (node (lf 2080595991) (lf 900805692213329948) (lf 2080595991) (lf 2080595991)) (node (lf 4362592315) (lf 8486511185782886891584) (lf 4362592315) (lf 4362592315)) (node (lf 7181492323) (lf 7305631311597431685142) (lf 7181492323) (lf 7181492323)) (lf 3211591))) (node (node (node (lf 1122313) (lf 9060401163) (lf 1122313) (lf 1122313)) (node (lf 6912663591) (lf 8412553061706957799468) (lf 6912663591) (lf 6912663591)) (node (lf 15369543813) (lf 6124949611188743929864) (lf 15369543813) (lf 15369543813)) (node (lf 16040902830) (lf 828759099465662500) (lf 16040902830) (lf 16040902830))) (node (node (lf 3288604689) (lf 900819985864507399) (lf 3288604689) (lf 3288604689)) (node (lf 4228259887) (lf 1117002666804314164) (lf 4228259887) (lf 4228259887)) (node (lf 129756131049668) (lf 7305703361494888349704) (lf 129756131049668) (lf 129756131049668)) (node (lf 17248821441) (lf 7969849220534656024624) (lf 17248821441) (lf 17248821441))) (node (node (lf 972865490509791368) (lf 1117002668079775816) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 135802102669463) (lf 7527136375461634375738) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777865) (lf 7305703363693911605260) (lf 1777865) (lf 1777865)) (lf 3408169)) (node (node (lf 1318945) (lf 7084387479601361141788) (lf 1318945) (lf 1318945)) (node (lf 7084410014100092207262) (lf 1026930672914841672) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 130307497435301) (lf 855785094336987158) (lf 130307497435301) (lf 130307497435301)) (lf 3342673))))) (node (node (node (node (node (lf 155653) (lf 3277145) (lf 155653) (lf 155653)) (node (lf 10625756967207516225564) (lf 8486340029205837201436) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 860289795624386718) (lf 8486511190180933402696) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1062977070777794724) (lf 7305766419586253045782) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 13490069641) (lf 837755296490422283) (lf 13490069641) (lf 13490069641)) (node (lf 127005875364007) (lf 8265006130714777223212) (lf 127005875364007) (lf 127005875364007)) (node (lf 56630687883331) (lf 7969624018563054534664) (lf 56630687883331) (lf 56630687883331)) (node (lf 909361) (lf 8191147092427720228900) (lf 909361) (lf 909361))) (node (node (lf 11879456909) (lf 100064618528822) (lf 11879456909) (lf 11879456909)) (node (lf 4228243495) (lf 112157300195380) (lf 4228243495) (lf 4228243495)) (node (lf 1695823) (lf 855785093397463048) (lf 1695823) (lf 1695823)) (node (lf 3260675) (lf 7969885249331675054128) (lf 3260675) (lf 3260675))) (node (node (lf 1269787) (lf 1117004866834595916) (lf 1269787) (lf 1269787)) (node (lf 135802505322647) (lf 9150449853951027707962) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711885001) (lf 891813890684928012) (lf 16711885001) (lf 16711885001)) (lf 3195179))) (node (node (node (lf 1597573) (lf 3424615) (lf 1597573) (lf 1597573)) (node (lf 8265006124671624773776) (lf 900805694495195164) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 141300197695665) (lf 9150593979034708475980) (lf 141300197695665) (lf 141300197695665)) (node (lf 135805324288167) (lf 7305703371390492999706) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 81000834017453136398098442) (lf 1116978478555529244) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 90067113590792198824411146) (lf 9150503889449974857772) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 40136939708425) (lf 7231799291609604079624) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023543) (lf 7010555472807673069606) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 1035930177937129530) (lf 12013756563) (lf 12013756563)) (node (lf 401455) (lf 136347495776308) (lf 401455) (lf 401455)) (node (lf 16040845519) (lf 8191246156226359771144) (lf 16040845519) (lf 16040845519)) (node (lf 3260685) (lf 999907981276201030) (lf 3260685) (lf 3260685))) (node (node (lf 18143888236557) (lf 123154362876000) (lf 18143888236557) (lf 18143888236557)) (node (lf 32439015923739) (lf 8412724206189379584058) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101321423) (lf 7305631310497920057364) (lf 15101321423) (lf 15101321423)) (lf 3359031))) (node (node (node (lf 4630585349) (lf 3391859) (lf 4630585349) (lf 4630585349)) (node (lf 8338730055520019054755) (lf 9150611967044938924060) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624729795) (lf 136347495776342) (lf 13624729795) (lf 13624729795)) (node (lf 136904835899593) (lf 1044931881311010848) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 385055) (lf 100059182432267) (lf 385055) (lf 385055)) (node (lf 1351106279510458380) (lf 100061329932340) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 128106595131529) (lf 7305631303900850290696) (lf 128106595131529) (lf 128106595131529)) (node (lf 1693419988264583256) (lf 8191237165519779430438) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10256777044238822162438) (lf 1026926274868150283) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1466419) (lf 7527172402059630149686) (lf 1466419) (lf 1466419)) (node (lf 14497120404) (lf 7010429357724455305228) (lf 14497120404) (lf 14497120404)) (node (lf 3227927) (lf 1071984267414585406) (lf 3227927) (lf 3227927))) (node (node (lf 103914654638221) (lf 136347495776267) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953559227) (lf 8265060184905422045248) (lf 12953559227) (lf 12953559227)) (node (lf 141302345490593) (lf 7305766418486741418004) (lf 141302345490593) (lf 141302345490593)) (lf 3408193))) (node (node (node (lf 13221798021) (lf 3441021) (lf 13221798021) (lf 13221798021)) (node (lf 125905692565637) (lf 7379517379178834346028) (lf 125905692565637) (lf 125905692565637)) (node (lf 13758931139) (lf 1071947978631921702) (lf 13758931139) (lf 13758931139)) (node (lf 15906480301) (lf 7969885240535582031904) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695903) (lf 126452897726516) (lf 1695903) (lf 1695903)) (node (lf 103915460010125) (lf 1008911876090232884) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 7453232278088559411208) (lf 1679437) (lf 1679437)) (node (lf 25502318684) (lf 8781559999676346351658) (lf 25502318684) (lf 25502318684))) (node (node (lf 10805747849) (lf 1026930672914726919) (lf 10805747849) (lf 10805747849)) (node (lf 1499191) (lf 8412724203990356328502) (lf 1499191) (lf 1499191)) (node (lf 53332287348809) (lf 828750301761896460) (lf 53332287348809) (lf 53332287348809)) (lf 3178785)) (node (node (lf 6375858207) (lf 85769020932124) (lf 6375858207) (lf 6375858207)) (node (lf 34638576148527) (lf 9150611986836148224064) (lf 34638576148527) (lf 34638576148527)) (node (lf 15504007331) (lf 7305658333195195957270) (lf 15504007331) (lf 15504007331)) (lf 3490121)))) (node (node (node (node (lf 286727) (lf 3318163) (lf 286727) (lf 286727)) (node (lf 106113677910173) (lf 7527136358968959959068) (lf 106113677910173) (lf 106113677910173)) (node (lf 175926223028256) (lf 9150611991234194735176) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029808136231) (lf 8781532967083465801750) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 221195) (lf 900805696441352220) (lf 221195) (lf 221195)) (node (lf 1035927981531652230) (lf 9150449846254446313516) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 98531217821735768159698950) (lf 828743704423596040) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 974899) (lf 891813892295540772) (lf 974899) (lf 974899))) (node (node (lf 792721505079361672) (lf 100064618692662) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 11879702695) (lf 126450683002932) (lf 11879702695) (lf 11879702695)) (node (lf 909391) (lf 972878683709308936) (lf 909391) (lf 909391)) (node (lf 3449251) (lf 8781623053369664536624) (lf 3449251) (lf 3449251))) (node (node (lf 10404224882845061103626) (lf 123151745466379) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9076653869361651925142) (lf 8412616119798322495546) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14899822746) (lf 7969876222341210996748) (lf 14899822746) (lf 14899822746)) (lf 3375405))) (node (node (node (lf 1597575) (lf 3441003) (lf 1597575) (lf 1597575)) (node (lf 2886000675) (lf 918820093004709916) (lf 2886000675) (lf 2886000675)) (node (lf 9445602264933595545760) (lf 1035940071595622476) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 135805726941383) (lf 7969885237237047148570) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 95118293049477) (lf 819749693805658123) (lf 95118293049477) (lf 95118293049477)) (node (lf 102815948431523) (lf 8412724198492798189612) (lf 102815948431523) (lf 102815948431523)) (node (lf 5973286981) (lf 1044917586049024008) (lf 5973286981) (lf 5973286981)) (node (lf 8121147447) (lf 1044931881713664038) (lf 8121147447) (lf 8121147447))) (node (node (lf 1243008891726479364) (lf 1116994970222805003) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 4362477613) (lf 8264979114614571089974) (lf 4362477613) (lf 4362477613)) (node (lf 6510190665) (lf 1044953869933281288) (lf 6510190665) (lf 6510190665)) (node (lf 3211535) (lf 1071967774337515594) (lf 3211535) (lf 3211535))) (node (node (lf 18143888187405) (lf 1117015862219309152) (lf 18143888187405) (lf 18143888187405)) (node (lf 1414162721943142426) (lf 1026922976736215098) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332690051161) (lf 828753600833699860) (lf 53332690051161) (lf 53332690051161)) (lf 3359035))) (node (node (node (lf 2483200005) (lf 3375481) (lf 2483200005) (lf 2483200005)) (node (lf 55528894275619) (lf 819749693805723692) (lf 55528894275619) (lf 55528894275619)) (node (lf 1613893) (lf 1035951066711900256) (lf 1613893) (lf 1613893)) (node (lf 1117020816129425608) (lf 909828290536620064) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1187979) (lf 109955995041799) (lf 1187979) (lf 1187979)) (node (lf 97318390292621) (lf 100062672109620) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560262138234951729288) (lf 6493992579054663139336) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 141303956299961) (lf 8191327237512327004198) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 100615985488019) (lf 1116998269764829248) (lf 100615985488019) (lf 100615985488019)) (node (lf 3959873587) (lf 8486403093894271664182) (lf 3959873587) (lf 3959873587)) (node (lf 52232775720983) (lf 7969660049559096819724) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162395) (lf 1071984267817238596) (lf 3162395) (lf 3162395))) (node (node (lf 846763051944411276) (lf 7379472334386467536924) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559197) (lf 9150503900445091135552) (lf 12953559197) (lf 12953559197)) (node (lf 140752589668512) (lf 7969885233938512265236) (lf 140752589668512) (lf 140752589668512)) (lf 3522881))) (node (node (node (lf 188423) (lf 3359103) (lf 188423) (lf 188423)) (node (lf 125355399856260) (lf 8412535047308448284716) (lf 125355399856260) (lf 125355399856260)) (node (lf 125907840344261) (lf 1071964471306338372) (lf 125907840344261) (lf 125907840344261)) (node (lf 909419) (lf 8191327234213792120864) (lf 909419) (lf 909419))) (node (node (lf 1140957193) (lf 9329000500) (lf 1140957193) (lf 1140957193)) (node (lf 8707655931444491223180) (lf 1116998268757737524) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6241755205) (lf 8781397851398063046664) (lf 6241755205) (lf 6241755205)) (node (lf 17181802684) (lf 891813893100847152) (lf 17181802684) (lf 17181802684))) (node (node (lf 14563844233) (lf 1035937872303685639) (lf 14563844233) (lf 14563844233)) (node (lf 11437512780695877238806) (lf 8486529194683838267446) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1549291054346977352) (lf 7305649320498383061004) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 3326241)) (node (node (lf 14966595743) (lf 7379517370382741323804) (lf 14966595743) (lf 14966595743)) (node (lf 96111964126363120197550110) (lf 918844280918343752) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 13134604253569890156580) (lf 7010555464011580047382) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3342667)))) (node (node (node (node (lf 286739) (lf 3514795) (lf 286739) (lf 286739)) (node (lf 12953329821) (lf 8486367050803601473564) (lf 12953329821) (lf 12953329821)) (node (lf 106115691421857) (lf 1008918473160179788) (lf 106115691421857) (lf 106115691421857)) (node (lf 13208400242012120989734) (lf 8191327228716233981974) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1269899) (lf 1008892087498440732) (lf 1269899) (lf 1269899)) (node (lf 3288653833) (lf 8412616112101741101100) (lf 3288653833) (lf 3288653833)) (node (lf 927851487757353094) (lf 8191020976244990836744) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 13651122103079349665842) (lf 127555698196516) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 3422724115) (lf 864793387331960843) (lf 3422724115) (lf 3422724115)) (node (lf 12819226795) (lf 1035951066443415604) (lf 12819226795) (lf 12819226795)) (node (lf 6375989319) (lf 7231979435594699227144) (lf 6375989319) (lf 6375989319)) (node (lf 3178761) (lf 999903583229689918) (lf 3178761) (lf 3178761))) (node (node (lf 10537361555) (lf 7114244107) (lf 10537361555) (lf 10537361555)) (node (lf 12953526455) (lf 8265060181606887161914) (lf 12953526455) (lf 12953526455)) (node (lf 6241755165) (lf 8781541968785162420236) (lf 6241755165) (lf 6241755165)) (lf 3506477))) (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (node (lf 11476967587) (lf 85769021210652) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 1035951066443415638) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394278) (lf 7305658338692754096160) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7526974222789667537028) (lf 1008900883591462956) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 837765199679471754) (lf 8486529189186280128556) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 119310502125765) (lf 7231817306008113594376) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986798679) (lf 891813892429758502) (lf 7986798679) (lf 7986798679))) (node (node (lf 1286293) (lf 918839886160166976) (lf 1286293) (lf 1286293)) (node (lf 106114751783085) (lf 7379562420672666271798) (lf 106114751783085) (lf 106114751783085)) (node (lf 794697) (lf 5534689831825006821388) (lf 794697) (lf 794697)) (node (lf 3326223) (lf 127558248497246) (lf 3326223) (lf 3326223))) (node (node (lf 10478164982626875818004) (lf 125353654567012) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 105015911276715) (lf 7527172407557188288576) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690018337) (lf 7231916391796985692180) (lf 53332690018337) (lf 53332690018337)) (lf 3522875))) (node (node (node (lf 10000343173) (lf 3473785) (lf 10000343173) (lf 10000343173)) (node (lf 3557072901) (lf 918828887084269612) (lf 3557072901) (lf 3557072901)) (node (lf 11953940561512800755778) (lf 9150621013826612281444) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 61030076604459) (lf 1071957877122252832) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695889) (lf 9060401204) (lf 1695889) (lf 1695889)) (node (lf 130303739125925) (lf 918836583665713204) (lf 130303739125925) (lf 130303739125925)) (node (lf 12175202411205714526218) (lf 7969732104954111623176) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 141303956054201) (lf 1071984265803972646) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12416376981) (lf 918844284206678088) (lf 12416376981) (lf 12416376981)) (node (lf 12550824099) (lf 8265060179407863906358) (lf 12550824099) (lf 12550824099)) (node (lf 65427317907527) (lf 6493929530858903093260) (lf 65427317907527) (lf 65427317907527)) (node (lf 3293467) (lf 1044957172628963398) (lf 3293467) (lf 3293467))) (node (node (lf 2214846487) (lf 9150359765465805717532) (lf 2214846487) (lf 2214846487)) (node (lf 35738356244535) (lf 105560230510656) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181475939) (lf 6125039690877872898070) (lf 7181475939) (lf 7181475939)) (lf 3227973))) (node (node (node (lf 1237127) (lf 3473791) (lf 1237127) (lf 1237127)) (node (lf 3691307043) (lf 7379535393577343860780) (lf 3691307043) (lf 3691307043)) (node (lf 15369609413) (lf 5534653800828964536328) (lf 15369609413) (lf 15369609413)) (node (lf 909359) (lf 7305658340891777351716) (lf 909359) (lf 909359))) (node (node (lf 2214731785) (lf 837769590141796363) (lf 2214731785) (lf 2214731785)) (node (lf 1433647) (lf 1026930672914726964) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 828759097586614280) (lf 130305886871749) (lf 130305886871749)) (node (lf 210014640521278) (lf 127555698294832) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 14564139169) (lf 109960223342664) (lf 14564139169) (lf 14564139169)) (node (lf 105015777091735) (lf 9150620988537844842550) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711950553) (lf 828759097855049740) (lf 16711950553) (lf 16711950553)) (lf 3227943)) (node (node (lf 12819095703) (lf 8486322014807327686684) (lf 12819095703) (lf 12819095703)) (node (lf 106115691372703) (lf 918844282260521032) (lf 106115691372703) (lf 106115691372703)) (node (lf 130307766132933) (lf 7969786155846221561878) (lf 130307766132933) (lf 130307766132933)) (lf 3211601)))) (node (node (node (node (lf 1106053) (lf 3457381) (lf 1106053) (lf 1106053)) (node (lf 123708011454621) (lf 900805693153017884) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197744801) (lf 1117004865827684428) (lf 141300197744801) (lf 141300197744801)) (node (lf 135805726957799) (lf 828750302701420570) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 42334217805837) (lf 85769020735495) (lf 42334217805837) (lf 42334217805837)) (node (lf 162730942447624) (lf 8265060173910305767468) (lf 162730942447624) (lf 162730942447624)) (node (lf 1035941177349128326) (lf 6124994647185017716744) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16510632114) (lf 8191327236412815376420) (lf 16510632114) (lf 16510632114))) (node (node (lf 10403094675) (lf 1008908577555300363) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 125351439925300) (lf 16040583343) (lf 16040583343)) (node (lf 14966972619) (lf 7453367386077380771848) (lf 14966972619) (lf 14966972619)) (node (lf 3326217) (lf 972885284000301124) (lf 3326217) (lf 3326217))) (node (node (lf 12550627475) (lf 1026943869403299936) (lf 12550627475) (lf 12550627475)) (node (lf 136352328261814) (lf 9150503897146556252218) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690001951) (lf 7305586274501646270484) (lf 53332690001951) (lf 53332690001951)) (lf 3424565))) (node (node (node (lf 1089541) (lf 3457393) (lf 1089541) (lf 1089541)) (node (lf 12013854883) (lf 1008892085552283676) (lf 12013854883) (lf 12013854883)) (node (lf 5570650179) (lf 125351439925334) (lf 5570650179) (lf 5570650179)) (node (lf 9076870067985174806694) (lf 7010555469509138186272) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 253969) (lf 1035922479140667403) (lf 253969) (lf 253969)) (node (lf 24741897609229) (lf 1116987273641803820) (lf 24741897609229) (lf 24741897609229)) (node (lf 119310502125705) (lf 6125039683181291503624) (lf 119310502125705) (lf 119310502125705)) (node (lf 16712130743) (lf 127555698212902) (lf 16712130743) (lf 16712130743))) (node (node (lf 47830836371475) (lf 1008911878707740736) (lf 47830836371475) (lf 47830836371475)) (node (lf 97318457409680) (lf 8412580088802280210486) (lf 97318457409680) (lf 97318457409680)) (node (lf 5839151123) (lf 6124985642184786214924) (lf 5839151123) (lf 5839151123)) (node (lf 3277077) (lf 8191246185913173721150) (lf 3277077) (lf 3277077))) (node (node (lf 88521223397517) (lf 126450951569419) (lf 88521223397517) (lf 88521223397517)) (node (lf 855787295844221098) (lf 8486403099391829803072) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6510288929) (lf 882806691967041556) (lf 6510288929) (lf 6510288929)) (lf 3309887))) (node (node (node (lf 11074117765) (lf 3219847) (lf 11074117765) (lf 11074117765)) (node (lf 55528894341157) (lf 1035922479140732972) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940561512800755716) (lf 666609718516678668) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1630363545428901930) (lf 8191210140623480274976) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1302663) (lf 123154631229492) (lf 1302663) (lf 1302663)) (node (lf 97318390243469) (lf 1116994970222805044) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893214411) (lf 828753600028393480) (lf 13893214411) (lf 13893214411)) (node (lf 1153058410315055288) (lf 855785095679164458) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14563942551) (lf 109960491614280) (lf 14563942551) (lf 14563942551)) (node (lf 1387172460461703204) (lf 1008906378532274230) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 103367511432038939215151174) (lf 828747003226963980) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3440925) (lf 1071984269562069086) (lf 3440925) (lf 3440925))) (node (node (lf 4228112411) (lf 918820090991247388) (lf 4228112411) (lf 4228112411)) (node (lf 35738356211743) (lf 1008911876761583680) (lf 35738356211743) (lf 35738356211743)) (node (lf 15504023779) (lf 6125057705276382412822) (lf 15504023779) (lf 15504023779)) (lf 3227975))) (node (node (node (lf 4899086345) (lf 123154362793995) (lf 4899086345) (lf 4899086345)) (node (lf 88859811120685952352403462) (lf 837764095804915756) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412634141899923931268) (lf 6493884492663606050824) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407076245678) (lf 7010555471708161441828) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 270353) (lf 900819990092513334) (lf 270353) (lf 270353)) (node (lf 7449485359) (lf 112155958018100) (lf 7449485359) (lf 7449485359)) (node (lf 112713499443340) (lf 7453277314084833198088) (lf 112713499443340) (lf 112713499443340)) (node (lf 141303889002688) (lf 1044939578966261808) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 972878685320429716) (lf 112159246434380) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 105015642841255) (lf 864793388808405050) (lf 105015642841255) (lf 105015642841255)) (node (lf 2040025) (lf 7969786150348663422988) (lf 2040025) (lf 2040025)) (lf 3424553)) (node (node (lf 53330676293663) (lf 7379535384781250838556) (lf 53330676293663) (lf 53330676293663)) (node (lf 864796144299327662) (lf 1035937872303800392) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1062977070778040516) (lf 891813891356016662) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3359063))))) (node (node (node (node (node (lf 286725) (lf 3342681) (lf 286725) (lf 286725)) (node (lf 87046201075363972919820304) (lf 837755299711893532) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1581121) (lf 1008916274808094792) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 7969849206241004863510) (lf 1892455) (lf 1892455))) (node (node (lf 900799099506311300) (lf 864776899422322716) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 819750800901554310) (lf 8412580083304722071596) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98530627489893313900199942) (lf 8190984947447971807240) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 24696963120) (lf 1044931881579446308) (lf 24696963120) (lf 24696963120))) (node (node (lf 10805715081) (lf 1008906381149601846) (lf 10805715081) (lf 10805715081)) (node (lf 7449468967) (lf 1117004865827602484) (lf 7449468967) (lf 7449468967)) (node (lf 647243) (lf 882806691161735176) (lf 647243) (lf 647243)) (node (lf 3285391) (lf 1044943977012838448) (lf 3285391) (lf 3285391))) (node (node (lf 85231410240267290920763402) (lf 1117004865827602443) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 135801968320663) (lf 7527172404258653405242) (lf 135801968320663) (lf 135801968320663)) (node (lf 14966939803) (lf 972878683977744396) (lf 14966939803) (lf 14966939803)) (lf 3244331))) (node (node (node (lf 1138823) (lf 3457383) (lf 1138823) (lf 1138823)) (node (lf 1335331) (lf 9150485866255372320796) (lf 1335331) (lf 1335331)) (node (lf 141300197630113) (lf 8486529206778466173004) (lf 141300197630113) (lf 141300197630113)) (node (lf 128108608413863) (lf 855785094605422618) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 95118293082253) (lf 1116978477548142603) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884478223274941366282) (lf 1026915279752052780) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5973286983) (lf 7305586267904576503816) (lf 5973286983) (lf 5973286983)) (node (lf 991351) (lf 7231916401692590342182) (lf 991351) (lf 991351))) (node (node (lf 801725406134829203) (lf 1035930175722176523) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 4362477615) (lf 7379535399074901999670) (lf 4362477615) (lf 4362477615)) (node (lf 1071978770998051014) (lf 1044943974328483848) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3293453) (lf 127556637884486) (lf 3293453) (lf 3293453))) (node (node (lf 51129505521691) (lf 123152416636939) (lf 51129505521691) (lf 51129505521691)) (node (lf 1414164371814629418) (lf 8486511182484352008250) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101321375) (lf 8781370836397368541204) (lf 15101321375) (lf 15101321375)) (lf 3408183))) (node (node (node (lf 1409392645) (lf 3473779) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 1035913683316555804) (lf 1351717) (lf 1351717)) (node (lf 15235342531) (lf 8486529217773582450784) (lf 15235342531) (lf 15235342531)) (node (lf 1117020816129425608) (lf 855785095008075808) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 647199) (lf 105562176487476) (lf 647199) (lf 647199)) (node (lf 1351104630041640972) (lf 1008906378532012084) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 128107668906121) (lf 7969714090555602108424) (lf 128107668906121) (lf 128107668906121)) (node (lf 206716307161204) (lf 7969885243834116915238) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10256777044239291965446) (lf 1035933476472012864) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 3691421747) (lf 900819986804178998) (lf 3691421747) (lf 3691421747)) (node (lf 1605780) (lf 7231790286609372577804) (lf 1605780) (lf 1605780)) (node (lf 3277079) (lf 7969885260326791331908) (lf 3277079) (lf 3277079))) (node (node (lf 720662262378037388) (lf 136348770959466) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12685107373) (lf 8412634137495366893632) (lf 12685107373) (lf 12685107373)) (node (lf 140752589668568) (lf 7305793440084505690132) (lf 140752589668568) (lf 140752589668568)) (lf 3440961))) (node (node (node (lf 7231862348606289805445) (lf 3473789) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 94569074278532) (lf 7527091331768779194412) (lf 94569074278532) (lf 94569074278532)) (node (lf 125907840311491) (lf 127555160940592) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307430383788) (lf 8191246169420499304480) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1695919) (lf 126450682724363) (lf 1695919) (lf 1695919)) (node (lf 130303739076749) (lf 1026926274868150324) (lf 130303739076749) (lf 130303739076749)) (node (lf 5167996997) (lf 7969741112153366380552) (lf 5167996997) (lf 5167996997)) (node (lf 2105581) (lf 1044953872214982698) (lf 2105581) (lf 2105581))) (node (node (lf 12416458901) (lf 1026930675263766600) (lf 12416458901) (lf 12416458901)) (node (lf 34638307581975) (lf 8486511180285328752694) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769431) (lf 7305631306099873546252) (lf 66526963769431) (lf 66526963769431)) (lf 3211553)) (node (node (lf 10805829787) (lf 1116978477548339228) (lf 10805829787) (lf 10805829787)) (node (lf 4228341815) (lf 1035933474525855808) (lf 4228341815) (lf 4228341815)) (node (lf 1876069) (lf 8191102048734865047574) (lf 1876069) (lf 1876069)) (lf 3162443)))) (node (node (node (node (lf 155659) (lf 3342687) (lf 155659) (lf 155659)) (node (lf 123705863954589) (lf 864776896133988380) (lf 123705863954589) (lf 123705863954589)) (node (lf 175926222913568) (lf 1035937872572366920) (lf 175926222913568) (lf 175926222913568)) (node (lf 65427854647335) (lf 7969885235038023893014) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 352267) (lf 918820094950866972) (lf 352267) (lf 352267)) (node (lf 8486322024707295297670) (lf 7527172396562072010796) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113812943986883) (lf 7231790284410349322248) (lf 113812943986883) (lf 113812943986883)) (node (lf 811091) (lf 909828290805055524) (lf 811091) (lf 811091))) (node (node (lf 1204243) (lf 100062672109579) (lf 1204243) (lf 1204243)) (node (lf 12819243183) (lf 7114244148) (lf 12819243183) (lf 12819243183)) (node (lf 5302214727) (lf 999900281473581064) (lf 5302214727) (lf 5302214727)) (node (lf 3482023) (lf 1071984266475061296) (lf 3482023) (lf 3482023))) (node (node (lf 102815008792731) (lf 125353386082390) (lf 102815008792731) (lf 102815008792731)) (node (lf 9076626847213796245654) (lf 8486403096093294919738) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1654938) (lf 8781532961585907662860) (lf 1654938) (lf 1654938)) (lf 3391789))) (node (node (node (lf 1204363) (lf 3457387) (lf 1204363) (lf 1204363)) (node (lf 3422904355) (lf 9150503880653881835548) (lf 3422904355) (lf 3422904355)) (node (lf 9445602264933595480224) (lf 9150621000632472748108) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 135805726941351) (lf 6493992592248802672672) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112711552835717) (lf 864785690750451723) (lf 112711552835717) (lf 112711552835717)) (node (lf 6862972516324592599178) (lf 8486511174787770613804) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 4899512329) (lf 5903651732698609958920) (lf 4899512329) (lf 4899512329)) (node (lf 974951) (lf 8781442903887011250214) (lf 974951) (lf 974951))) (node (node (lf 1220755) (lf 1116994971498381370) (lf 1220755) (lf 1220755)) (node (lf 532529) (lf 8412553067204515938358) (lf 532529) (lf 532529)) (node (lf 630857) (lf 8781623031379431981064) (lf 630857) (lf 630857)) (node (lf 3244303) (lf 999917876880851032) (lf 3244303) (lf 3244303))) (node (node (lf 51129505521685) (lf 1035953267681312868) (lf 51129505521685) (lf 51129505521685)) (node (lf 105016045559979) (lf 9150611983537613340730) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510338141) (lf 7305658332095684329492) (lf 6510338141) (lf 6510338141)) (lf 3391803))) (node (node (node (lf 4630683653) (lf 3408249) (lf 4630683653) (lf 4630683653)) (node (lf 3557138469) (lf 837764092583641132) (lf 3557138469) (lf 3557138469)) (node (lf 42336097181763) (lf 9150621011627589025888) (lf 42336097181763) (lf 42336097181763)) (node (lf 136355080093896) (lf 972878685319921696) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1187975) (lf 109960223064116) (lf 1187975) (lf 1187975)) (node (lf 130304007577771) (lf 1116992771199516724) (lf 130304007577771) (lf 130304007577771)) (node (lf 1044953874296258696) (lf 828752500516749320) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 136905775456441) (lf 1044953871946547238) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 819742003734659206) (lf 1116998268757737483) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12550856883) (lf 900819988146356278) (lf 12550856883) (lf 12550856883)) (node (lf 48934106488855) (lf 8191020978444014092300) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195163) (lf 8191327255104513048646) (lf 3195163) (lf 3195163))) (node (node (lf 846764701413179532) (lf 7527046286976412385308) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12684992669) (lf 1008911876090413120) (lf 12684992669) (lf 12684992669)) (node (lf 140752589619360) (lf 8191246162823429537812) (lf 140752589619360) (lf 140752589619360)) (lf 3547567))) (node (node (node (lf 319495) (lf 3383707) (lf 319495) (lf 319495)) (node (lf 1026915284114751620) (lf 8486322023603420708908) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15369576645) (lf 1071965570817966150) (lf 15369576645) (lf 15369576645)) (node (lf 909415) (lf 8781623044573571514400) (lf 909415) (lf 909415))) (node (node (lf 2214731789) (lf 136348502523956) (lf 2214731789) (lf 2214731789)) (node (lf 8707709976289488486540) (lf 918844280247222324) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5167947789) (lf 828755799051681800) (lf 5167947789) (lf 5167947789)) (node (lf 7449862207) (lf 909828291610361904) (lf 7449862207) (lf 7449862207))) (node (node (lf 14564139157) (lf 1035937874518523976) (lf 14564139157) (lf 14564139157)) (node (lf 101717107957927) (lf 1026920777712959542) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549304248486510664) (lf 828753600296828940) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3227941)) (node (node (lf 10671579287) (lf 7527091322972686172188) (lf 10671579287) (lf 10671579287)) (node (lf 106115691405495) (lf 8265060189303468556360) (lf 106115691405495) (lf 106115691405495)) (node (lf 1603345245796859940) (lf 7231916392896497319958) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3457357)))) (node (node (node (node (lf 548883) (lf 3375461) (lf 548883) (lf 548883)) (node (lf 15100813469) (lf 864776897476165660) (lf 15100813469) (lf 15100813469)) (node (lf 106115691389105) (lf 1026932871938097228) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407277777123) (lf 1044953870872805398) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1400971) (lf 1026906483658555399) (lf 1400971) (lf 1400971)) (node (lf 3288637449) (lf 8486403088396713525292) (lf 3288637449) (lf 3288637449)) (node (lf 8486430125394151096454) (lf 5682272789415183171592) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2023651) (lf 1071957877390688292) (lf 2023651) (lf 2023651))) (node (node (lf 5570207763) (lf 900822189115768890) (lf 5570207763) (lf 5570207763)) (node (lf 16040452267) (lf 123152416636980) (lf 16040452267) (lf 16040452267)) (node (lf 7449731143) (lf 7305766411889671651336) (lf 7449731143) (lf 7449731143)) (node (lf 3211529) (lf 127556101013566) (lf 3211529) (lf 3211529))) (node (node (lf 12550643867) (lf 136348502523990) (lf 12550643867) (lf 12550643867)) (node (lf 136902151184567) (lf 8412634134196832010298) (lf 136902151184567) (lf 136902151184567)) (node (lf 1567305453124812828) (lf 1044953870201716748) (lf 1567305453124812828) (lf 1567305453124812828)) (lf 3522861))) (node (node (node (lf 1597587) (lf 3375473) (lf 1597587) (lf 1597587)) (node (lf 12013838499) (lf 1116978477548617756) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 123152416637014) (lf 4765294659) (lf 4765294659)) (node (lf 8781695141208057757862) (lf 8191102054232423186464) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7527046280383705464964) (lf 1008900880973791243) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1417261) (lf 1026915280154820652) (lf 1417261) (lf 1417261)) (node (lf 128106595147973) (lf 7305604282303086018568) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986798647) (lf 909828290939273254) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220741) (lf 918839882200645643) (lf 1220741) (lf 1220741)) (node (lf 106114751766673) (lf 7527136373262611120182) (lf 106114751766673) (lf 106114751766673)) (node (lf 598033) (lf 5682263784414951669772) (lf 598033) (lf 598033)) (node (lf 3178773) (lf 1071978769453793374) (lf 3178773) (lf 3178773))) (node (node (lf 10478164982626875817996) (lf 1117018060974129252) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 105015911276699) (lf 900825484362317888) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510338081) (lf 7305703368091958116372) (lf 6510338081) (lf 6510338081)) (lf 3162431))) (node (node (node (lf 11074084997) (lf 3506553) (lf 11074084997) (lf 11074084997)) (node (lf 6778429477) (lf 94563771777068) (lf 6778429477) (lf 6778429477)) (node (lf 11953832472922519257092) (lf 1117018059967381604) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 58830516477995) (lf 7231979448788838760480) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1302667) (lf 123151745187847) (lf 1302667) (lf 1302667)) (node (lf 103915460059277) (lf 1008908577555300404) (lf 103915460059277) (lf 103915460059277)) (node (lf 99740291179273090748661770) (lf 1044925282630533128) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136904835801273) (lf 828759099868315690) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14563860629) (lf 109956934729735) (lf 14563860629) (lf 14563860629)) (node (lf 12550824083) (lf 8412634131997808754742) (lf 12550824083) (lf 12550824083)) (node (lf 52232641372183) (lf 7305586270103599759372) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326235) (lf 1071984267951456326) (lf 3326235) (lf 3326235))) (node (node (lf 4228128799) (lf 819740897712701468) (lf 4228128799) (lf 4228128799)) (node (lf 35738356244527) (lf 1116998268757917760) (lf 35738356244527) (lf 35738356244527)) (node (lf 6778806339) (lf 6493974572352735019030) (lf 6778806339) (lf 6778806339)) (lf 3342661))) (node (node (node (lf 1368199) (lf 3506559) (lf 1368199) (lf 1368199)) (node (lf 6912532515) (lf 7527109346167288709164) (lf 6912532515) (lf 6912532515)) (node (lf 13758931077) (lf 5682227753418909384712) (lf 13758931077) (lf 13758931077)) (node (lf 7449960551) (lf 1044926384021225508) (lf 7449960551) (lf 7449960551))) (node (node (lf 3288473609) (lf 864791193073483830) (lf 3288473609) (lf 3288473609)) (node (lf 3288719403) (lf 1035937872303685684) (lf 3288719403) (lf 3288719403)) (node (lf 112713566560397) (lf 7010555456314998652936) (lf 112713566560397) (lf 112713566560397)) (node (lf 17249018081) (lf 1071957878195994672) (lf 17249018081) (lf 17249018081))) (node (node (lf 14564139145) (lf 109958276907019) (lf 14564139145) (lf 14564139145)) (node (lf 101717107859607) (lf 1116992771199942710) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843417) (lf 7010555458514021908492) (lf 1843417) (lf 1843417)) (lf 3260711)) (node (node (lf 14966579351) (lf 819740901202378780) (lf 14966579351) (lf 14966579351)) (node (lf 105015911309487) (lf 9150503904843137646664) (lf 105015911309487) (lf 105015911309487)) (node (lf 130307766132901) (lf 1044931880639922198) (lf 130307766132901) (lf 130307766132901)) (lf 3244369)))) (node (node (node (node (lf 1138821) (lf 3539301) (lf 1138821) (lf 1138821)) (node (lf 15100813457) (lf 8265042150715703230492) (lf 15100813457) (lf 15100813457)) (node (lf 106115557171377) (lf 8412724216084984234060) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407277777095) (lf 7305631313796454940698) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 80999653353768227677749252) (lf 85770967531548) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 162730942431240) (lf 8412634126500250615852) (lf 162730942431240) (lf 162730942431240)) (node (lf 1646665) (lf 6272568599774962565128) (lf 1646665) (lf 1646665)) (node (lf 991349) (lf 1071984265669754916) (lf 991349) (lf 991349))) (node (node (lf 12013707411) (lf 1008908580441292858) (lf 12013707411) (lf 12013707411)) (node (lf 1450033) (lf 1117018059967332404) (lf 1450033) (lf 1450033)) (node (lf 16040714443) (lf 7969876220142187741192) (lf 16040714443) (lf 16040714443)) (node (lf 3178765) (lf 127556503666756) (lf 3178765) (lf 3178765))) (node (node (lf 6862900449933387776138) (lf 1026943869671735392) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1531963) (lf 1008908577555529786) (lf 1531963) (lf 1531963)) (node (lf 6376054863) (lf 828747003763834900) (lf 6376054863) (lf 6376054863)) (lf 3473717))) (node (node (node (lf 872488965) (lf 3482023) (lf 872488965) (lf 872488965)) (node (lf 15235080355) (lf 9150593952646429409308) (lf 15235080355) (lf 15235080355)) (node (lf 13356277955) (lf 1117018059967332438) (lf 13356277955) (lf 13356277955)) (node (lf 136904835916005) (lf 7231916398394055458848) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 647185) (lf 94565113888779) (lf 647185) (lf 647185)) (node (lf 26941055082509) (lf 864791188308672564) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147913) (lf 6493974564656153624584) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781943) (lf 1071957877524906022) (lf 16577781943) (lf 16577781943))) (node (node (lf 47832447049751) (lf 1008911876090232843) (lf 47832447049751) (lf 47832447049751)) (node (lf 864788446912544912) (lf 8486367065097252634678) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14564237461) (lf 6272559594774731063308) (lf 14564237461) (lf 14564237461)) (node (lf 3326229) (lf 1044943977952362558) (lf 3326229) (lf 3326229))) (node (node (lf 86322065875085) (lf 1117019160485757030) (lf 86322065875085) (lf 86322065875085)) (node (lf 855787295844221082) (lf 900825485704495168) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12986944728738600517664) (lf 891813891221798932) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3326271))) (node (node (node (lf 13221601413) (lf 3375485) (lf 13221601413) (lf 13221601413)) (node (lf 55528894275589) (lf 94565113954348) (lf 55528894275589) (lf 55528894275589)) (node (lf 112713432342723) (lf 127552745021452) (lf 112713432342723) (lf 112713432342723)) (node (lf 1630361895557480490) (lf 7305793446681575456800) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1433735) (lf 125351036878855) (lf 1433735) (lf 1433735)) (node (lf 130304007577765) (lf 900825483422728244) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758980291) (lf 7010510420318724866056) (lf 13758980291) (lf 13758980291)) (node (lf 1121531562716496056) (lf 999900283755282474) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 12416376969) (lf 1008916274136809479) (lf 12416376969) (lf 12416376969)) (node (lf 1387172460461703188) (lf 1026920777310191670) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 103367511432038939215151126) (lf 7305604284502109274124) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3473693)) (node (node (lf 6375596059) (lf 1008892084880834588) (lf 6375596059) (lf 6375596059)) (node (lf 4362592311) (lf 9150593972437638709312) (lf 4362592311) (lf 4362592311)) (node (lf 15369789635) (lf 6493992586751244533782) (lf 15369789635) (lf 15369789635)) (lf 3260743))) (node (node (node (lf 9740205138888510980100) (lf 774704900767711243) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 100617059360931) (lf 9150422824656682041388) (lf 100617059360931) (lf 100617059360931)) (node (lf 47833655337027) (lf 828739306377019400) (lf 47833655337027) (lf 47833655337027)) (node (lf 16040706222) (lf 7231916400593078714404) (lf 16040706222) (lf 16040706222))) (node (node (lf 401425) (lf 900819985864507403) (lf 401425) (lf 401425)) (node (lf 3154468903) (lf 1008918473160097844) (lf 3154468903) (lf 3154468903)) (node (lf 129756131049612) (lf 7969786148149640167432) (lf 129756131049612) (lf 129756131049612)) (node (lf 3162371) (lf 7305793455477668479024) (lf 3162371) (lf 3162371))) (node (node (lf 972878684649324680) (lf 1026932871938015239) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 105015642841239) (lf 8265006138411358617658) (lf 105015642841239) (lf 105015642841239)) (node (lf 136904298930377) (lf 1044931879968833548) (lf 136904298930377) (lf 136904298930377)) (lf 3457321)) (node (node (lf 53330676293661) (lf 7527109337371195686940) (lf 53330676293661) (lf 53330676293661)) (node (lf 864796144299327646) (lf 109958277021768) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1062977070778040484) (lf 999900282413105174) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3408215))))))
set_option maxRecDepth 524288 in
private def p37930 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fc84e40cb8e62032a871c5810b9d40ce25f808693f740cc05149e993d20f7c4fd50af86220d0239ec8350e791d1610a84328e5f01ac065806b0e5e212c3a290af028143862048200a1bf023c82350dd8fb21c52385c06b01221c2c85e50db8b02171a842d0850411436621d90b29f0b16547c247e990ba1fa286bc097061603a286ac06b21a91c1e065870702851f76065872b0e5e216c42587150fba435603f8009090d434e08290d180ee0c3407450cf895e14e2852c31b214943160ee808d2189433606a80e70679432e18d867e905720ac43190c990e21bc2863c4091415431608c8367208d430e01f80a2a18303541a050bd8a0e01ac21d90bca17f01ac85ec4a9091142ee28f867ea1730c5c33f47358e6a032a85bc06b028542d606880e3067942ce32a84daa1630f5410050af86ca0a1a856c7190fed42ae39580ca908b218c422869496570f7c59550a981ca038c33f50a78c0e1a0a852c6310d05428e2038340a143039407186210d051eee41a87baa02f032c80b8208a13f0adc19c509d8a16032a80dc01b0196406c380478b901a1e2a3eac84b0fa9426e11a82ee8fc71f043f15033a066032a84cc05d05a6425e11a82668e5b1cb4065501d8746032c80e81869f23032c29c8f910e55425683a840ea12701ac076809f00fe424638c8722854b0e8c152500580ee4012840c0e32101423e04782a4a11b419414c877f10a9419634f9064a1170ca4207508987b6102a843c8710f5f218c3d750858e821da2841c8350f1142060688340a0e70414839507f82160d0283ec7fb0f821ca283dc78b101a1c9a83cc30d068140f6049810505ba40f283bc2210b9d41d642887c6a0e70b7419e5071861a0a1a837c6c720db1b94427886310c141ae23a8602a0d31e7c3bfc83f0efd419e2bb8542a00b0c348024811902216fa832c6a70d8d418e31f8634a0c318fc2ff505f8cd218d27efc32f08151eb67ef87ac90a3214c42847338e66032a82ec6a306920d7a82dc6b10b361bd282cc34906b9415e0f88404a0ab0d341f383a890db21bc4368feea0a71a7c1a483a90f5a21bc42686c6a0a3149433f5031820240c2827c31d0cfd41361198266a08b1a8c1a490448f0b0a9c065901b0f091e0e42d8782a09708b4306827c8eeb212c3ba50498ed21c664258718a08f01b40658707029141161ae8fd70751410e43787ac8e4321743904f858d2a1b947c28842a0833fe437a47138e2621b437a503f9ee6205a3bcc6950ef2205a81ec05d016540ee3b9903990ba1e1281bc21d086540d60e981a501960284819c72b10b61c7a818c09300a602ca385c7e301961c2c39a502f8e5e032a816c4372057032c244872f2053212c3ee502782320962812c7070195096612c80ca8e83212c3a247078e8a212c39742598e0e1cc212ac85b0e810946128825904aa296a805c0cb20161c52811c8350ea5408612b8c328e8f131426385408e0f1c1c3a38140a03f076c0a0477190b61dc23a7c85d0e9d1f6642d87d8a03b1d3c80dc85d0e5940663b28202a02f402c3b25015880a0c3c21950138e8e20d43bb50118e82216c38a500f90ba1ce23bcc86f10851c263848778a01b21c4138c863105509a6134802304e1402e42d872aa01303440698404a00f01dc18c900584660a1a41ec6870e1f1c3c41e50038b321732800c6a70de63dd67ba86c49fff01e421f84989ffb009401c82669ff71bcc7fcc86d0e26217e42f86e49eef11bc2a047ab8d4e3dda1ffc3990db90ff61ff80e307f91c4638887aa9faf3f5c3d64ff7847a08fc34e4ff58af23fce32186d886b704a4123835a9fe304a40bd4fef8d4e1bd27e9cfd30f593fb6427879b90c61e6a7f5c46b0a811c36428870d0f8e102a7f4c6b5090615727f3c6bd0df20e5c36e4fe59f5200ea7f1c23500ba09aa7f0c6b30de93f7e38987c308191e9643787a49fbb039c2d44fdb842604d40e4479d8f3a103438687c69fb321b47ebc86f0f313f561af8fab8dca3eac3ce4fd390de21327e8c21d0b9d1ff643787fc9f9f0efc1e083550561086e429879c815302a410d81ca9f9b0c4c1584fcb8cc211d427d4fc98aea1bdc36c481190a2214c4084fc78d660f7c1b44fc5846e08d41e14fc3877e0f0c04b8235062a0ac27e0c6f70dc13efe1e383c28f6f216c3db4fbd87961bb27ddc4a71a4d125603c84949f73002400280010a12129c2a7848702863ede3ef8fb5906a1d1a7d9c4970c331864311869c9f63036c070803a9f5f1a842f78fad8dca206c7d5c85310c93ea611b82390d393e9e03c851b09293e9603c86d90d7612727d1c52501d13e8637c86e09f3f1aec36f4f9d819e03741124f9b8afe1b827ccc6510c961aec34e4f9780e604240434f9580e613140434f938216108c1a04f9190b61fca7c7c3110d013e3637d86ec9f171b94205886110c61f127c4c3cf0dd93e1e1e686ec9f0b21bc42f4f838d3e1b1c2f58f81909e206643188189eff0b0c7bec6e50f2620fc4334f7b8cca1bb27bcc69f0d4e18f43348f778d8e1bcc7bac84d1ee721bc4364f718dee0e647b7c5830db91b2634f86ad0d913db61a683d5074d3dae11d8313051d3da67b485670ad22ee27b4cbb70ad62f3a7b3cf67168e15ac5ae4f678ace15a45a44f6597ae2f7c2b28bc09ec70cb41614f6184f60a62362c69f0d893d7e29785351849) (ReplayFast.packedGroup 6 0x244047865ca35b0f1c45e51ab8d561b1483ad075081946a609a8542a34f0cb416251a5878e1bb28d1c5731eed46864148846a33f0f4c206519d82de07228cdc85f0692410c1d65199878a1bb28cbc92711ce46561a483aca32708d415851918122023c8c5518f90a220b28c6d06d0d891d768c6875c836f023404581ff036d463642886c4a317175432f5057862a0ee482b51898126040c07451878042099a8c2c6eb09f5460e21f84b5092920263098827101144c61009131013d460602f80b4a2ff0184136517d8e421f6a6bbc2fd061235da8bdc04700da03bc8bb885322f3095438f5177835a027a8bac2fb08120fb28b9c73308620fb28b8c045094a12248b7d0dd00fd04ae026812aa2db014c05a516b83de04840cf51698cca14028b3c0d501a619fa8b2c5810b91458e04f9131040545860848f9580b23e528afc1e106ce05028aec11d03ce06ec0cf507b85fe08b483d515b81e6012c27780a28c5b015c26380868c5318a4316869c888f111c34e501d811e0c0480e4421884e10843765159861e042c20c83388257093c0955141821645028abc4b7092d455628587e6a2a701d40fa80e8a2a317e4328514f883e1bb28a6c03f095e13bc03f914ba122028280cc255203145260fa830f082e0dd41fd513f8802100c1e4913ea28f0c4419e5145898e05f2875c07521d5450e181902ea28310641a0513f869e0f0a89ec41722770c3c1a0513987e603a27d1c1f91f4544de2de8538a26b10dc243411b8236053a899c203014244c63908766a25f1494886512d8a4212727d1c31d1f4544ae290849aa15b42b429c5129887e449e2908494a24b1d340c4512386920e9a890c4ef0141447e1ae879b0f8a102a88ec5bd0405446e25b8494a233050c809827c8037050c7da801a85cf17e436b865085cb0b9c17286eca22f10fc24a5115807211f2889c7d309ca1162888c12d0286095439b41498aae0522887c7e720313f167e28266a21b0c7434048019002080a39ec12d0e7a006a885c43f093944260158266a20f181c24e50f39f5209ba86cc43f092d433e21b848885db1f3437242e985da1bac17450c58fe614e2861cfad0bd942fe1008801a1261da234ac8010d2942de08c81d30e461c7c39287410e9a1dac0a0818704020d941cf840707f542ce2fc8268a0f7027c83d82a6a1571c8c849c73b0259414e372904b8f9a1032221c4430d3940d602e82e709f202da819c1df0fcd0e4618e840287130e2434c83909f771e243dd83ec8e5f01dc397472b81fe1caa4fdc08b13f53ece35690529ecb03bc81a486f80f23eca385c50f0e150a9604782a490d703e48674869812242ca433c09121b1219618290c490c701c4825485d8116424a42dcf691ec9214e0ea90f2909701e4819484983aa42da41fc509217d20d604590c2905f12c47dd407f80d601fa2f6c6a10bd9061e04681868147022c05142a7811e0a9a0c4c08d03110636046818c891301c4244409f8116027a26bc09109ad121e0388486891b01c4246448b80e2122a0c5c08d031509f6037827c829301b40a4414380da050a0a2c06d0289051e0368146828301b40a044d58122135226cc09109b1028604580a0814b022c05243618d460d821afc6a306bd0d8e351836286bb1a8c1ae42a9811e0aa226dc09109b51b1e34f86c68d971a7c36545ef8d4217ba2f4c6a10bd117ae35085ea904b214c41247a990a61ea23bec8530ef9206e429881a902b218c424478f90c61e3a3adc8630eb51c0e42587029007212c401476f90961dba39dc84b0e751f9e42d90aa8dff216c37f47cf90b61f9a3e6c7cf0f991ed63e787b48f471f3c3d147978f9e1e5a3c0c7cf0f011d8e3e78762902720544094801902a20023f8c8150fe11f9640a87e48ec320543b04829907e20ba413c83f104d1fbe41f87ee903b20fc40e470590de1c12410c86f1051203e43788208f831f0440748078f82201a3fdc7c10ff51f5e3e087d6901720d44054805906a20123b5c8350ed51c0642e87008fa721743e946e590d61b92430c8690dc9212643086e4908f219c372484390ca1b9234ac8490d29202642386948e0b210c34a45979012165a00dc70500351c0e381801a8e031c0400d46ff8dfe006a882c3a303ba0c041f6501f823201b480f50ff83a643fa838c07720e1416635190589feb1aec7fa4fcd812e3f32881c0651f2902ee04980ba816f024c05b428780ee0a1a271c09909c50a3e03b828e851701dc145428980ee0a22146c07705190ad604b82b4855f025c15742b1812e0ac2159c0970565125e03c8496829f01d40a740b5812602d2059c093016502e604980b8810f01cc043419f812a067a24cc0790931126e03c849a9f4f11147d34f9780ae3e5a7b5c0771ed51ce638b885d0e7204b2880c6610dd9112e2ef844aa1ff023408981a3030d43f63cf8793907e1e4a87dc66505d543e637d83cb1ef543de0698680a1eb199427d47318bf211f2395c7310b6e1cac42d8765065a08223a9c08d0ea5127603c849ca1071d043dc4753831a1d4c154480d8b861ef60f685a88ea7420c3a94431901a1ef2214c4310dd210a23f6c7c10fd91d3642d874ca1e704440a050f185e204141a050ef872a0d02876c2571f0543ae0f480e8a1d308cc13550a58a464292873c3170d0543960398057010d4276290863c8e63)) (q (ReplayFast.packedGroup 6 0x103a8b8c07900e6377441788fd04f625bc35d92f69bbb18fc97c8535262d375621b91708adf1b0c06f80cf00f201dc03a8073003a00ac6ea84cf0c8a09b41a0932f0ade327466d854f262915be9978509265601dc03a80f9266237742a7856f100a4352998c07700ea0a5c0218de100fe153c38d88050add4cbe03c807700e6338c73ace75052e3aa26ead32b00f201dc4b085bd1baa3ad49968e349bab01dc03a89590a9e378c6ea932d82ce150a995c07900ee01cc25384b119c54be631f864525f14ca6993827b065e251a993c32f11ed26be484827b135d4c96461827b11c94c8e8e49321a4fe0d7298fc43708ad4c761e98392a6371c5c98cc7d308ad4c5e483827b13414c561978938a627264413d89049ebb038406e85a89eab3b4c7aa860d1eb94c46792860d1e6d4c3e33786f0a61b101c97f530b87be3f84984c40b260f1f3443c5305852234028f8c3cf23e14c0e0cb81c8a6031e6c1af52ff81be033c1a052fd878a10ba97dc295052639ea97cc8fd04f625ba97bc07900ee4bd62ee8638a5e70a5477652f1803a00ac13650d58e361f7c25490d4a2eb075c8ba52ef824a047c0e452ed878e0efa975c4370946121a974c50709ce4b9e26a845725cb1f543f552e38a46125a970c627248d43de06a90f6a5bf3fdc14352dd87921bb296dc4490d394b6606780cd0882018c01d52d785fe09f296ac101010d4b4e28f844909c54b4642388290cb14b3e4108798a3e70f148f952cd80ee0a2401880e8a597213c964c8190bd13ef637d8fbca58f15e47f552c58baa17a2961c4530bd14b060f59214905720ac32c52bf8dd6072c0e4805b016d4a562ee9294a57b19b48f4c5d523d2196295dc66d24524ae62ea88171042196295bc66b0bb6196295ac3cf0cca02c4177446388c611cc01d52b387be1032958c05f01754abe21592ad863e1a1a955c6f9251149e63519278a5533a8475b86551d7d4a9e3358ebea54b206c41d52a38df21b6a950c12906c14a7e37c857d0db94a760498095042a071a266c46f09994a6e34f856b0b26463294ccee11b120aec77a52978ffa157a94ac6410bf94a4e12985eea43348642df5291844210ca6d0c25d20b1367e6d08d9f034a350a947c35f251b1e8c42c86c4a5171a9c837528987964a1e33186eca50b024c04b82ef05d2198c93152838ae61502940c5eb24ff20743cf527d868e0d7a93dc69f07ce1eaa93ccfab20b149de06d80d7013202542d4858ca4eb213c3cd9058a0df1a7c83752738baa17aa938c099012a163a937c5911085185e30b869ca4db0a8c1d6865b24d720a43d9483d907a211a934c847103a17a2933c8290cb5499617780d9019a0d02931c01f006209b292ad1a10cb5389e92a8e26a4bf1ab492f526185be0cf292bc7a324ad497e1b586c50e22216292ec3491fa9424601f807f212220d292dc0d9019a0cf292cc70f108d495e42c86c6a4ab36040d28e46a4a70c4c11d8288a4a340440a0524f861a491a926c05f016d1a3e345868f0ab9492e12082430d39492604782f70e65491e1198288a2af10fc8ab52458c1a122a921c1190e0d490608282cd016d48fe0f883b9033d48f635786f2a477042c0f580e8a473042c91bc1ed01d148d6291849aa4670c2c19e5231846a0aba917cd89008e3702436c86d10993b3e7ad8ecf0c1a3d42916c5ef24573e0436352298baa17b2913c4eb09ce351a912c32d1f15488e8c7865aa4431a1c90fc70f10a945be8b78486a43b00fc27580a0a437076c08c8186a433204c4305217809e04b290ac097062a03a2909c319050d484608881191a6d1c1e0368706a41f0194906c5f904d9482e032803aa413178c903c6bf0d39481617b822b05720a9a901c0e701aa0a240118086a40307bc090814e91cf146c473502583aa40940a351ff83e20ee418a83faa3fb196c8fdc3d305420ef28fcc401076e44fa8fbc2e30687041405b433b8686034c19d51f584361f1a8f9c3ef069e0ef28f8c0b1039d47be2c18fc0a393174c2f551c38cde3afa4e0c613137b203c40b49a38b7e204c43b48bd8df21bb244dc11d033d20c633686f28fe347bc4de883110661d8c046808b2386226c45e81b902521fc48f8498188d6152245ed1c3113647244e085950b2626044d185751fd622f28f8c8bd0122022c2a4844d08d613cc4c051efa39215f44e051c3826a470a8f6c829238147ae18a8402a3cf169427151c3a39227048d6c57d0a85465e2ba854292e31494340492787361b72473c445092d22f64b891c9138222f437b8535134522f647389271179239e4b888e70dda19948f349278122022c047832b058a470c3c648e78a8604a4045808f11ce249c3cf87990f26410c8cb88bd049e0b1a493d05d06c6249c12791aca3d317a440d882ca3cf14bc4c051e58d46211a8f1c6d90d2e17fa8f0c3470f460d728efc1fb0b9547268e491dd909e41928edc3db07554766045808f234d475e05891d5832e07328e9c4750a8d197642f88210cb947462cc86f0a39f0d1c1ef836aa39b211c414865ea39720843c651c984e226f6048808f1379471e3d8821b20b947162cc858aa38720844dec9bd238319b432e51bf843a10b28dec76110c146ee2268540a373213c36251b78272151a8dac5e10bbe00ea0dbc593036d46ce0cb858aa3631a5c3015197811a023c1e39196a35f) (q (ReplayFast.packedGroup 6 0x80c0cf81a3196d387e0d68e1e9e0b033c00e82d30165387e07780a09ba301e40398dc502ea348a6e2c1291b7f158c2a144118e561044259c1290a8510462bb84b2876301cc03c8075194e0754088807719c6037c06e80691b7e080c3b487670e821d3c429915f06ca345c20883fb073e0ec487f8cb69b7f01e403981ad19060374067807900e600a400e81a103464d840594c8d835a44ca3f2c01d00560b941334559808e03bc70f44b380e601e403a8ca7191a348c2be807300f21cac6848075194e32346918175198a1f942db8559025212cc4d44c8f889a151a3f2c07900e601d46538c8d0e5604a42b7853513521aac259c547089a1b143f284b2991b15342b285690ade26a2395cc8d0e5601e40398c8f26b63422647c72b191d330e03c8073198612846624c9380f201cc69384a11a41323e6498c8e990312846404db7894233e26d7c07500e612846524c8d895e3232649c16f1925325615f80a2991b01e439584a91e36324c0b78dc6991717742fe4c8990aa1b2a395cc930a7e1cac6468c9500ea01cc2bb8175095232249ba8c8a9b5701dc03980fd197936769a28c91a5fe1096212914e8e5732346498c951b7e14d403c80731922374403b8daf093e00b400e81751b4a36ac03c859909ca1cac6a484f70b111cae03c80751b3a01cc6488dc503c6142c07c8069011600fc06589fb0ed61cac104930d1b6d371603b80791b5e0be41828db71b8a105c97f4dbf8a7e324a67fc66f0c21335633783df2479334e3d18362991b324c03c80730a7e32342548dbe99571aac3624c93992a01dc039802b19564d8c6498f0526ee334c9bc8cff19ce128468f9341052233529bcc4a726ef01e4039859900ea348c65385b30a9a4da44c54f05895212c403c8ec7052a3c129b4c1670b914d963638fed06bd487e90f9064995732ac649c079192612a42588dcc992701e40398c93192132ae6559363083f107c97f4cab99564d8e03c936309524da2669c4a9094e334a655cc951956109497f4cab8b321bb40b385cb25fe4d9425484a700ea01cc6638cab26eb16dc9b7c55713154d9624f807926ca4d3c1cd9344a6cb01e403a8073198a348c2de8ca70a9a262a669c0731a59325666984a919294d5612e83631d3349fc2f74c95992a3a649aa8cd326de12c403c93651e454dce18f8295265d4dbe37d936f095201e497f937189623c129b7c4a926db0a54763536989623c8a669d3551d32325403c807300564d8c9b48d231d8e349c2568d1b2682334c9b286fb25fe4dae1488cfaa6d34d8c039802b094e34b42508d1f268233549b2807700e6339c37d92ff052233fa9b3c86d20c94d960b385cea6c701e40398d09094e34329b0ccb726bf0f1c0cf4d1d83aa082266cc07700e60be417b8cd899a3495c93e45f78a1201cc034935f19e2023c17f87e70e3e194407080cf00e600b400e86610cc617dc05b84e319a2320468e82bd09d6028a9afc0df00560ac43318650a6bb037c067833ca6ab15dc74c532ba51a417274cd32b192a14fc74c84a900e64d549adc4a11a0d4d5e12b88d8a6ab4cac0b78c94a6573a6425480e101ba01cc99585a91a553a669ab8c9526aa3a6403c816f1bb94d661e788b4a6af32549aa807900e605bc68453558a823a6629a856f13523a6464a53538d1a0d7a995c5350ade4cac4d45351909e1e6c93e4e999d324cae2b4898a9d3314fc763807900e600ac691934f26820a4c74c4ec780f201dc9958ec69d3312c474c534f89623d4264ac49f00f201dc039802d003a32546d78c91191e37449a78dab88fa17e46d5534f8a6a325403c8073192237446df84b11b9a1b5c9a789a9095e323c03b8daf08ea262c9a8899c9b570a4c6d5534f992a4d3a9a8c6ab0d8a213c42688190ffa1a3c14985eca69f01e40398c91096215dc6e64c95895201cc6468c95191605d4649c4a719253256039807503f605ec2bb80731eba32529a6c7df20523ed4817800f02854d2e2ee85fea60b4c1467547e58fca215a9a4c8a503fe25329a3c6510c9e1774301534581be033c328866306793d960468f64a687174c2f453418bf245fa31dc79b06c518de31d86970c6d4bc62fc92f0a67f17e416e826a9c3f06b49944d5f9abe387c0d48d669abf06b40d18d5e8abb1a4c346855ca67b1a9c378533b85c20ce299cc6650162140a7f7c3db1fdd4cde21d84d4a487076c9215335909e4cce3cd835c98ef31dc63c81a9195d31de0d681a318ed4cc612e85eea65342ac050487b90f61c1a992cddd1a111ffe40c87fea62701cc68853038b523322656c07500e632b2951c073199545c61e493028adf15f42b74f59808a01fc22c87d30e2d323e03c8c8f095212bc6e34c8f80f201cc64884a1191d377625484af1e3526be35e8397254515be7ae856f00ee01cc00e802b1a563b341498f2f1d3a3d641cc8ddd04d915be03c807700ea15bc37c8fe707363d7475d86dd1e4a37fc35d93128adf15bc35e80df01ba01dc03a8073073206041c4838f1f3a10041da91f88adf01e4039801d005615bc8b884cf0c8a190c1369325135e4ca412b80cf01be0d0403c80751d02377c989c54f2625447e1a3911ea2e315bc06f80cf00f201cc00e802b22e209b499884a70962334c148834119f54cc68b88931119e258447e89670b7a0d1c12b835d0f364c563e292f9865e) (ReplayFast.packedGroup 6 0x21ec0ba8787076201cc07080dd1316155c981455b876214d44c585570ab60ec43958c7f0ac614d42b789a90d8a21643e6887d01fa0754088806918f2371463b8c7b865e082263cc56f13520c149b34c7781fa07542848dc504b208241b3840a8bef00b42fb80e109c517de2fb887b09ea324463f8c770a6a15dc43e4c778bee13dc2728c7f0f0e21ec0ba83b10e5601cc63b8cbf18f2142495180ff18f6078c0ed8cc90b0e32ba63dc04700e601dc65e82f900d227ec15f92f1197531de2fb84f709ca31fc3c3887b02ea1cac08883b100ee01cc03481d5192631ec63e850901fa14d417c8c811b8a155c1018c870b0e31da649c1d50e56011c0778535191932060ea80fb0e0d17de1d8878719c201cc6b88db705f231fc43d8175198603ec64986d703aa1cac088849f00d237446408cb5094214d41048dc5011e000c67885f721324d1a65ac3b10a1201cc3c38d71076236dc63f887b02ea330c20484071ba2320467082f901f6075439580dd019e01a4014801d094214d468a8ddb040606840d180b3196a0adc0cf923f073e33c41168de5a11e1e2c9244ddb83aa044403980690ed237143a0808f011a214c6788cb506ca47fa6e8c3b10f0e33840398d711b6e0be463f887b02ea330c07d81d50e560444034808b035a371429a82029b8b1da43b287410fce12040a14d718f0e31fc43d817507621cac24f80731986324c0ea86d7268a4d7497f9347056e101c16e8c81008e359e0d68d5f81de44c2670c07700e612846704d0f8f8e33ce428906498ff12cc395487b87621cac03a8073003a00ac3c38ca30222128428493131a0e343c0f1855710f633d46798047009a31fc99f8cce99e701cc3c3872b00ea328c08893630762142468781e30aae21ec67a8cf30e86403c6e8807300ea328c088807719ba0374067812d034215dc1128419071234141b3890490f701cc03a8ca300ee337417c80ff10f5343e6e8878700e64d8c03b80751a1e170c29a856f1352357c483838907a64d9a6afc56f135201cc03a8ca300ee33741b3936699e737443c3807307624d8c39580751946044403b8cdd22be113c68785c30a6a15bc9b389a88f0f12a41d8473180ea05fa227c1e30823155c0a143b180f20ec42088ddd00f21044793807908220ec403b8eb5003a00ac149920d1d19104620883b100f2113c39893710e624db41d8473182ea1042393c2bf013d14a60f18140889f108c97f441187621cac03c84111c9633cc720844f26ba0b8c648444f80f201dc71a80411ace03b422787270e46027c15b8529052638c2393c44f00f201d46ed81110082424a227c0791ace01d46ed811100ee38d402080df01ba033c01481a11abe067c1cf87271cb20784182836722be1d2414984311c620fb42038339056e0b2c2278e388e4f00a406e819f073e037c0678079082e48fc71c909f089f01dc03c8e35045a0bfc076808b093e01a4016801d211e1e1c3c587030e4e0a4c41a8e3109ca113c73487311cbd33ce1d8841100f201dc14a8e3488230ec403c807700ea10446b88dc503aa33cc6f24dc587621cac07a804100f201dc03a853504061da439d8dc5052a35ec6f24dc580f201d46f88d7b822204b26b8cdd1093e1cac1d88411096235c4088930d1af535c603c80751c1e35c47094d7b81ea01040ea90be9ae31b5c6ce4411876201e424f807700ea12c42088dfd1bca383c70986d71b3a33ce14a8df08823068439583b1095e06b42088079093e033c03b801d1af63b1c75a8d711d863b2c36b80b50166367427c8dc51e0a33ca6e2c6d71b3a45441754d7b8e5606841d884af1b8a12c40d68079093e37a46c28d931b221b5c6ce8d7a9bd30ec439580cf003a02d405986651bd232446e84de99bd2033c00e80b5095e01e427b82951dfd37a671180dd0052067c1cf80791c4a14ac6f44e2581220a547814e2380f200a417c830505fe3be491f8ed89bd3033c00e80b3056e075408880f500f201a4396825920720a5467982751e0a423c76c4dc58346068403c80cf00ee00746af8e231c5238ac05a84f919220a5471244118dd210443f2c5770b9d10466e884110e5604a403c87e5038e357c6b6c53511291f9637486eb07621f9467984251b8910461d8807900ee07042088d711ada35ee14a8d7a9adb01dc03c8d710dd6037c067842506720a4c16d8d6c9ba31cac0948d5780ea01cc0bc44118e5606b40e084110762010429a81d501ea037c0679163112a0adc1e683390a5233ca208c72b00f201d46fe8d570a6a10420e0c0dd019e00a400e81c126be02ca208c6eb01be01e403a802b035a22541e483cf055e22d46f482bb057a01e429484111d01371606f80cf267533ce9b98079265e329e1498e808a530074884441181be033c2128338876301e4039872b1a1210446e28d231ba2331429485ab00e601e403a8ca703aa04440a187410ed21d2c3e080cf003a03f410183b1034206b464180b50166199437685c11a4a142c2d1452980e601e403a8ca70e5634242088dd1198a075408881430e821da407e8535040606840d68c8301fa01cc03c8075194e075408881431f6a01dc67180cf00d2007405982b70a5233cc16685350a5633ec43e82f9019514a607e807300f201d465381d50222050c3a087690e8640e403b8ce301ba00a404782ff045a1c1c8478529073e)))) (q (q (ReplayFast.packedGroup 6 0xd3c1fc83bc8eb71d6c3e2538f8baa4e367d685eaa66b0d1c99a52d18baa4b429c5c6bb0c794e2682e835f068e2cba9c3c1ff1cd94e1695286c49fdb3fb4365538381ca100a9c0c477236d4dfe1e588bca6fb20b440d92c4a6f715f42a053798d3e1a8458f4c378ad615a461b5377838225e2498c1c112614dd69a38604a6e71a7c35188eea6e315ec7f54f758d563dd29b6c30b056946560c29194a6c704a41af5361868e0d829afc3d30de94d7637b86eca12b425436253598d660f7c3795353825206140e65351831e072a7ebcfd722454976351925c9fa70f6c8328fd322454d3e82e93459fda4192121c243046a17fa9a0d2e919e733cc439533f9fb21bca99dc46d25294cbe1ef8acca627091c301479d8f3a49f2987c8151086213c10d93530d8d4c3693e8b76a60718fc2ee92d4a5e3174c9344c8b8c7e322a660c6d719814ba6357930ea5c7175447552d7a3921a1c1488612a5ab1aec3194be78cde2f9a965c21b06c54a9631d884ea5473dcc715529f804a09b2924c1e7085d329e6538180a48b47245d3523ba32a3f5c82c486d90da1b128ebc4830c2147361ed8baea34318f431a86430929463e2bf85c6a2ef3dcc884516d88da180a800c66d2001458e3d1835ea2a34d44364514fa38219b48a6c82910ea1bca899d0750d9144c623c912184ca180a884c66f2479435640a91dca04b01b481250bf872a0e22849c3db2089233e0e088cea09b0c2c1a0501d8382223280dd18f23813e6e3508f9aa02307fc0da4fcd84760c4c15a4fc3a10e1bca7cdc5d523993dd62b3918c9e0b03bc8b14f0383ba40721d9c0fb076517de07785f699ff1abc67f4ee181f24352763c43925d11c2e07c870a992b012464a4ec383be063273ac517248939a607991209cbf0c3c91d4e41808e45da71cc3c923ad38d6079914c854b0c0415248698a2621a2433c50f10cd218e181886290bb00fc42e47ab8d3e1eaa65ac23d196931fe0328c7e9383141c4e04e1f808e387a718c39b253d38ae1ef8fe0872307e41c8485380da214a425c109109520d607688349c531bdc7cd4e2580a64b52711cddb016e008c01282b101ce138a2c6c1970b1937a6046808f2329376e06980d5056200e42714dd18a4a0c5c0744d9d8a42460a4bbc9770cb933c6094854692ef367467886a30122022c42387ef0a6213cc4d3844d12ee15026e2c25d058d36de6db88be92ef367467885730a5e25da6dbc663136536be10e85cc9b3b02440478d9d238136ae11982869b3b1a8c8d04cf18d4602440478cf10cc2260c6b8d1a1238135b67be82c499e333c435189b323423456048808f238133c66b68d150cca33c44c14d6d811e022c12e82c70f2e1a8c3724d15917e33c68c885d5105a337e40d88ea99930d3c1c548eb84ae17aa32ec65d11a223ac29788d291d7337c664465d8cba332419588ab0cc6199447088eb11a646442ea8591105a236c40d857319c346ec2f44cdf8cca337a32ecce10cba2382672c44d2505197666486850d420244047865d11d53386664866319bf0cac4554cc991d619b466488ab0122022c04782c50f1a336641091c09993198c47088eb232209c4661c8390d0d32fe12991c8997b0c341464cbb806a008413647dd8fba000c009916e996b0dbc1454cb184660a2a657c0c9091532b6808807e9953015c8264ca78236060a652c51f21cd327e11692d6993b3cac79c86551dc1326e35f8498993319bc3368c0e992f1afc2ee8632992704241a04c9187860b2c7e1482f992220bc6964c9189524d3a646c5ef190f4a943434c81820245b263fc2cb0bf209ae11a826a98fb07cc44d4c7981e614344fd4c758d3a110c62dc5e500751e1e3538786938310e427384d4916b101420183c50785225630f92e290f708ec7e6467b9cea0a5465344498892272412b89d28893093c12989e0870f026403a838707023fdc34e8449007519e633c80e70cf51cae33786f310e61ea441283690d22184a2adc5d3239219bc4e0441f861a0a221d8c05f0165071635485d325961b1a0e0cc7f00ea01cc2ad887b076207042548175193107061d884a90e56156c03a8073038a31d40d681fb038215dc09481cf1ad90716039855b00ea316c2bb856310f60ec4395849f18f232b429a86d71b3a26a4650841f038a22540d78727a0da1b2a20fccad00e601d403b8c9d093e00b400e847d0bf20a4464d41c580e6156c03a849f10f615dc65686d71b3a328429a80b1065622d20e0c55b0762070422684a51b5d070643d857702ea01d4039855b076212a464c8ca500e6156c03a8077193a21ec1d8872b0a1232b429a80fd25e2326c0268229083e328417c872718ea07040e28c97079e068c44a47278a6a1cac0d682bf26b235b21d9c1ad0e4d07161d980cf00ea01cc034801d038202dc0598c9709ee07140898ca9193210ec0e9901a8767037c03a80730056023c045808d193e31d464b82d707660aba63cc4a91b5d31de07080df0cfd06f60de80b48f0f3dd437845f7808e32322adc3b10e5621ec63f87870bee142424f817500ee01cc2ad8dab19ca33ac29a80910dae31dc6ce8cda98ef01cc03b8175197a0754088802918ee050c383874105f633643b48cdf040606840d1923f196131de039807701c203742ab8ce90aee16a22adcc7f0aee156a43ec70d0d95156e2ad853518fe) (ReplayFast.packedGroup 6 0x502e150952ca3cf517c1e48197281600e48f355378dce173aa9acef10d0a3ccaa99c4650a8154c63578c42a3cf46cc8f3858eaa5f15dca2f552d89a6197aa95c0d301a2100aa94cabb04ba2c8aa69d27129a6163a747c2170b9d39e673c8e970caa3a3aa93c5d50cb154961878402aa471aac386552187be102aa8fc66d24421b2aa8ec5990b8d546e12994f4a8830f240c79440a9ab535416455198d621acc5b15517a60e1bcaa8ac6bb0dee15fc7f955138dee15fc2e755118dee160c493550f87be3fe4884550d88a64a4a389c5990e2554261a3950928613dd634f8f74aa17158c8d455098ac6150c0948fd498b7178c62d550788ca151aa82ccf328a14f4e09494faa64317549e9486d8d4e21b2644cc890bd54a5e94b884ca4534c8491455038d420974a80c84329ff206c10d94fd86c60d74094869129c2151aa7dc44d0a914e3e336938ea9f341f429c4c89903a32229c7c6a1102a217c9c7883910421a1c15c94d8a6fb4df4a6c4f819f021b2a6f2c2f71bc946e635691b8a9ef1b147c0cf8124e54efe1ef866d277d202e065880b0b45503e1a7940f199153d61978c8724e553ce2bc8af2a9e31aec71854ef830a07224d1c9a30de953b633686f129d740fc93954e986524c22a73c32f0d0d539640a94e38f8a422aa70c44d0bd9537e33686b1219153767158fd99fb24ec2a6dc135235945368a694d98baa196aa6bc66d0cb5534612b94d0a9ab1e5c40f54d389be519a6b6c32d1ad953469d8927f24e5533e12e94cda64249caa65d4b90815499e42385d524cd53268fa835ea98f176c35b866b298b09ec30954c388d65132a60c1970b1d52fe223849ca97b1a849c754bb86364b7aa5cc70f0f9152de1978a80a95f1a1c41c94af106d52d61958686a96719b4a2354b189a6113427d54af84e23dcc8fe54ad8b364ba2a55c05f039952a623185fca94f19b49ac54a587321b7aa51d4710b1d47ae1e191eb077d52863578bfca93f0cb4343549d865e3bc28cec1752339526e4078836a93320e43378686a92f0cac1978a84a92b19e477b54938cda1acc37854918cda432640a90c8a91f1474271548d86360a1aa45c3471fa952263738604a8c308d4a3054878bba1802903c5dd240d463637287a306ba1a348c65223a4461b1aa42c24f1535520e1959446a9030cac161472b8d661caaa3fc3470d5a0da2a3ec3290815510606b9440a8f7024c04c84fe804f0254013946aa8f3519c1de54778a6214d45774fdb826a3f6c92681cca8eb159c57854738bb619ac32d545f8792517aa38c51d0b5151be34f8726a8db19b43c3546b877e0f0404b9466a8d3025404b83c09cbb16cc2de8e5c9cb7396c2db8f40a8cf0d541ab803aa8cb084c0e7810102f5518e2f082449fab1a8c7ea546186160ac2a2fd2712366065c2c7851d288216a2a2ec47528b7110427154598d4e4a3aa2bc3550bc21a72a2ac57d07361b82813c06d204d514e2cd86b10cda1bc2a28c66d267947f62ed867723fa48f2a27c63f0dbd513609a857b0a914f6e09a93daa6c71a4c9b1544ba6121bca9f1c3ef27c55126127835ca88f488483254458c7218d4a21c5230929510607181f91f9d4cee330933aa87f198496e543d85721a1aa1dc129251d50e62cd85670f0d4d8e9b18546a86f3ea413354358afa5062a19c24f276150c63569396a85f1f14207542d80760d5463a542b8df24662a14c53517e9509e12e93338d4e4ccaa12c5930b2228b2a11c5311861508629a8a98a66741947c1884f0d224cca059c05b0165507e0948563283b4a94365541b87a61c32a0cc1350a91218643087610b7a06d28dec6a3237940462c99010a82f159c2b58bfea82b0f7c82d5413826a151aa08c6bf0bca1a72a07c87b0779503623b8502a8170f0c1df83150561502634f918ca80f3e04362540588a648aaa01c5410a861104031847ca80304a493e53ff8ad230ca9fed3c124514fee9408362a7f32c642c989e687ef0d3c1fb83bc947f4fe45178591147d4fe62ca859318494fde259927ca7eb15ec2a153f3a7e616442c98a28942328345e28595142128362c8859314194fce60f859514714fc635f8c74a7df07fc95953eda7da2bfc2ca89dea7db16442c989dca7d72c042ca89e0a7d301940308546a3c31a8c8f053e787be3e2a806c677256e403491e53e5869e1af434e53e3872a3322386c70d0d8d4f861ef911ea45748ac96253bd863e4ef29efd2b7201a4f529eec257223d3eb67d692c4a7b708540e753d98d320a1c31e53d18f464f429ebc40f0ac607ec2e453d58cee1abc37851b9868e21148dc53d384a63e0a9e8c68d06b94f3e1a791f307de1af41cb887b07154f362cd86f0a7971af41cb838aa79309ec30a53c7901e21328cfc1fb233d4f162e986a91f05475e2ed867723ad4f0e16481b1081d4f0693f8362a77f4c249ac5335869e1afc1c746c9a66a1b229dec1fb081d4eee8fd86f2a7731aa436353b780ba02ea9dac2210b954ece12e93b1868e0d72669ccd30dc94ebe0c2858aa75b09741b144f3813a13ca8f0d1e10dc94eae1e2834f07de0efa9d4c1c111f94e9e02e80b4a74b07fc82953a3a4fe0d829d0c3df0f394e7e18f82eea73b1bbc205539b833a162a9ccc25723914e5e351918ca72b0d3c90452198b3648629c9c4450a36138a9c8c0e70805412e825887887f3)) (q (ReplayFast.packedGroup 6 0x4fd248dc1c112b201e40398563099207044ac844d08de07144c745b586920ea20dac59911ca01a401681c1262e06d448d83490d4a16d44d2928e8b6b037401485630a8633b42c541b580d2070498b8ec50b32239401686a52366224c2c98ed318ee0d1c4d2927d251e1e842da8761275e06d2769c07700ea0fbc85f4ec58b3601a24d2c12927e9240e298890291cb00b403488d50ace038406e85a90b36239403b80791d9201d4708886d1e4a0d9c1ca88c291cb01a446a859b01c203742d4802d0ace1b0c03b88e51d9a3b4c3c3851700ee01d46f3807319d2235446789a509820e5476286c101f24dbe3038dd491cb1a949b788e50d7e230c94b85532bcd57a63348786abcf01d470a95598af6233a9b7c60d0f0d4a5e4368367252e32aa9abc07506ce37fa824c0f50402412403f4f5d8d4a1bd437883670c1a244435f89be805b01a40e089850ade3d7498b92c701c200b4990c4e30b114c5e2cd8958a5af01e403984ce930b07044bc80690af63fac298898499db04d40cf4c778b3624124d4d055122d269603c80771d6a155c75d49a18af63dda4cec07700ea1a6c34b838e93171e6c1a493630e09258666e860d1a1124f6a6c88d9848e0a8417547dd80f201dc03a86bf2b8e1a6c1c9406998ee01a22adc5dd00f201dcaac424b863e10aa034c7dd00d226a42b781c112c2092c4d0866f00f201d42ad899d0c8a386c9b78f568ab707044b0824b13421abc337863722120f4c46c931726ae156a46cc07700ea0e5c1c446378ba621c443988751032209438792d6849701e403b86430c6d01a612589a10d521b1c4268f7310aa209c42782710f3607044b092e90cde44240f2948300d2236482e90590252095c4ce890788de151a034c069134a19bc35492b70bb6196ca2385110c2608b4676424b8382258403c807700d218dc320899d127a18f44c586bf120e2694832884d1ee6213c13888190d4e1754336883128a24c8493994470cb649ec0f2859f049633b607f8de4927b1a9c0e0896100ee01e431b8641133a01cc2e88f83134a19b4a238297052233b23eec93d065e1f7403b80790c6e07044b086431352511c33689a48fbb24f419780cf01be0d044d095e72bd209e4af589a90c9e1aa424f86c7109a3dcc03c807500e64ba433791091e1237e468181e10aae14543ee55eb865e01e403a856f0cde3c249b78df8abd3268449e832f019e037c1a080770cde3abaaf3c07900ee3c3c783860d1d59579623792948ab71abc2ad43b3808e0ecaa2ac0b122d144c637c94549b5f1bec6d7506b8cca44c264ac66120d503c60788c949c8303bc72055c38cc6570a9bcc6a326f13dc635e8f7084b301b412c50778df641da9a6c06d269945be0ea95a29dc312bc022807e90933b842548fb51092005c002916eabc7015c7f255e18d422052aefc337066a03a2aeec2a105d1576e83a86c6abb30c4491c53b58aee4ed2a64d4c92b2d16fe0ff85930b7d575e17982f1066a0ad289fc3db2895009e1e48095012e035c06c913f004d575608080b6aba7177c23485fcaba356942c755cf87b64102ae6c3db15a5572e34d8697071954c635395309abf011c0eb8d5e8c5f18bc34e55c9879a08740e755c78d7e18e2ac4d4672b1157162c88f74ab13562401d55c38bc2098c2ff424384860ad2ae0ceb10526341298ed31d0e1947ae0f591eaa3370a8c8cd533f87b64cfc82c55bf85460b0a8efc59923be1032adec08702f54b3e967865aab570d24ad555bb826a419aadcc4750a050eae1508185075556561279594ab6f0ae420555b588d2151aad9c6ef1d1556c61509122ab5f025404b83c2ab4b0264ad255ad83f20efaad5c3db075156a60ca858aab4f0f4c3d54e69809639a28c3c035230d5696220803aab4704440a1557daafa2982ad0c655054d567e2bb8548ab3b343477882951d7154c63589530ab370e2c0b18392ab330c6414451cf8d66473a921c5572485565e1ed840cab2b51f48fa9058ab27137c27d55919e26563e79786ef1e65562e0ca958b2b1b523c2c7558b8b12162c27181951f615626ab581310792561e0c9812702ba0722aafc6bf2af61a725a1d55f168556161ed8b26aac32eac2cd8ba2a5f7010403f4ccfaac2333c97d8e72ab07093c14c5581849e4162abfd57b071555f656e82a3164955ee1a8957a880301dc06f8400aae307dc0c05561aae25582abdc35300752d0e5c283e7168555e62cc8588aaef3ae474882931a1955d60ca858eaae72ecc33b8bb0aae30a5c1488cdcaadf344477a956d852a3af2ab5c03b0262150aab4c0b109fd559e351919a96570f6c59555659e263bc42048e4eaac70f6c1d355619d464bec67a435986b2110a3eec0f900e21f72aafc3df07b62ccaaaec7a910e5556e08f869caa331a9ca8c55598c7e1aec31c5557839605a40e6555587320e2a7ebd05907b63f5aaa9c349068e2cb248dc91b0b362462aa8d27520c93f667ec9358aa9f09ec7e3554d865e4c2aaa5c3db2211100603a80dd08020e22aa4c0a7039518ee31d8838aa8f0f5488f5545865e20f2aa1c32f15d933ce679933caa8315dc2a0513987e244e2a9fc3cf014e0cdc177553d87a620c2a9dc1fb0b9d4fee12e93faaa731484267552f8d56256274cce9906b93f4637d8fd0aa5b54bc8d454d3a702065ca6952c38baa4b0aa0cc44d2831) (q (ReplayFast.packedGroup 6 0x4d5e37581caa69300e4018802b00460f24a3c48018222075440052e58872135c9728458a67b014caea532380c6150298bc3e7069a0e9a984c6ad0d8d4a8e292904e9abb4c249518d5c8c0b19843025309835a357259fcb8307ce2cfa909c2330706484a96bc1d701fa1cd2959c31705694abe74a8ef505223af26b2d307256535766b281a31ab94a8e0d48e1ca52f093c1298b1ea52b4a54564824f14d94a5612b82531499499e021807ea37304640a1517f9f5245fa8cec119031145e61e681caa2e7492c157515384761884144501785f6405a89bd1530301447621d850f091143b601f807ea17f1ab43558b46a10b134c2c45061869a0ea27f8c1f3033d09be032803b08d209ba1acc039006e0d627e7c1d5210a05027ddd3a326611f5e75a83671e211ca63eb87289f3b015c13682671f1f198c2fe4f5d8dee173a72ec0fd2239396e72e8e5a9e8717748304f2584760c4c1434ed3821241e2764c51b088a1272762d109065e4c22736c31121823e3a733c4a7226d38de220948e9c2b0c6c1464e118d4646e2137c06504dd379e35486770de1373e336933d29262daa63bc66f239231dc40c8db187a620e49574d31974a0f9c5b2424b90620f4c12543f583ca142c8b9421184220fd42144ced904e21d2674c66d124932d63d1905898ef442481f91c884b7096c82c4991872a085421449858d3e165486a493d8cda1a9c34f85db20ca1eac6799447109e21540f28325066209c441391af256e1844288807108761cd43f690d509d21352117c3a1045e3eec84749258baa2074414893d0bd5246e33695a7085e0c7ca2349198d3e1654393490d80ca5692472c6a124cd229603a946b024200ea446c60d1e4d220e1e483c1012e4b743328fce9103079c0cf48618c4e455a3d0ccb5093a52fc01c837905151d76284854f25d51c16287843b090d107608981d30311105620e84150dd905260f18148894710dc25184568abf387c8bc88528aa73c943e241b584ae4c8a016c02d2ab2157a016c1b50abe00b43ae80690aa6158c0e0859b0f0e19a43d0456f88de198c94a45538aa6157c016875d0ade158c07080dd0b5201a40b781750b3657a40e0807700ea01cc2cd878710c2379c71b8ce90e0a36c2430c07900ea18346768e671c22373c382c0f510a601046564553836a157c016875d0ac601a4655884d1ee60704355869f01c203742d4807900ea0d1c2cd905b0f0e19a43d0855306ce1834708455380f201dc03a8ec91bce18242a987048f431aac03c80770af625bc31e85dd0ba243b44b3456f8ac601a4655884d1ee6038406e85a90ade158c0348cab109a3dcc03b80750b36416c3c383d3071219b4486456f80ee166c2b7905a8ebb23942afc55f0a8515be9ab8eba8abf01a407080dd0b5201e403b80750b161e842b7855f0d621d7447785671e9e3b3470a8553252e230c8d488811a623e749c388c68ebb15bc2c581b500d21d74452856f26e6061403481290342164c430856f00d204a479781671cda4d247ea8d31068e24423aec6b10b16061409480dd00f201dc03a80290ace3d3c7668e150aa64a5c44181a10eba067c1cf928f10da0d2c18281e122be420c1f6488380ee162c06e8075005246a40cf8883069e42fc1c9455f8ade01a409481b511aa265c2af88931232542c1a494588abf1a9c46a858b030a04a403b80750b26223449c81ff20224e842af8759120a0d147b9935f07252236698888c8f431e84034475d8eba40423d0c59b03824c5c7f5853112f9157ea64835f12321e843b09010836b246ca6d81b51f3a01a448d856f0abe158c03a807303021b3c0e092d7262d246e2af81b500d226142b38939036a24947ce80690abe26142b3856300ea01cc46a889302f607fc48d81292742264435f8904924b542c2af489fa60e565a44cc197079246722afc1b50abe227c2b793770af6038406e85a90ade01a444c807900ee01d47a78ecd1c2a3d7443b88130b7e22968d488a4913f06d42af889900d2037c06e8ec5132e1af42018c7707be070498b85791e261b3c7a1489980d225342b7859b1271157e2af8899124a227a48cc89323662462492c5af00d1227e35293969133157c034859b11a9215e2c888148abf01a40da86a501c20374362884d1ee6157c35f85a910ae4ba44a348578d4a1b1442b88130b7e1afc4268f7310da0f6c492889927aa227a492d1b31249157e35286c5109a3dcc769855f1c56230a2afc0690d4a1b1442b88131da616fc0e081b50abe3fc447e455f9da61a9436292a3109914f6088853d0abd3fc603a80730af646a47ce888302f60d1ca1d4ed3836a1a9403a8073118e23dc49883470af646a47ce8ff1251d26a678c860d1e21240e0cb83c9077d23962bd888f838225620dac8e500d200b476981b50ac6159c2b585410a86256423581351a62223c446d509120906d676980e101ba16a40da88e5005a01a4af381850d4a037403a807300520704362886d109e1ebc446819f042a04d40bd857b135223f2446d1b3111a23f49b88902911b57ac2bd888d0b2650c2af5c07700ea3b341b38e14abcf34c47694925a5d2249285fc3d310d93c963d785b49a63037403a807300520e5469883ef033e085409a81789da7038406e85a90b1534c603b8075217d223e2c98591111d33b603c80731a4a183469849a5826a) (ReplayFast.packedGroup 6 0x34fc04782331a7634d4b6d85571a9e089c30388b5027a352a45ac283047608f418c81f90b0e22d2b6ecd3b1a6a153c6a685571a9e089c018802b01d214746a5813d0e0359e4639413d887601c402190bd0e161f6c09e8700adb708ec69f82331a7600e4018802b0606354cb6d8fa31a9e155c6a486312cb15b6e1818d5305ee3504b5d96c6adb307d40a75685ad0a34fab6bc54f028235340ea81751a7143be084830d21de350ab6ac23324195b4e08590eaada3102410456cf861a3504b66c31b2d1544660f0806d06ce004481790470eea005413e4011801e004488c56cb88121f9c3b2873308620d941bb9175220a34d41cf8d3704b2599408796b0ad9307540eb8d3507070e0c6a256c7ad8a042463982931a7a034cb648d492d8e0a22b64c10b1a72042463981d5011e01ac07584a91092155c9338d4f0e2a1c643f396a9060635148978d52ad8f00e406a849cad8b141c28496c39a963b246a456c1882e0e42b5fc5572d2d5af60f181d91a6a34e40ac969f18e55aee3108d50ad7312fc3139203092d5ade039810901d15ad669c808300d601ec075818306ee0e541ba8d3d1a8a0c140eb87e70526023c69d8d3f2d670b2c19d56b18342067ab57c1d705f61f9ab54c08f060240ba041c0832afe5aa4b56c15b1a855aae28485070a1a35246a596a59aa659dc764557f82c6350a041c15f00ea1424283850d1a92352c6a98099088a3b247d396a50d7e18c4041957ead5314140c1837b06e23544284850d1a92354c30f94bead4b141404c85090a1614346a48d4f1aa6111424a80851f455a86149920b9a860ddc69e50a38886482a3fcd6a301fa01c4283809100e61fe46a091532d4a40bc0eb81d903a635146a78d37012a1a146a991671f451fe607e843b0a0e01cc0849161244e5a846a787f903ae07540e98d451a6a34dc0b080951a9a3e8c7338d530fee40a4244860d24020e0c69e47f9a2c2489c084967b01fa01c428380910b7a399c3f987f90fce1dac17a90a304115a868b0922701fa141c2db85390fee40a4b5056a78d02354ab52d6a503aa59b469a56a5a2a601c4048850701fa1f9c3f9843b20521224303967901fa141c6a68e67244e1a14262964b21ee354a8a9c2f505ee0be417e8d3f1a7a454c6a956a3894e59eab50c7050aae152c69a81611a995a7e14b8d40ad3b1a146a05699820e0a5c6394281850208f411d823305d20f1c1de9141047600d469c82b71a7e0a0c1cf82270a1203f4b4e8d5306065a62b4ec23d047e18bab4dc4171a855a66038808f211e40e439681d52d2f053c69a56958a1a354ab49c4bf1aa15a4624a80d5010d5a3e83f968d8846350ab45c6851aa55a260b88d42ad0f0ddc6a156859e4a5a0e1b98d42ad0310ec21c8d491a8e59fe25c964aacfb0d9469f91ff1a6d59ee6a6967982ee350ab3bc61f1aa159d6b378d42ace7494c69f56719a86057c0b18c7309563532b37c15b1a72074c9008d36acdb057c6a1566ba38e16d230bc61d0c2d4d1e3208663268d59a625b8894814f0f3c05381ce9b3f150c8d4889a9a3f12842548d1e9abb35746cf51cda39a2f9259fcb3f167a0f9c5c04b3f87be0f6c5974b31967e0f7c1ed8b30accf2cec1f38b7eaccb03d4100566389de139c6a5566189ce4b92b2fc1d50a9e051ab2ec11104b142460769090acb71fd43f484d6acb3148c24e5657a4a6493c17856558e0e4d34b29c017090d59461ed83df1659593e93b80e8ab0b04940cf54a187be5612858c6b12941061e08c87230e3e1c943a0874d0ed6407c8588186ac9b0424b25c059010d59261ed8f8aac8f024c04a9178ac8b15cc2a14d659aca38aab21c093012e1b9c37482f0a5a31a8496856418cca3e22b1fc033093918ce34c869b0c654e962c993a4a9930d24a64563d8cc63ef27ebd0590f361f147eb90930746102ab1dc66128f556be1a795aeac73025c04a834f1f7d58de811818cac6b0f9c8205633834a080ab18d029091158be04b8095078e0f02b16c34105d158ae3369482ac5319842fe55ed8bba57b2b13c5951029458e962922b103e1a348b156258d56501ab11c0371fe3163c7f88588a7231bf42d486bd2721501ea0392c4ac43140c27f844d09a64af2b0fc215026a47c2b0ec3c72c320ab4a3c561b88ca564ab0cc03b033a51aa8b4c46509be45a2a69c19729a645e420a83beac2f13742d28588ac2b16442ca8a00a243198c23d9120ac270bc4b08c1050169583e2f082631929583623a9338aa2f0f6ca8b9596ac17164c40a560982ba0e32b03c1110289581635692572761580e589825314b1580612b824f155957fe0cb93aaa1bb437438247798ef217a23e8c7d90fa157f60f095a2abf703e477055f98d5a576a251c04f094557de35f8392875b0d2415183aca9d753ac41855f584ae5542a62c6b7298957ce75e8e0106ce3c5a911c5db0cd6488aaf8d0692b0557be4078798924b0c7c49255ed9e4a18f2af5c25324e557a618c92de9fdb04a482e85631fd9579e2c78c7d0b11575634e863d1fee5752aecc2ad1f7d44560119114abab0c641be8286ab5b095c99955a78bba556633084750bf9417e139905eaa13198c2ff5459848e3252a1dc4750a814fc629295d8a72f07ccad65305aaf64fc266bd387260a335a9c3d387052a0a4c74353879cee0a5c7565373852233aa9afc5b7040d))))) (q (q (q (ReplayFast.packedGroup 6 0x152c6a986071a9e32948978d3f1a8a023c0eb8409202d484634296a4a2bf187c76450ad916a352cb3185070a714286291814d062249c4b5b502d81ea01fa7e7c8b500e25a248b08d391a8e0764250902c9ceb0c0cad04cada69a121a380d1271aa21046012884b1a825a2469c80fb088a352c21f8d472cc6141cb3c8d4d0b7a12b429c82e78fea07a63f489c083a3053417a82fd2d6e35020a6c1d118e6053424f80d11a8605dc6a6964b095a351a0e8c14d05ce352407284b1095e5a146a6414d916a0b9c6a4814d1a7a0744286850b0a0e354c6a78d4b03ee07e40f984451a6a351469b836703d231cc80f8fb51aa21c6cb3481f59dc2351a0f4c1d10a0e352c1738d4903d2353425e8fa683d3053469e81d10a16353c0fc8d4503ee34d41b381ed1a7207cc90888b50b7a457c7e741d183a207a469c84111a8a07d40f881f91a6a48446a785b70e0235342a690a102851c066568700882322d42088cad18e639d40f48d39029a34f403781d1060a032c3b590ad1a6a07dc6a785b70412457e06880e3080e10241a08d40a15b053469e806f116a39d40e88305205e1dd41b3827d002a096273ac8b505ce35240a68d3d01ca024404680c11a9634dc22281ef03e207cc69a8d451a9e44642a68495097a3532656c8b5029a34f473a808d0006003c69b81ef03e234d46a28cad22bd39d66a881e91a7222d41738d49029a34f40728e751aa6187c8ab8d472d720c1417f8d451a7e07e46528d4f1dc2598c2db90acad7303941738d491cea354c30f91571a8e22d40a68d3d00de074488dd02f214f1c647704e75916a0b9c6a4814d1a7a01bc0e880e5060e40bc38c8ee11a8e07ae21f911a83d322d40a68d3d03a207a40f381eb2dc234d245ac0f901fa22d2208c60705ce35242088c732d260b9c6a480e509351046208814d04f234f2208c60705ce352407284111a8e455c6a84411829a34f403781d11dc21c5413d82550fce02340078d37028207bc69a42e7829a34f403781d101ca038c28484111a6a07d40f781f703d2351469b8d4f1a720c1404680fd205e40a4b5c8c73095239d4173854b1a9a5b8c6a990a7091210dc6a884c11a8d5b8eb5c8c730952053469e806f082234d40f48d3901fa14240f78d37011a07440fa8d45060a40bc38c90290c1a5b1603f800909110b9e0a68d3d082234d40fa8d45060a07440f78d37011a07a469c80fd00de5ae463984a90a1240bc81496c505ce1834b718d5285cf122414984371a76350c6a882e71a8d5b8e07280e3214d39d60a68d3d082234d40fa8d45060a07440f78d37011a07a469c80fd00de5ae463984a90a1240bc81480e501c639d2b5cc4111a6a5ae40b096c4a26b128489a56c5882234d40f48d3903ee353c2db8d4d0b92129c2a58bf8ad7314242088d3503de34dc04681d1029a34f403781e91a7203f40fa8d45060a40bc81481f71a9e0394071849f2d8a35342a58e75891639d4b53c6072d4d1046284814d1a7a0744b5c8d3901fa10442ab8d4f03f207ccb70cd451a6e484418283672dc55b162638d5088235ae469c850901fa212463984112cf55ae6284814d1a7a5a240f381ed03d631cc69b8d4f1a8a03e42ab8864882314240a68d3d0a9e104469c968903ce07ac6398d371a8a03e443244118a9e129c2de841121431d2c403856c8823053469e965f08224282b50d66d18e5144628a8d490a3214446a98d4b088a2252b42d1831a8d42a692582b4a1430d9c6a25025873e06327dbc0fb01ee22d669c968918e510460e881f503e207e469a92110822353a3aed6831a890e063138288829b0e0469a966d02990e063ae838102991e863a587e309151d760718287007205343ae96b91aa11d768548d4901c60a1c01180d1029a021c24f828d0c0e07446a988b50a2e35146a181771a9a153c24587df1f6a050cb70921087030e043038d510c42189c6a98d4901a23e546a383652d1234e428b843701fa128481284891a8a1f7c0f881f91f6a48440a48d4e870303440718289051a008c01c8365010e3544b448d39098e3e54b5c8d4d1a8e3524b2f8fb70eb905360e880e318e605349239253051a34ec8508d3f06ca5a846a9808f060634d46a183730f4234e4b6280f903ce484412c414d9aa231cc03581d101a2038c30386210c4e18946a98d490a2e5a1469a81f503de07a46a28d371a720c2404680f51baa1cb46a39039029a0a1c79282271a7e0a9415b832b067a35020a6c0dd01ae0a0cb508381029a428c69d56859aa218846a986271a92145c63996e72d0a353c0fc81ed2dc95b9e63980d101c60a1c1198d3b052e35041a08c731a860a5c6a08423082e5b963d08d38ad0b35242ab8d530c0e07441b281470e961f8cb72848d00fa004c00b825906120c0cb428d44ad775aec14450a1a1423542b72c55709155b8637796e08f43354407187a106ca0a1c146823f047a189434e47a19aa231cc07a8d4501ca350c8508d53204a352431387a0a04b07441848517204a155c6a781f31a6e4844b71c08d04b140969a69025011e004c69f848d0c0e494ab70c1f31a9d5b7e165833cadbb0d9414348b5916a3524b6dc6271aa122d60118087093e08ec69f8d530606023c1418233063200d43038517116a122cb6d96d91a695b6eb448d3903aa03f49a648b5806a5b6469a96dd0aae07e46a7413d8476) (ReplayFast.packedGroup 6 0x49c69e875d1a860d9c6a281f5029a397a0fac0bf1a92145c1588d3503b60234060810f06ca22d412c4127806a07d40938fb7083e3502093c18503ea049c01a860b0ea9049e05f8d49056200d428b8d5306360a3c1a9812683eb00d40fa831919235a0c1434869880e0e420fac8b51a8a35443108d5303ea1d7605f8d490a2e1d561588d35011a076c317c10f018209620fac0bf1a92354c28b82b11a6a076c046806d0182043c1b2862f1a823edc792872d1a7e1d3c3ae40bf856234d405f81f51a7a350c1b38d450eaa31cc1b2814d10d232446a08e5f882e100a648c75510df0a546394869861e1e2614a8d4083eb5b6c0fa4755ad2600dc01096908ea7035424a460fad9e0a1a0fac037093a0ac469a80c1021e1414290851b1a9e352c0f18091116a1c1c45a82b11a6a01b428285211a9e078c060851b1a9602443f38715006e153424c8d4d096a12f46a38ee118e502fe05f85211a9e0ac469a850503c622d408780c10a36352c0488258817f00dc05f8494818f01fc003827c817f031c7da871b0eaa31cc05f8d3d03ea35047db8ee11a8e21846a841f5806a183c1868752817f1d5463980c71f6a1c6c14a81f51a8202fc3074755818e1d2c3fd849f2d1212e425e8d391a8e35342de90ad202e350430790a12d2907d66a884b703e9031e1588d350eaa031c0ed8d37024a183c6a08037093a18a4b454755856234d408781408c1f0ac469a806d018200dc3aa830d061e0c2c69e8d451a7e0784047860f116a40ba3abd013193d1d561588d350182043c01b8029005e053407496b701d6042c6398d3903aa050412c8fb5011a000c38d8d3700fe049424f886f1aa11d4e2868d530c620a22317c30d006a5b72307c775220e327a305c365051510163aa84310f1608b41b382a506524412158c2b1080a354c1888d41063634f414a96a0880b101415881211a6e023409180c10d0a3504186860b0c1e354431786191a9118be69e806f0a2e22d4396460f8c160ac43428d41061a34f403781211a6e101404680c10eae1cb4b368d4318e603d47e7460b824234dc15886851a820c3c6a2830b1a7e0e8c202810f0e9e0632202c2b101ce048469b8029005e074c0ee8d391a8a5a2472f831918e6350414a8d3c875f0d94812840486730e7c76142b1805e00a40a6833901d20ac46a283af1aa61a146a08d4306ea105ca9543af8672354409186170d010e961ba8d4286730ac46a283af1a7a01bc0908d37011a048c060810f18ba035428288b50c5e34fc3a98d490672354c292851f1a9e352c0ef862b0876032c8178735204640a43f68ec303121e2438284d5074a182c3078c9086731a146a08d432292105c7df83388ea70ebc69e88b50c5e34fc116850501aa0ac46a2806f024234dc04680c1021e148428d85231a9e352c6a981df0caa1cd43a987ed073e21a4b408c73052a350c8a48d40992315447c2462f856235143178d4306ea59ba317c50501aa0ac46a283af1a7a01bc0908d37011a030406590230c5e354c3428d412d360d023c4c5052ce21222317c10f006a14946a7862f1d851d761d1818c8eaf145c28996c28563048469b81dd07a60ebc69e8123006a0ac469f822d07461d5c1528d43056e057c6398293230e34ea3abc10f2c6e1e22158c2b525da0ac21d7d687075d18be1cf82b4875f00d414340c181820bd401a828701820ebc6a983090eb918ae25496a318e50ebe06082f5006a5aea061c62b0c5d030617a8d3d060e354c33f8d3d05fe34fc17a8035056a0c1c6a9851f1a96148c6a4843b0a4a353c01482ff1a7e0be46a083051a8a030c060810f006e0084017839f28ce0ee41d78d371d861d443ab87ed1382351c6488d3b04521c0c0218c7322c23542b18c1e52cde0dd46a2526183c6076469a96ad1a71446e035850b116a446a913c039093a3b24b2c84990a0a14846a58d531a9e498469e823b1a7e19546a884bb097e12dc6a68c731a8e489c2d984392cb621aa930c5211a9e14146a884bb097e12dc6a68c731a8e489c2d9843910d61fd414987e91a76135c11a86551a7d212e33482270072008c30385e52c620d9435f82830c6a34f4425830704fa31cc3b88715116a3b841498d471a7617e425b9115092a3e9c07380d524c213fab18c035029a053a9b7c351282142960f0806d116a4dbcad087150e321f6412a8141001e005c9a68d53214a3524284883f2d52181cb3955a1916a3b846a3844300fe127c2548d491aa2189c24c536f83c201b445a80030012001402181411a761d2c3a0924f0fc6181c41f8d490c62354c9a6c50d061240ba975c06f1a7e023c38a87e71a8648466a281e11a6a075c7e7c15b1a71263633785b703f616646a485091aa2131c6a685c90a9619d44c68fce870f351c6a484370a1201c404c849f116a053428e92111aa64bac69c838700e60424b5b90d121ae0c3c69e8d3f1a8a18340eb96312d510e1e04c851d2422354c6a48d47029a31cc9a686070c1a34f4927830d21a234ec0339253197a0a2469f80352d8e0e1c69a534d8a1222d46ea52eb9a9214246a388b5029a5a240858c7321a234f43068dd4a42335246a3831124225a3c69c5211829a147418896b718e6142445a936f0a1201c445a8ca5225e34fc6a2808f03ae0c0488d50178fc6351c24f85bd116a48446a480710a1210dc97586850912)) (q (ReplayFast.packedGroup 6 0x73c6a280f503ae05241808733197a41c43c58281054a0c7205fc0e7068210946a1406787423512014c029209a354401490af1aa6101469e860d1a92181c03388e71a9607446398d3f017e3ffc6a340bf8caa144c02284af2cc64b942f3864a80cf101469e8d51005242bc6a98307096e351c033814d00f2435c69f86071d92143445a81d118e6352cb3184390caa135c85387ea80cf148428d8d4f1a96024420f4029880a34f43038d5103a231cc0339147067a354c07382f5061e0c2c3068d4922ae351c022802903a231cc2578c9880530744639849f116a1434975902d0051019e2028d3d0c0e35440a68335017e10446a4807900ce34fc04782ff083e353c290963f01d1107e25b8d4703a231cc930911a80cf354425b807903a200440a682cb21ae019c24792271f6110462028d3d0c0e104205fc4051a7a0cd430380bf1a92104630686791aa502fe303814d0822148405f85231aa502fe6a7969b017d104603c80e90066125a202c60703a207d463943af9fee0a221d0c4191a710e1e6a08d3b07070c2cb6f4313867a0adc73a41d19aa20e0c6a981d11a9212fc208889483a307446a091532cda34d4b448d39116a59ec009c50903aa129c2a78313002659521c1c1d12d390c4e2538312870312fc31392030935074693883811aa607446a14381ad1234e40a690a1070235243fc8d4a83a349c40e891612d1234e425f8d49131a1fe46a783871a9507468b08d472cda34d40bb8d4d03a2153c2a68d490e02353a0e8cd4d095a5a2469c85bd0a1a22d4b368d3503aa2fe42e487011a921fe421b8cad1a9614740e843818a3e0c44b5b431d833e34da189c1d50a9e32b2158c5090942433a147c31f1aa6147c6a585251a9e18ac21d8091044e01c445a85050022053462e8273046608ec69d8d3f05ee0ae4b5e8733205e37943c59029240a121c24486572d7e15542a88557101234d41d0838284eb489c1c041499a8609d40a48d4084eb0c0404796c901ea0d9403b806b0022053414b8d431aa234ecb6582330a0a09d4189807f051e351c03282b08627141403b8011007a01146a382b1ab4a21846a5850f1a9109d6204871504ea1edc1cf9174851f127c25285111a92353c313912a84eb00440a687150e361edc3b591052cca5ac469b41f5997a06366a1814986ca0ddc1b9837906de34d48528d44824f075cb6840c38636188496640c1887e59a205fc6ef1a8900a6b468d38802302fc6a4850903ea354c0618d3d0022353c014802f018234e4b4493f10f1231ca060c149031a22d409382b11a6a030408781d50e0d07d60088d4f029222d409380bf1a920ac469a80c1021e00bc0a686851a8207d469c81d5109231ccb5b851d1a96024438341f582921a146a08127056234d40618d3d116a030405f8d490c1a10120a4c127018634f405f8d49056234d406088b50292354c30691191a8a0c3cb4e4149824e030c69e82b11a6a0304087831d062e351469f81e106ce437a093c8b5017e35241588d350a9e35340618d3d0022353c0938d37021e05240ea813f1a725a241d78c730b0e354c6a5860d087620fc3ef8fb52dae350a0a4c28f1a8a0524187831d2d1635020a4c1f5056234d40618d3d0292350c1b2828f1a8a02fc6a4854f1a9a049c69b806d01820534396903904ea0c4c6a0841723fe0fec69f839f211e0adc19d4313852a107a147c2b11a6a030c69e8367029300446a781271a6e0524158862f1a69030e0088d4f01860c4c69f831b1aa6023c060830d1a823edc1588d3500da0c646a281e10e6a1fb40938d37017e35242c388671a95030e45a81271a6e04941588d350182043c01a860b18e65a2469c81d50c1e354c061818d051e0d9412c460f806a0a1c877969c8c170ac469a88b50182043c01a81f50e5e07846a2803519210ebe292880c83eb00446a781271a6e052604885871a95004601a80111a7a052418c96dd002234f40a482b11a6a078c05f8d490aae049c69b80c1021e22d4823808f1a7e0ee47e64149916a351405f8d49021e0ac469a81f502921d040088d3d03c6155c03680c1208e5aa469f8313031907d60088d3d06ca00d43074011856234d4008836703ea3512008c0bf1a920ebc6a9860d056234d40f185570182043c45a8011208d07d60fa8d41017e35241d78d530c1a182c0a683651cbe350a305c0bf1a920ac469a810f06160c3c69f8d4506ce1d5c0a44405a23235146a1841720fd0ebe0fa8d41056234d40f180bf1a92155c060810f062222d4383818d824e34dc01a808f031a34fa0fac2b11a6a078c05f8d490aae03040878fb7052a31ccb448d390d0a354c3838035011e34fc95981271a6e02fc6a482b11a6a043c1cf83b91a8a0d9c0a4908322e906360ce82b4824f02fc6a48509080a35140fa8d41031a05347db82b11a6a076c046806d0182043c396874f075e02340938d3d056234d40ed81f51a823edc05f8d490182043c8238d430a9e0a546a6841f82ee31ca202c1f51a82049c69e82b11a6a0d9c20241f583ea354c0938d3d056234d40ed808d017e3524060810f116a14246a1924304b2353c1b283672d823512202cfb70eaa02fc2848d48831b07d46a981271a7a0ac469a81db021e0c7418b8d451a7e0e8c202818c83eb5a740fa81271a7a0ac469a830f1a8a0d9c45a875c83eb22d4b4e82b11a6a) (q (ReplayFast.packedGroup 6 0x1b9c375842a87470f1421643a18d46466a1c3c6fb079a46fa1c1cd1f095e348a1bdc1850746163c269900c86e30b041b7d0fd06b90d6e34885d108ea32541ad8546863b198c30142a5856e517a0f5c69903a207ac35282a5173e0c74a8586cb109e1e6c82c8b08863b068458491a907ce0d342b1886d24be4cac0f1804d02224442152c2a5134a46a4a098b8b0ac611345d49625174a11d4189c52f17290aa6a85886c854b542c0f5823d8d96213c3d7823c851f0f3c0c983c305a6071a143cfab286507461e481d085030dac2a68fe084eb0a8c98b423da0aa0f9c0c291c510d908ee1ef947c83d71afc0f58b65047629aca138ac68477269435286bf03d62d945a4823b0cca2da4a028b5484771afc7b383cf03d62d94832885516d2547c18f8ce883d71afc35d81eb169208ec3318f890dfa587c0fa423b8d7e07ac3528f67047604a4563928f28be554a11dcb490a8e11d40fac52f16a907ae35f86a50d2e190423785470a8218040948563048e4e1456341d1a36653049cb9470831b07e42d4414d8dce13ea09ec6652ad102fe34d86970715020e28581e50fcd00f61e6842e805303f48aa401580be5692008c105059a48ca002c00503a231cc0088d3d05f20c1417f82931a82351469f8d3b1a86105cb594011800a03240e88c730022351417d8d41031a0532008c00501920052002d6ab0022001469e8015ad0600f469a802901d6034c0e88c73050e0a348038d3b052e35046a8810b0c4e34e46a4813d10910016008803d1a6a00a407580d503a231cc0358295052635046a88d3b1a86042c20b8d3903aa020c3f3902f0e2a40a477080151a8e0024002825904f620fc0f58d48810700f469a8029021634e40ea808f011a59f40414015805203ac06a81d118e63b8403f8d47096212a46a691831a91004601e8d35005203ac06a81d118e601ac6a281e1017e35040088d3d06ce0a4c6a880151a75004605f8d41002235140a6c1d118e6401469d8043005207d401e8d3503c203ac03590711e4a354411e8d3f0c4a5aa438c95a0817f00440e88c73052e0a5405f8d3b046634f2061c0d3050d02fe01480d303a231cc14a82871a7900466a280bf1a7a053413a8d470022023c69f823b0122352c01480cf121a34ec0e88c7301865a7a13ac14d001e000c1b2803d1a6a078401480eb03a231cc257925100fd053601e8d3503c200a407580d303a231cc035902f2052030c0a68d411a8e0a5c6a88d3b25c2491c6a48607056105360e88029019e033400880c31a8204346a1836f06f20534b4c8d3a829b08cc85140c383a2063463940bf86ca00f469a8d4503c200a407580d503a231cc0358293052a34ec6a88d41002b020c3f3902f04b21c543ba8005002a3b8403f827d1a8e12a430391571a91020e014803d1a6a03ac0e88c73011e003c69f814118fe3ed46a3871b1dc100f6008814d029e482c01e80bf1a8100f6008814d029e00f41d28d44807b00a401e8d49002205340a7808306ca035406980c31a7a09d430696a684eb00a407581d118e60a4c69d810b1a72075c0358dd51a8e354463f831d1a7d030e008814d2d0e053a01ed57f002205340a7802901aa074401e8d5301863504085818306f60dc4b3b94be807b00f40618d40807b07446398d4d096200440a6814f005203ac06a80cf019a042c0c1837b06e25ad4a5f84470e2a212c01d803d00fd030e0e88029063e5ab40864067893e3e9a014c02900ce34f405fc1d110dd019e01496cd1aa200a403386212d15019e0338d4900520c7c0a6969d05120a3c96640678c4e09d2014c1d118e635046a88067005234f431381f4805335040338079029a0a04014850d0a0e354c6a58311013203a2014c2811a82019c03c814d0052354c188927101d100a66a08029017e34fc17f88b503a231cc03582a5011e40bc3ba8c9f06ca0a040338079002205340618d4b013203a418784051a89030e6a08029017e34fc17f88b503a231cc03582a5011e40bc3ba8c9f0e661e2c11680c30caa0c3c15483e71a890a966a18d41227a4842140c0bf1a7e08b417f81d118e6350c45a8d4100ce01ac07385050a42146c2918d4f1a96354c061963103c634d2061c08f0e661e2c18940bf83a231cc149838680cf02fc6a48029029a0a946a580c31a7e025c86b90d11a7a0e8403a8d3503a231cc033870b060a0a02033c1d503c2019a061cd490052074463982a51a9642f43f087090822030c69e82ff193e0e0c38583652cea34d2061cd490052074463982a51a9642f43ed87e9017e35440a680c310ce354a208c2a51a96352420890791a79104601481d118e642f43ed9039045a0bfc38590af1a86354c9088e75061e427a152cd490a12074463988b5017e01ac008814d0132434469e82a5074234fc1a090af1a860c3c6a98d4524225aa43ba886306ca10161b396968743053497f90d6854b02fc0a6809921a234f46a48029054a354c18880e900ea34d41c190b91a7d0e0e28481d118e622d40358d43082e35149088367063b5aa43ba8c9e854b14240e88c73095222d4014806b060e0a4c69d8d430846105c69c8d4503ae0e0c69f92eb2d5240a4b624281ad3635120a4cf25200a0bc205fcd4901ce0cf428280e703a231cc0358011029a0adc05f86eb06820b3c16f8d3f1a76023c11582931a7a350c7c984171a72) (ReplayFast.packedGroup 6 0x15029ebc04f08b54f362a58dfc9f9b3f3417753c9a66e08cc9e0c05704da17747ce53b583aa05029c2c233192e09b29b9ceed0a9e37aa99bc057046611bc136532f8a0e032a3d0c5170f414cae15b8ca8a62f481c136530f80ae09b2983c01708b5196e363884f04e22b6c15c865aa4471aa491142ff80ba09b2153c22d05fe0a9a57cc0d515f14c163428d00a5ff147c27152eba2fa456a6e8c0971ba140ce0469032876f07c41db9584a5cb139c32c5275a4ea1b12966c3c50779030e0618086911b3ce44468ebca51f05940b98542a4d7023c17b902ea0d341a414f460f8652094c307504ba096442263ecc7d0a8513fe2a5854d1c090ec627f83b109f549861239058a4bf095c40452518aee50ea921c12923a5154e0c28552a31f15ec4c04fad8d423eb23d6c3d50f5a463a91bc32f27b9489e3569364a0271a7c98747278d3e1c9c2b19012a44310fc2a05211820e4392905c641269548161ed91c8a40703ec3c251ff8bba0c722a9c55308194726687840ca37f570ca5451b98d860e724f4c9e907b60f9c4f549ff972a164c4ff51a19756164c504519b81de028a8c7c3d520c146361a4917784ae53328bac1ff2a2d455618283011d41424e1239092a2a7068cacb5149830a471289ec699215144d609196d8910331f444085c8a26715ec7d384950a42162288dc3e720b5444629a91078a622fda882c12f026e00ea877c14b26093d1e0e98f469a731abc69c455586a61552009c0fd0025437e0ea8146a1ab1ac49e650d389be588a868c29726e5009e01a8026a19f143c99b50bd8df64ed2493c6f9124d15461cc8550a15b142489a4fe385a63f8a853c09321a5429607690ec883b147c85c421183461072019c3950421007e019801e8e031bdc8c741c383861c02851c0732bc542861e595d6a13f1a8c8c650958d764682841c57720ed009e010958a803f007c0135079820646020dec10303793f960308fe49e8f03bcb194d1f861a48e268dc1db2371106e02f844109ee11f2209c41308361bb218bc31723250e0e1c184a71a3d0e0e1c184ad0962346a1c1c3831e8d41c62ba90478dee171a812c66108da13ea80bc3190519404e34f8847102a207442786c70d161a342f493d31fa9401e803945e87ff15f41ff50078cca4b727e7c44d0bd13ede26995789f574ebc8304cab8b3658d2408c81119553b0e2c98842964b0c1c13e4b178d0a103a582c4d12216133a57cc0d10b512b365928af90af62b3458b85311fd62c126a9c7e305612c965668535162d2c860ff8d6495d70a0c1224acd91d22c945758f7115992c3e2ba8fe695d72c3c4748b251aa61664a88954d15d52c7635c8ec2961f23a45928d530b321a9435e86bb159a2c3c59092e90cde21cc4128b1d15f23b0e24193c8963b354c2cc88e9164a1aec59092e910e6209433786791d862c3c35e8acd0d4a15fc13d8f850c2a2c743228e1b0a9e3d6a7c9c2171ef93e16337863725d13df62ba8f5c9dc31ac41ed9089260e1bd276ac8190ba217a2761c8e9164a354c0fb85751ee23a7e08d85429d3311842a04e5f826a060a56dd2210d8d297e34f881493cb0d3c48148ed825253ba474c69f21aa41946a9859919e64d9c52f866f164221643e683d313ca2bac99783db081e2b6c1a781fb11d223b42bb85cf0dd250449ca85430a82018cb0c49e58d861bec4f287e49aa3177464a49e59aa6170c10e822313ca165458285411fd61694a1d84652c962be424a8651105d297e1e9832f15d61bec1958d5114be08741e589e50b2a3dec5824d539a9e1bdc59286a70df62bac19786c710b21f349eb8d4f0df62bac19786f7164a1a9c84a81fb0aee17226a8c31f065610bc1e58a5e924f1aec4934d4f8aee171a6a6c6652349352e2e994c49a930f5483081a32265351e31f89ae9a8b0d3c1a8819f2ba1350e57b8d4195be31fc5604d3f8cda19bc62c45018cc2137c23385009a73176c33b861290db07640eb886c992302742ca8f7d059118ae195862a8f0b023c3c24c5d9a721e6c3e28c5d14ca32445408d3b865e5482648cc911a721e7c413881d18ba29945298a9925c62a5469d94c7152d34ee37c86bb0db214fca434c919a721e7c40e8a531a76324412b9273153134f62ba85409a7734e43cf882718ba299454b94c7153134e65298c5d2802299262ecc5d150234de35e8e30995b4f048e44c5d995a3dc4549857d026a27342c98d37065e317269bc399080e0ceca4e4d358b262732691c5f50c9533a68bb8816995b1a8c5294c918c7e190c54a4c879032526263fc3df1d8931ce356906e98bb20542de942e931b095c4c64b398b324ba2394c04b08ae1ca4050498d8d465402473c25d116b20643cd94fc912b0f6ca3786cb10da21642d887cd2b2d21be05f863490cf159c655486387b6416a430c7ab26ed2126284884890970754101480986923a623fcc6211c29111e22384948f6f40fc96247898df646623bac66d29b11d760e5805b03911d5e030805d03991d5615194728e5f196c93583a68e0f439c88683bc8e03040c32bc05b016918be5958b388c5719bc6438cbe8c1f53542f5460b8d463e2a2c2ced51d3e0a4c6994555a75647cc1f7812124a60e4a2a8c5850d7a1b7a288c4770a8d12962ca86e4891f0f3c0e4441f8b2a210a20bc3c705d51046a658686880b026428e9236874b)))) (q (q (ReplayFast.packedGroup 6 0x3c4a443d41304491006443899d27ca100247bc9351d19221e47b88870e4e0704485935910ea1c3ca73490b8cda25d23ebc07900ee01d43eb48f7910e4ea2463c6bb0db9221e443864301be038434080cf0682231c485866f264e3bda463c72701be037420180cf06820f7c1978ee8910f23dc06f80dd0806221a3ebc7d71c09221e0e0888711f91c9e498872701be033c03b8073003a00ac463894d11ee19141a0826d199d23de714802c918f24e44a3872701be033c03b807500e60d049dc8ccf109e2134123879b1ee6231c47b838907a64422463d3b1118d24e649c872701be033c03b8073068255ba49cc0df019e00740158641068209b4393807700e6333a49ac60d1d2d221e03b80752be51c9e0168939126216043938935129a038406f807900ea221c4a186070cde1a047a985571c31250e35389430cd225224a1c07900ea250c70b85571ea1250e4a386c510aa1c3c498807900ee01cc32089430d0e1324226922d05220a5c673494980ee01cc4a494471a5e0a5476849498cda25226bbc62d1c0d221e3938935129a1a9c362884d1ee6221a49ac93101c2037c03c80752a2a15fc4a386810d5e19bc49c8f531c32155c6bc8f5a8e4f158c393936920cd221ea2889488e4f158c6bb8887126216646be894d1fd6150423789351286165439388c69afb24e449880e101be54544a386810cde1ac403c80751af23d5c2a78e1a9af319147c289429aef158c03a8073042e04d40bd4219843255226b4c0632955358e35092f09abf45ac9f192009ab31a741dd91728c671a6c34c8639297618ca398c0730e61355618a913c9aa714d42988b8699530d341a48ac68fa339ec36b8e8287ff1af41ff47a1a98e526c34347538c8a522432286d90d2e180230dc10702e6592c2a4455f8af23dda1c0c5e1046617fa1bed6012c050b4632a8eee84b336240d68e52828f1e5cadf40c589723ffa061c43f09721d4a025c0570466151404380d301aa491c0258381222e4f02025c0570a8a021c02580d52195012e11980570a8a030c04380d3248e4e14b6a804b0ac61502025c2d1009605ac0b68f2280970b442a28e25009636440bb8d8480970b440a380c500ae151404380d3248e08cc06193850c361afc1b280eb2422022c0258da51cd60444286825903c20df472c404b85a2051c03680570a8a389411980c3010e034c92393852daa03141b280eb03aa157c6e98dc70a1a13bc025932b13f5157e0ea808b0222157c12c850d1b290b4602b85450466030c04380d3248e4e14b6a8147018a015c2a2808701a6491c11980c30c0e03ac7cb92111c4a0b443d087d105621f7c7da8ca902d605b46c34ca986ca001442986851ad11f463d085451c4a36340bb8d828f4308cc2a280570186484404380eb01a6491c30380c5028e14249c2861b0d7e0d9404587a10fa205b40bb8ca91b46044412c81e11cae0df61be869c995314240ea8259022236f23e8c50906ca39840ea8259022237240b58f1c8f430ac422c87db0bce1c8487482b722b50b4602b82d102da3c347218d7d1e02075404584a11e790b461b2826d0bce0b440028d631af2354c42942d18a12022c22c8e3f1b6a0754b2e414780ae151404380d3248e08cc06193850c0e3e5c9088e25028e0b443d08dd71aaa37d40b6826d1b3617e40d68def1cd245f415847a180ae151404380d3248e08cc0619385028e0b443038e2504da179c2fc86851ab2383422cc4ef0096128421b82b10fa21162168c5451f2e057c0b09534828f4cac0a38e0f02ee37f20a3c5451f2e4844712921302a6057c0b095651b9a364479d8e65035a357a062c5451f2e031476c8057010e034c923823301864e1430d8ca905aa0b4435f8e251f9a03261a7869c818b32a406280570a8a021c06992470466030c9c2860706ca48440a387a1019235dc737816d04da369c2fc81111cc6354c0a04d778a8a389402b80870466030c15b80d3248e181c6bb816b02da3cca6bbc36504da17e46bb917b10a6363c6a9cd530e9535de0028dcb25d60ac23d0c14700ae151404380d3248e08cc06180c50c0e0d946bb854f094e1e826bbc14700ae151411980c3056e0d947cb92111c4a35dc02b8545010e08cc069924701864e1430d86bf2ba935de17e83091aee38f477d917b02da36ca0a3c5451f2e051c18482fd1c1637b490981611df537b602b8545010e034c923823301864e1430d86bf1f2e37b2705c14705fa0c2402b8545010e034c923823301864e1415b861b0d7e3e5c7058dedabaa37b2705c2fd061203142a28f972422389490981531aee38f46d985bd008e06b478241478a8a3e5c0a38df902be3bda0a3c2fb028e484c0af8f18828f015c2a2808701a6491c11980c3270a186c35f95d51c15032606480c506ca153c0a3874b0fc6129c2454ed99dc63c241818ed89dc70bdc17e8ee2a04f153c3d0c7a1028d3d2604690269b2b3d242778d94a0fb145c245502b878e0ef27cec50709d614e483e80a29e8315cc2a44ef99df6153c77c4f3d886e40aa316c62d0aae153479d462d9e7a153c7a04545a66e08cc3168545278208cc02b807319620a240a5826d01b246d47ce45458c5a4cdc11993c9196256642a2816b27b9151631693c9196208ccacc933727ba05dc2a253ddab963e729e4c62d279140ae0388517205518b6042862d266e) (q (ReplayFast.packedGroup 6 0xf3c05895570b0e04f26bcd1f1277a1f5a6abcaf30b222bba6a2d3331a3f3e045664cd199a22bea395c3cf0e5520465c68c0d17762d2c4088af499cf43c41754cd184ba2a6a63ac5771d1d316e355906e8173041405c401d803a37424dfc01d1fc926de00e8d1e933b00748824997803a43ba4c7c01d237d25f600e8d44880b00742024979803a316a00ac01d0029243600e890c92eb0074b0e496f803a557a4b3c01d29a5256600e91b492ab0074b27426f803a09ba4a6c01d28f1252600e95de928f00749f84943803a562249cc01d2b4924d600e913892570074ab54925803a55ea491c01d28cd245e00e946a92230074a164909803a31d2231c01d08c5241600e92c091fb007486b48ef803a48e246ac01d2429233e00e9188918700747d140e9803a03a201dc01d007522c60ff908a911f07fc97c48679a9a54b2430c40b05420c7c95a481187aa1ab41a493651f661c34afc8129030a0cb40fd848f15291f76332937e828f051c939472b8cca02c417847278e1e24943434147828e207a02dc0bb2562016c2a346838b1215dca0145859022150a2adc3c9032e0f02200c839293d082e32785fe840b0f248ea4075865e1042039d08b2972527a016c10b2099007603a801d073601d4039802c83831bec110842c82ff3c8c75c860d1e65033e37d83cd206d01d60679377019e223c06786ab005a007403a9067072a04a40e088cf19a223f206fce9d1a560a4c76640cf819e00b206ec27b0e5502f610580bd0409033e00e86fb0442438a039c58300e501d62bb8073803a01d40398221030101e6335949e80ef198c7c4406989d247a2015c3d52b6e3db200ec02b003a01a406e807904da05fc1cc80df019e01dc03983410c92335a1c9c3cf05d5038635488c280f3038403c80730af611bc264417f81c2037435f817f0c824bda0bfc06901ba05fc1cc8727072626dc197870d0d56263a1c9c727065e01a406e817f07321c9c1c988ef04ae102c45a87c487271c9c0bf95ad2a4623520bfc727065e01dc06e86bf00f201d41e995f70d3618f4334806907320e4c477817f11a90e4e03b80dd00f201d41e995f70056007403480e10fba190413680df019e0d041a7834507321c9c01685810726095c1ae8e811bbe3a0c3d1854f10b241944cb439387b6248a0bfc6ab15b5038603480dd07320704393807900ee01d446780e104ae259c0bf86bf0bba18f4334886107a657dc1a783db122d05fe03480dd07324ddc46780e10c9e070412b8967049e22c433182470e4e01dc03a807321a254249a5869b0d2e25bc1c986a92835038603480dd119e0e649bb81c1003a00ac0bf840112de4ee4354884f10aa1e6c413835d20b21a441a289170ab6099c2c2861101c2184a2c2c67712e903860e0896f26ee038403a860d10ce21841e9902b12b2439c2ab8e1a8ab7038406f807900ee01cc74d8e770c1a1a0c2c2440183821afc97b95ad12cd05fe393806901ba233c1cc93770382193c19786bf02fe0d743d188592a5e1b1a0bfc07700ea0d14346931c81bb03740e0817f12f223f406f80cf00ee01cc200855b0682335a2adc1c111fa233c1a38727003a00ac123826d2762156c3cc896f0f4a553a200c8cf03821c9c00e802b12b21004123826d2762156c3cf896f0efe0cbc7b0440180d21b5c0e0872701be033c03c807700ea0d04197890504ae259c2ad840112dd241603b80751bbe447c1b38e70918719ac56d462d8c5a3822266c57b0999037606e8069073a544c0164893868e489a06ec89300d2059c06e80cf20ce0892449c07500e615ec09a817b042e00b23ebc3cf016219941794731879e198c9ae440184f63784754854f1d5505fe8dc806982fe01a406e80cf00ea01cc2bd8731030204d4112417f8e4e100434f806900ee01d40398581030207ec10b817f0fae0e241e98feb1126103449c897c8faf05fc46a807300ea01a42c081810e6207ec0948727274224120bfc7d700e601d40348581030207ec393840100ee05fc461838907a647223ebc4010d5601cc03a80690b0206040fd8731025201dc3eb83890d5601e403984c9089a11bc9b286c70d220d1c42792c912111f5e39383d32bb51006034840100ea01cc2bd8731030204a40fd8997080223bc393817f299224443eb892a910f076410148678c1a33ca408c5c322e11f5e03b807507124cd41e9904b137d05fe39380df01ba0d941ef84030fad01a6393817f08024ddc43380691aae070403c807500e6060409a8563203a25642c981ff102237642ab8e4a90cf01d40398577030105fe0bf844d2a820374067888682ff1c9c2009377038201dc03a817f07120f4c49a81fb1286259c4ac894700d241d4433494783f6419c09488cf081a1f143cd825706c5250e393840102fe24d40fd807500ee0e241e993770d3e07044ac89430e62158c8d5494383f607043938169026a50ec80e8955081a24e6b1387c4926b01d40398d57030215dc29f813500d239240ff901c82ff05fc0e0893512ce24e40b4857700d2151c23a853112a924e62009377038223f435685630d8a213c3cd8d57025249f44674935838223f4200937702fe158c46786ad0d8a24c6427890b8f361e761a3825706b905fe0e088fd0e4e01d4039890b07a605fc0c088cf025207ec3ce490b8382256439383df0faf01d43eb8dfb0a9e) (ReplayFast.packedGroup 6 0xc344374e298aee38a210cc3cb04313e163578f849ccf03f4733521581fa4852424c0f5109144d69388e10804f00dc0134ff98bbe3fe26aac3b51aa9262e1bf913492fb1a8c4c542818d620a021a9c6a1108507761a9897c830f07740c3428f86ae0a3a923c0fb2d5d00a60ec8028a2330c1488c52398dce586a913c1f92721399e2848e66a42b07649af422f860208ba452d469114925d6b178974929b51a44a652138d6a475a531c8190d3e509c2ea92c514d2298c22686ab13152d4e5a9859116b900ae0158baca3d31caca059454a3ab0f5453e4d838d96213c3cd88190baa360c9624a3d93ee28d4a0a8a3ca3933e9c27d51bf815e018c2814e8fabce138c072889b1d1d46e68328dcb10a9272e4e5859314d546d65ab859116c9092e336883910e2092c34351aba84a43bc2ca8c22a33f1a7c421906f10361a2c35586ad0bd22d7a8c5c135091d4626aae8830a2fb28c42ca8c16a2e7290c2ca8c28a2d70f9c4184e6f81a239ba8adc6e70dd20baa1a1c2dd068544f64bc869ca273134c8e0510596ca164c4f950f196ae16544f949f1a0b24ec45974199878e00dc010894d122e0aac0cc80e893df27bc2c9859516a927be4f7859113e143bea128a3c948329042ca8c26a1d30f3cac3438f871e0baa873c24f15210aa636182a8a1c716545fa50d7a8a23edc8e050d1abce150a865cba50b222e5a85fc16f2b9141d60c2809b22f1413610e945ea06f2b942c88ae0a03b17cc34e4ff988ce58a2786d2531e19088e4a48223079610ba7f2c05d00c2073a7e6c5dd25ea10fca224efb88d23bea7d9c5911ff243527d5c99d0a8d3e8e37d8f869f030d3c8fe4f6d9f6e4ada4c7c663131d3d862bd85409eb7039c24e4f3d81a64602786c289061a0baa265c4cb0c013c06234896e9df7177423d896e9dc726748334ed995ae0f6c5724ed188de513251dced1147616546104ed1a5361644515438fa74e0bba1c0c69b0d2e0e3c1c0838c9d9b17844ce438187025662755c0d501ca089205dc0bb021938462bd85431c22150274ec4411339386e70d89e49d3711844954e99879a4f6a747c58b0a3a579a73bc151071139be10683cd03221d7405b91789cd705e40be85470af6592a731d417180d398643d93e28a8b11242c9837c899715142654e5f815e140a72cc5430a8211944ce4e498bca392272bc5a903e6163a724c5e3133a150a721c2eb05fe0bba71fd3230a8538f60fc80e89c53085c72f4e1ba33e45c270cc471236d0e8e1f783a29c2311844ce486f8d7e0c3c188886e9c1f15cc74c85731c1a4dbc09c892a9c1b4dbc2a3847108d61184013803a9c170f4c4f24e09a70204c401d4e05829600ea6feca0b0b2a2ed247dc9ed0b2a2d121fac59315e50aa61548e0520ca213c40c82711bfa2a641f5d42715990aa647d9065109a3dcc42a870f109e09c440c82b71c0a204415483c5080e1a7c1cf83f5102a0fac3328dcb144a164c7c68c0687d70fac4b3cbf50b2a28921f5c6a70cda541491592730eea20c4a9386870a1608ac1f580ff09ce254c6f248fba0ca213c13888191c0a204415483c50d3e205447d8dfd11fe199405889669bfb1a9c336922b24e6549c0288ec691ff301c2c88bf491f70f1410e86fb123623a6ad688e887eb0e7c47d88ff1bfa1a1c3d58cf305f603fc1fa4e05855241945a5884d1ee638145108c0b2516524c2c98599217a300a702c84d1ee6215438786a718164a2c336883129261a1c1e985af063e00f460142a99c0a0aa4832884f0f3638245058adf24fa31cc094859320ce2ee2704d06510b21f3442687a51ee61ab41ef883108162b34b02829128fd0aa61548e051022065c1e486ad20ca213c1388e091c160f4ca6083c109a60a848c58bbe9c1741944268f7310622efa704c84d1ee638ac2cc91b29c0f49f456642a99c0a20445dd83df2366166415445858b0a46ca702c811169638144f68ac120ca4a2ca1388550b2a29945a283c71bfa19943938b4e9c0b20448d9859919e637f63368b4e9beb57d45784ded879e334605881ca902320446068b5117261a846688a271bae217c2c98c0921062d445e08dd70f320d346b281af06be2bea6ebc3e71ee6410c7f085991f5535f637d8c7499a3204457d8b93181a1a845a886b3026a56ec8d48547180230242268cab0b2220246eb8bf719a235f42c44dd789a64af46094d659aca45243d64da584421f92408c8111bae37d46eb8ac11b4a4d3c6e68d9a9baf2c9c56986ad068e36949b28d951b9b04a483348119022375c6f68dcd1beb0f9c8329367109e16643d793af20a937b61e68b4b15ea0f9c7d9934f030a04a410a81c89baf2e34ad68ad29b932e2c2c88b869023371c4089065109e1ebc6eb8dc920c206148e293669b93419442787af15823724a13934f0b6a07ec5328129030a123a6ebd065109a1e946e38b2715a62de435693331ba751fc148870c807b1bec10e803c9ba31bec9484dcdabea2b026e5c66d0e4d37265a891c91669371ea508b3529420f9c5bc4dbd85de3ea417f4db58d4249a26d9c59320dd369e40b882129b1369685f906e9b47282c2c98bb89b3727b42c98b489b2b27f42c98b8a9b1f0a8c8c54bef8a2200ea50fca1f0b2a164c5f74d8d976a14c45dc4a1f943e164450d4d878d0a344a6c2d3b124fa091c0948d789b0711349b18e109afb))) (q (ReplayFast.packedGroup 6 0x322695c9272800b010401f800497bb03d41044b97a60a34ca59dcb3b26492d4e68884a91e4d2cf6297853516a92cee6ee935a966f332c6608cc6957f11ec8db4aa39bfa2a8c2ca8a0f23ae2852558c53524263052551cbc3176a475c5e44a8b972e16545014a85903209c496294b12a4d29b68f484410b1d298e2cb87cf09a923ee904897912dd23a63eb872b061642a20ccc7d7256a4ce409e82352b522432015c8e911f600ac0cc83d913ee4a2c2ca925116b127aead5915320b923a6015819916de23a447dc19900560f645b489f70c4b164c94543d9ab76066401583d916b22da4a618535169d0f6601581990a622da2109c5d126250666109802b03324494361857728764a2c9389067026e04bc4ac854108d200ec747892328ae11bc36086250d4e23ec1ec86c710aa1c3c297866d293e299a312d5c304c60ab43128244842727ac0158b5f0d561b1c427879b15920664833812906c64a544f5802b0332084c53186c7109e1e6c564906702524e242bb854108ca04dc4268f732a7a25d2531d5bb21e127c63328dca93d70664832884f10324b144ebc44d2a810f6659b859513d5084e01581990aee41bc355919f15890666109819907b2272e2b1943a87b3084c9458199005611d412d836b048e272c1ec8ac69397164c4eb83d999e250721b5d63b23a63254097813712b1096e09a91d284274a2c0cc802b06d6084c01586cb109e213442889cb28be068409a89f10f5e1e6c5318ac914da2cbc9c483ad04b60a8c0899123025a0f645424a639032323c96249f1967a298c55f4213a5160664015821306d7158c1b589f1220a4db456349f18ad60dac9b88d9a86d7530c7b34213a5220dac36588590f9a213c3cd81350d4e35e41098247159238e44f8436b8d96213c138881916762cf42c985d519124b1495889ea833300ac0cc928b13de3b441b588b196aa0fae2978b4886d716441a9c53516890666015928b13de04d45a986ab0a86151c2b1844d280e46d2015c199159a0d1c35693650252419c015819906d62b3435686c7109e1e6c42687a51ba650cc545402b83320dac56686ad068e4d94094802b28be31cc8e991aa80571ab40cc8acd068e4d94094906703320dac1f58acd06a60d1c356936502521b1c42c87cd0056517c5518a43156e22c46244aa3a84e2ac48c7942086a71ab4363884f0f3621343d28dd2805706641b58acd07d600aca2f83528057581435686c710b21f3442787af0f3600ac558929b15450fae0cc8be303320dac1f58a8a920f025c049926486d7241c0cc8acd06d60d1c3568a3da4864d921b5c19917ba241c51e86ad159a0d1c9b28129231e40948338acd068e1ab4363884f0f5e4d94361836b102230dc6a4853517510dae3568acd068e4d9463981292a0e06bc1b595f8a04b1ab4363884f0f361e745214a3d959a2f8c498c6ad12621b1a483c9070d5a1b1c427879b03322b34516cdcd24f9241e0cc8acd0d5a1b1c427879b24fa04a45168907147a50a46114a3da04a066435686c717ba21347b98a3d206316546394a2d97ba06641a9c6ad0d8e21448188a2d184630a42c98352a06331cc2ca90eea04b2f740cc86ad142e2f2c2ca906e97bb06643568bdd0d8e213c42c879b0f9a40946c28acca04b56ec81283dd8d860f72812c6ad17ba1b1c4268f73033240944d2852f05514096611941518352f760cc90252b762f72812c1990a622f2c0cc94c30a6a2efa685c2472c09084e363884f04e2206468540a78426029a685c5d524564ac493945818b2241ba0ccc1990d5a1b1c4268f73294d11b63308581267611b481285031d9240c42644cef8d86193a32acd0b1a26195467751bb9c4a45841794d838c9e570a1eec6630dfa3e221b5c3d30a2225d209fc3dd027e0daa1fac3f513b506668dd8d8303321ab4363884f0d3e1e6c83392c30252589c93e89d8a58715dc833943b025249f457051bba376360a3bcc5d50ef146ee2bb8dcd0d5a1b1c427879b26c63da68dd922a9b074b0c0cc8d831ed22b9429a8ade9ed31ab47b486c5109e1e6c34f927d0252474c50888149b0706649618f690552360c29a8ae49b07360c5ec92f514254dde1e98974a58706649b886ad142241ba892d1250dd231d20ccd5bb03314b061f39000a24b085c09a8577120e07242a4920108f65194ade4a85a24a1cda231c463063906660cc89a51ed106664d28199026a2a145dc91d30a5e2f12542c13523a614d454251e9ab1a162a542cbb72b8a2ed20ccc6ad0d8a213c138879b103226940cc8bb917b217549629273258611341238bc523d22a120ccc6ad134a066429a92c0833306645e395c517a1066635686c510a20662960c6c5109e09c4361881117764b04a96536d8a861504094844d22c5467e8cf93d320254d8e93e8ae6a3ab0cbc8444dd39ba650cc8ea535f8cc24cde2339592a5231b2c428869f252251bc88285d504ae32226e9c6ad1ba64ec299ac32b150500b63eb802d0e554cae178936d05e54c9e2dd92f8a64704e40988958a63b0a5477452f7a67224e409e52f58b2651ba978c25704a629424e5c69f102a44144e59427252100ae9d9802a950b2b949d98a84a5d74fb440a52c989d24ada960d4f70baa501c958c247089a47a294dc59118e54a464eb8ec3158d066634f8d83206e210a017c02f033149a6351962690df) (q (ReplayFast.packedGroup 6 0x9c44268f7310aa209ca3784131546082c211cf6d1bcd082e4268f73109e09c451590d72002547c10582a107a60cb41a7902b1541104e5e58c2d06a719bc1978ada866f1b2c4278271272251ba121cc371cc5082e42c87cd109e1ebc3cd8b9913d62c0a05fc19d14d902b64d0803386a6158c11e86c3006602fc1e6820b0cc64dd4209847b08d2090c04982cd125600d405640bf806608f4361820b0cc60f2c19b937523022bac12196570c9e0fbca848395017d0e9686885430a821104747420b86a6082c2b18033216a43342a084690e89082e01986fb06a6158c11e925b219a171c2e789b70832108c1c481510a8500ce1a98563047a082c1d28413006604d410a8d9f091d0e961a98563047a0ad61ca8135042a3a6499e8182841708f4361820b0cc60f2c17582f3056a4d2c04b85dd14d64d1a105c23d06a600cc361820b0749299e9c4869c874b158c2a08d9f14d9082e1ca834f240e082a1a9ca67047a1b0c1d28352815b02b401d95090aaa193a121c663066a0bc4575864f04850e96331937508d211ec209802724e202b44b783a486a7299c8418353219a39bc594c1352b6a1d12575c66307960bc404b83818bba0c7435f91210701299e1a99083063e1b0c6ee946e8e8b16a4990438188d22baa1a9ca67079a1b0c1a9838126ea1b9c3a24381847a0e045338135253a3bea575c9250d39299e11e83810bba299c33183cb05e60c749428a6b80be3c02533d0830d864e0ca378ddd0d4e0cac297936c8aab0d44575438186a6299c361823d0c9e155437393750bfe0e0434d869708f604d40a5929d2075155653383cd06a61d1215ac66307960bac15a8663079615541794a67a1061b0c33c83530c9e51bc8d5866d1e7115562aa8697074b193ca84420b878a0fbca0783a50d2e082a15ac64f26ea570c15a4381870217fa2aac6630aaa0f14ad7834f2076017c9ba494d872a37421a9c395047b08f41a9894d224a49dc296846f167a3522209c663079a104a4a6c23d06a64e844a68ed128be3d9ca0986cb28de29b442781850f5e299c59485911659299e535859116b20eb45334a6b96d20eb45354c738b224a2a4a6cac3158e571456244139f12590c296846908f6273c15682eb082625324e7c923125600ec29f90e88a5b0c741ecd3230a8d08f64e786ad047a158c296423da4e20d4c55f802712b24e841ec83cd139e1ab436186c5109a08f4331831d2a1211bc2348a6d0c9e00ec0cb909f0a62375c639509f8d5a07ac92582eb063e427c5ca92c11845427e56d852f14ef19b4603423da13e517c11e8a770a6229e2056c6630bc2256405690a098e72e6c5ca93130a6a2e649058b86939f0d4c1ec8acd18e64a344e78aff26262c0c29a856f15dd273e1a983d918e64a3456693bd0ade14c44e753c788de0faa639c6ad27422b34639906f0b224f06b158a58a74344941a9528d959a40c61e686fb043a246a639d62b14a92d5637d82211235273e9898b1486a726841a943eb8c82521a1a9d3a706a60fac7b3452d8d8e213c3cd93f687d71ab4363884f0f360d4c2b193f718e50d4e9d383eb0a5a0d4c5aa452da74e31cc2968535206114b61f586cb109a3dcc4278271139e198c01583cb0d864dd423d8f5f05424e9c86b8c2287d74e9c946852d07d54a3663993a70a5e40c650f943098e751dc639452d8a5a4e0a639d3a7153b4ef457f49cfa74e273c54e856b1a9215ac50f8c72953b4e9c4e793a111621ab4363884f0f3650cc54e49cfa74e273c818509f8d5a4a34a195031a74e4eba54eca9d0ad6287c6398a64953b274453590311539273e365884f0f36427c9e089cf28dd4f064e88a6b153a1654a1853a1a7424ef6297947715e5273e4f786ad139d427e127943313de427a9d7d3ed28dd4ea67488d0d052e3bc29d3d08300554e8657f856b15dd4e462ca852f12ce4e369648a22a71356146fe5385a70a15aca3a5385961215a45795383943e51ba9b6c9cf153913ce2ca84f284ff494c13f8ce6a6d70ab47af4f3d865e038215ad0a11e7a0ad210bc6ed039e085c37e5363ab823a2a4ffd61513fd40ee4ac869c99c7025c04980cd01b258b2153d03b054d0b3e167803c8cf719ec9b58ce2a6730cbc99c4da79b4e49ca9add31317510d0e02e8342a6730cac54653258d3e20f2989d309278e531a97ad2f516c61ad45ba52f58d6e1ae462149cfa5ea50242c889cea60b0cac56d52c381ca067a95cca4b0b26314295ac9d50b262aca958ca450b26312a94dd53916094a465248595185d430e35090c28387070c2e75265901e217a904c68b1e9546deb2896668807500c86841f1a3260ef420183bd03e20f0a8dad571194d467e0739382a2a7313482d8c409657174c30889bd0bd518be31783e716562df27afd61305d5331e7af8cc6a1df313c2cd8c42a04b1bdc36e4f4d9a3212a479d4f4b8d424e3276bc52f178d39de628859b188937fe73b84289bfb528c2c54427884e45e26eed1ab2a3e28fa6e9c4a11e990b4616892a89b973d5c2548d329a93323c5a24d2d861a4b7a690c09d0591332e66584ad09623482665cf4b095e34b2663cbf70a623022660c2531921323e2988b488cab195466e48c78df2231a32ac4a91d690af67398d6f057a3a82168c2d1052a1952168ced705a23bda1b3cf151bfe0d9c75d46238c46111a165c2cb28c1) (ReplayFast.packedGroup 6 0x347a4fbd05d11da16d24f8d3b1159925f613482b2926335cc3068d928f4b3cfc3068ec0850300ac83287a50cb60f2c42a89f1050122a615580e88f4b4194427879b159a1e94454879d0c4a2da2454c65b07960a0444ec6651f191e964fb89311599196e832884d1ee6213c13888190d4e1e941cf865b113a17549399505296620c4a6b80ff03ca08ac2858de525c622a244ec65b20ca213c3cd8acd0f3a29c23d2d065109a3dcc42786a70cb61e942ea922b089a22748b5897d14992276832884f10324b8c52747a594fa375c538465ba0ca213c40c9427159a175493986a70cda196a2d0c0ff1f210a061408231048e4cca140c28115861ab411882470d8e213c40c8333a4e62b32140c231048e0ad42ca8231048e419442788190bde114c22693332bc2276c94193ec846308f444e823127e64a2a118c89d047a0ccc9458281182e0acc5e38b0112fe28a4832884f109a32041388f73151608c46144281913a08f41598333178e2c045ab8281182d0cce44e823d06664fcc62d823d113a0acc19993f30b4228c4639888f186516865e88f7517b10cce44e823d14062cf49458595112e28c452190650f4a213c426839f04e23dcc118ca410b3216842cf858909a652cc33690d706660cb432c82311bc9290693893d5148232ae9b78a13a72a3b8a140c34707be419c094915124fa0a043cc4a03856608f444e898514251e964268f73109e1ebc4f08a032b5645247f742819ee61e941404c81909e21643cd87af0f9a27aa616c6710c252bf69b79134913b56b444e8c2d27da2bf457f4c738d3e0bb257ecf7515f930b6ad686a7159a275c9154b979b9a4d3a523c253058d227659e889d069e4a2c2ca84ed038a32ac52390650d7e213c76a869c913b31cc5cb928b284e4ccc2ca824d190230b444e8cab8d4e48aa44ec89d0d4e3f4c1ed9205146a4d9c3d5870d03b2167c1819202990330dc4ff4c73a5164fb461bc577074930b62268cf1269d2e5e15995ad13b2165483786ab15c52d663378d4a967b0acc0154b2984be03ec4004aeb909e09c49724ab186563302551cc81230213222f2cb030b2a278a2aac5e50aa92a7e08f931694d71ac46554223819a088a508d2711c19267e0ed8f488c37059430d4881823a22023c5c32b19210ace159823d20ca213c40c878b210629ac4cf8a9f18e6284254fd065109e2064afa92e31751267e832884d1ee61a9c4cf8c73185251442d7906e933f41944268f73109e1e6c353899f183e31245d288310a5e24f482e8d311806311c0948e0c94d71e2c10a813522e128ee2988c288f17420c3c586a7047a4fcc8374a11abea095c9398b9a859f1bec96e83ef059e47ca2ebc395074516069cb85a885671604832884f103209c41598acd258a49cc02885d715fe19b429a87739d8e549a2ebd065109e206496282710baa175a159c2b30e8b0f2c5aa8acc8baf19b49724581856608f458085810bae14c458945d787961bec10e891b1599160611e8b01130a278215ad20920dd0ace3a295ad0b02419442a877f109e2064353874506ca08f41598a11056a094c9498cbf1f06175c2ec832b290619d4846829f04fa12bc02293190ee50ad651d9065109e20643538253197e54347c185d1056a29aa51dd0651476213a535c6c315ee194435f832b2906417c8464a118e8a0acc832884f1032275c94942b3a0ca214434f8a55056649bc52c42b58af60ad2159cd7d056526de34688390f365122495ce6123e51d162c0823d0e8a26dc11e9065109e1e6c3c786a71afa2844127958120de24ac8654a11960231cc58949b7847a16043a29065109e1e6c3c786a720de4fac1279581151624ae8f982a129011d1654f8745136e2a7c2b98fd112551d1654f852f1529160611e90830e8a1a7c832884f10322844a139293089a160457f960b13ba5134a3b45818d4e1d14832884f10324a4c22694272a1a1604579944d14774fb4af04a11847a420c3a28a112b5a2952508c23d21061d14353858106fa4ccc52c4745a0ca213c3cd8a110e8a2a7a508d065109e1e6c353858106fa2c4c9d88b64936f31cc5564967a4fe4cc2495c98513a522ce19582c88f174a2cad693ec8e8b2c04a198b568a5b05ac2a442b3ab5a4a2c4e4859514a908f605693c7015a08f41598563091f49c477d854085670acc24785470a82504c74795e702da15dc0b79383088a2cea247c23d015a0de62ee847b08d20cfe938896e856708f4056820b869e481a056c0ad1da2082a056c6c3015a082c29686fd00ee49c4361852d015a082c11e848f026a56d433c8027157e47a401d8959124a064434e8b2901ce0354159833f048a193c0438379172e3a5414b8ef4891f123ca2f452dab76082a247c01f0a5a11ec2348d83139d09fe13f8f0c882703cc7ce43378d3a3b342a1420b8416158c2098f770d4e1b1c42a88270486123c9458337143d104e8d1820b015a1a9c3638855104e158c247841320de2a8c9388541074a38fc23480bf0076089c1cf86c7109a3dcc42a870f109e09c441894510cda435ca5983d307c20f8ca4f91af211e0ccc4ba850b0f1622cc399448f8d4e1b1c42782710d3e123cb13906f0a5e4e32247d28b12ce16542b48a348827306c2b48bf4841702b436186cb109e082c52f8a11065e377219bcab11475082e8d18337047a1a9c05686cb109e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xae45488663072509de13b9063171109de1cf803321622ff42e98bff0cee095c2f58da719122cac40b881f05421c1440787810fb61f8ca63861320721c745a3827904ee47cc8478bb70652183c852829e806713c45fd8af1131a46245c48f79176e2bc42788bfb12b6095c37c8957006619a46a68bff17da13a4644518995e213c45fd906384ae0d24a668bfe9ef313c45fd8f7917122bc4817c25725253de67bc8b4709e22fec019866915e24d647e1c90b10e13de67bc83d3006619a403a4f79869e13c45fd8957006619a48158bff054237d63ba89b784e2257641c94e692b713c46fa495795222bc42788bfb006619a4473867b907252d2200c8e7080113c64ae863f1802487c019866909e2257431f8c0115e226dc5488663268a48d431086bf06ca1774303895b12ae1a1c18f832f064a0cc45db83cb1ef233cc0f2850b0e6640bc218902907da122c82c82470cf646ec18e49b7a60a26dca5a4f7f97123bee19590fc92bb17747bf8a910cc617f4278895d1df53dfe2788af10d461afc01986690656093ca418c011a8e2edc7eb8b89069e569c5f6878b143a0f247e1922523f63dfa7e1c5911f922fe2278c0330cd2256c4ab8b471f862a441958af10d46093ca19879f0f321e8c3c98f7305921acc37986f10dca0fa40f2850b09e216bc0798f909f872d1c7e1863f18024c24427879b20c6091c9d88af0a0c73f0c31f920318013f0e3318b470bba00cca8485fd2b86091c578960518021aeca468fcc9e1f09d41f38fc29a17095ca4087910436206ca24869111d5111e19793e08067111c5db8bff15e23c3c1958a9120c62d1c01994d117f500ce5a3918918022bc46858d510065462633185dd0df21aec981863f253a322c36c86351b56039c8c15063976e2bc4351866d20c62fec6a3866318024194679884f102a16bc7de8bf8a0c7095c9718da7103e0a843d191f320b22e22787c447176e2ffc5788f0f0cda52cc3438c011072351c40c92e317f53c3e5ff8af11e1e19b4a598687180220e435d881925c62fec2ee90629e1f2d1c2238bb715e209cc792834717fe19b4a598f0f0d0e30041e983e7107220ec5c488190f361df496692e328660a6434d8bfb1522091c94e4f0f8d6646241b4444797fe0cbca598c010d7619b41978af1080e1a1c41c8837108220647b987cd25c64d648448bfb168e2e24981863f069e111c8608f0ea1fb093cadf90fd2b014cae1ef94e9294d44eea95913a9beb30045fd82a906ca419442a870f1bea4c8e3368bfe9beb256c4ab87ab19e61a1c0f2850b01fe0bec1978733086237d41f64e178a96155c70b532189520012543c32f150d4c6635086a315e92a1e1958a86a62f041c7ca52f18f9a1e8c3da89eaa5db2f041ed8b92a5cb573456f426584ca098c01d4529822214a2002c00500fd3c1e2cd8ee09d973c1c69382951d954b069788ae7049e2a1a94fc6e90dce0cec84088fd05e14a7631f9508998356bc6604d839b064ba2949c32f1fad45b633587269c1319848b64501816214048e9960f1c114a3637d9100a4ff091c93c4cd38d46334a937c25d069248a292dc1352b3d4966a6395ef24f90b9e173886aa46b187c91a5257848e482664a823ca407354411e445d89da1172435c50709ce21aa316c2550fb2155c28a9653089d13fe27f862c85bf0b7c19d51eb894e345a8ebc32f2669430607390c0a35f3c9465e82e8a30b47ac97650258d7a409284ed1171e4502b6056860588ea1812735d25706c52cf6292909c8db7025c64e89c68aab18fc36d414b855a1552053c64f2b862cf433195d3007604bc0a58215014e39aa8a2c5791fcd3c362a08469133905e68a28178967b193cae183cb0cc609949ba85ff1e1a017c34b8b3d26554286331802304ca02bc850516b8cc6099423d9374a2a3198c2f082630c05347e7d48d1ea29315dc77184690a8144d609a84752b3d43a689590cb9d92162227dcec91ffe13ea7fccff90bc2556284fc5db24a9423635893d519da475a7fccff9133a474a83ac36b0479417e2cc882aa07f4fa4a1b50158cde3e722a8c6450aa1400622691849f3b4964a5a43378a8238fc2348925066d3e0e2f883d89eef1664ad44f6f88ce11e44924f6d8c923a1a7a4c33b0ca23a1a42bc6a110ad3cfe2ea866d10553c0637b8f6e9dab095c1298a529d9b19b46d34ec784ae52f2760c25714b93a7612b8acc9d3715f472485410a8646a49b793e51d3a579a737c6bd075e0e22731c79f0f321e4c82182c920ea16d2730c66d1825383637386eb08653816a9886f49ad304e46b485469bcf313c2c88c2e9bbb2edca298bbe8f6f19b43db86f299d333a49a14dd18d4235ca6c9d4df18250e8e1a783ef2c120e8a542ca85104535ce35a866f1ae5360e81f93429ae7166c8644d1fa4963d7a664cc1d090630ba5f7cbef19924e54678d36f133933265f7851119830d3c47d4cbf8cda2b32640c09701260bba1c6c6bf124a566c1c682831c09140e712850298e70ab49a440a7826a029a619c66d15092fbe869936f133a2fba5b4d2712c2e03a259ec3ef19912c0674d854094e321c4527c79b0f5e27da526c65b005529063368831150a21c2501d0150859196e1408a032c3e196a501ca030ac60acc12382810d4e1b1c4278819283217ba501c2b3048e4ccc5014a2980724a7a501c2b3048e) (ReplayFast.packedGroup 6 0x1b620e0c0832189069e1fc81a7176211b41e3830b1ef6070437e925106150fe6185846d0cca07045f48c5507f22dd41ef86b3148231621fcc5e10f6211b469f81a717620d3c1858665078e07045f4902b07ee0fe41e98b692a6202ac9cf944a8bc3069c5d8846d078e0c2c7bd81c10df90c2e5ff8c5906164a4442f88211ee6069c5d881c117d2529c5ba834f0cda11b4a9888310de20f4c2cc902b0b120a8489c4553aa6638fc4ba446d861629242368abb03822fa41968b230aa63154a9494ff0f221f1c9e14553861629242368593189e4944948446d83822fa41858a4915760ca42a9908b03fe313c2bb8b23049e1a8c4e18c91185e39645fc85e12ab211b4327455396461a8c176430b834e2ec42a9945f0382154c18587d78dfa5902185c30b0aa7154c59147b1854231540e08be918b234fc6fa45538aa60f4c0d38bb103822fa44f283df16e9154e0d38bb10b0a46cca608c430252166426986b118b234fc702882b10e21a4498043a9875204a482e87990f36410c3e2886122450ea605883cf23e207340fd85528573490c82e41a7964607045f483db034e41648228799030a3dcc3eb41a783822fa41ed81a722461ed46088c4f0f62086c6e6905c834f0ea415c81a715750ea60e08be907b6102c3e68c74834f07045f483db034e0f3c44183a90f9a1ed4acb81fb13ed0ea60e08be907b621e469f83a898eb21e40e08be907b6102c3e287af0b6a06140e08be907b61f5a608c1c117d221e44318c42910707045f483db16461e647b990430b6a06143ebd1c51c09069e0e08be907b62c8c3518a4925e221e43eb905d29921e6482185b5034e1b923ebc1291c0a419c877450187b602c428087c50f361ebc82e93530b691406acb908903f60c7c66887d7030a424a1d4d5310de5070659181c111050c2e6178531189d07060e0850117620ea41e58c75031e08341858c4f19a2304263ad5bb0a022ec4600c1971bf92fee26994c0838314045d883a903822dd41e983f107e61acc6008c550cc6316469f8bfb14923e8c6278c750542453c269813d182131d62808bb10752198c4e1953f01d231d428e91b298eb1404a608bb097f707045ba86b316461a8c1d483cb17f63fea600c1c116ea1acc1e98b2318b220c4438899190324b8a280c3a918022ffc33183cb0a0229245fd81c113222dd2280cb2303822dd435183a91802198c4e189911f4614046f34c0198aa31640e08b751a7e1acc1f386f310e21ebc138952709a6163c0c285b516452ac63508ab0875334fc55d90830752292462785931f3a2ffe3518b2297f331549c78c58916750cc127879f0f2622ca4c8c6b307ce34fc7fd43a99afa2aec0e08b7518b2517c5d88d3f067b1acc78741c197fe1bec0e08bb117f22c8c1a486a3042a0cf44c883d318022aec8c58185208a0ea412387b50fae379c3724c018692093ca24832b1cc50cf659181c117620c7c19e8335157643f462c433d97fe1bec5fc8e99020a0044839833d134a1cac6634bff97f22ffc6278c01298630462988c2e9803313c29a8c1097ff31d45fc4bfd849e52025fdc5931f1a313a5fccb23110731643368a490d4654c48418c4f21de164c86441c1872a47cc1f783c524a60e240e08c4f17f20b2c441815302a2055cabb8d3f0cf216f472a4883a3e6494c5fc93ab110634fc33c80111b16370c72a8197035a2922441d1f324a60fbc441838897f30fbc1c484291bfe220e0ae8542861700f410e86fb079a1d740e5810517f22ec45fd83c1016e0c2c4414bfb807a08741e681cb05c63e8a5fccb23043a0f340e4812920ba1e7c3c9803d039604143ae831f0df62fe41718f8697f3026c55d80b705924404a948c5497db03d48874bb79e9a12c48f544ff89fe35da5c4d22f1e56104c6c44b47811e450a595cdd31ead2a46548929704ae2982578d0b524912a4694b8ab8943b1aeca27495b8dca4f448374957992a091caa848ed8d76192a1d1c6bd0df20e5c1d18fe6913f166c01945558d7615521b4c6b306d255747f0460f8bba18fc35d94451b56039c18d8495260513c644f8862882f19bc608403380662bc21c9c247056509de195827b2be250ca019c2770c1e13c4548803317fe517c7bf403387262edc10e8a91079a00cc5fe866f17fe176c20b8b89279e2d1c8b8812924b1105e1a4841711da49b2307c0330c1e2ff213bca1d00662ff433790b104ee2fec35184f115224c141278f9d0f1630042c98bed17f2203e23a8d3c89e300cc5fe8393176e13c437c860f980224f45ff44f187262edc1e58277250e2fea20bc2a3259e41721c9c03317fa19bc0198bfd07260f4c7624393882e3f645a38393171213c4600834f17fe00cc5fe90b104ee2fec351860f10ea211c3788599101e20e41389085256d203ea4f8a910b5e198c1e3935d17f1183e0198bfd10521c3ca39949f054240ac54844f1869e00cc5fe90650f5621541e9870f293e2a4481582a124462ffa20bc32f082e0e4c5c4827717f61a8c1278a910cc60f1c5ff803317fa176c8589473244620cc4148c0124aa1f3443a840f0de24d742d88bf8882f0e4c5c48033216209dc5fd82a1082e512c1e983df168e0d3c81590e6882f0a84123831f05722a443318416872700cc858827717f60d241ed9323267e1bcc123887110f21ebc3e692f12ac6422450e82a1063e)) (q (ReplayFast.packedGroup 6 0x13bc25d43b38316130c0848ea301463ad43428ebf07663af225dc1071c66142462780eb15f216ac29c87f50e422c8a0c5c0f101463ad401480d5021a2034719410d9ade337401f8509189e03ac0fd8629021a1c8c3a887690fd61fdc18f90a50e2a062c29c8f4707af13ac18bce210403161c75b418b8116142403880eb18c616ec17b84eb1d6e161c71081a503a608040c587e707ae3e2a17bc0eb0142433c62c40f18146313c075810119ba02ac75980f100fe01045b440f18e2a00a4051810301563acc71981051d463ad42848071189e1a1475f8ebd0982030c7588617225d030e1e98409248e10a449940ab820a3a8c0808cdd1d6a142407580d501a6375430386850cfa3afa051c0d50052028c75e40a58b562be2051c4bb0c4644aa014c0d51d7600a42d98eb901463ad475e84bb0c32126a051cebb0a62034406980d50b6e38cc4678d6f02163a8c05182b7057e0aec7398ea1062e0b5a051c0d101a603542db8e33119e35bc0838cdd007e01ac0858ea30b663ae42858c4f01d620d439190292ada333c19289fb0b3a42b42458eb30c0e17e4260864a80533aec62780a31d6a02ac6b780291c66041c0858cdd1d4600fc0528eb719a20c8420940a5820e33740858ea30186142c62780eb014a14e43fa8ccf0e4220d415b82bb1761029606a84e509de03c2014c08b00e2142c62780eb01aa029401487f30a72139427584ef1d6e03c6a2d8eb2814b030c285870719ba042475182fb05ee3ac4750861d0fea1fa439080a51d6e10ec27584d4814b03ac069867501e239cc11a919325660adc1dc8d77014919d627284ef0ce9187662780eb0a7213942758ebd0c3a3ada383c0c30a16313c07586290fee14e427284eb09de3adc33aceb308824bfa061cebf0d0a3a8c084810b00e219d40614629989e1c6485240c39c66022c62780290e2a2dd2055c0a31d6a3aec0828ea30156030c16bc6851d7d030e75d8eb7020638cc0ec81051d46040466e82d71d420bdc061870a85af041408080d3199e0b4c8c940ab820a3a8c2858c4f01d602ac38a871d0fb21fec16b85390d0a10d427292ff1d7d02ae0818e3303b2041475180710a16313c07580ab0a721a142728ebd1d7e1874750926b0c5240a416b461da5a6329430e869c8c53040c719810119ba313c004902c85af041475186851d7e040466e883f0187181c87b40ab820638cc0808cdd189e03ac3fb90291b560414751810119ba035417e82f71d7e3a8405584e31bb600e421a82d7256620fc30387068157041475182f71d420bf475f810101560c5c66740a39d76028c0618eb70cea3b243148ebe9aef069471040c38a16313c6bb87f70fea1c643f480c31d4604140848b751add030e17e8ebf13823acc060956d018633726bbcc4f01d614e427584e71ade3acc0828ea305fa35da051cebb014635bc0808105020633747518dc30d0a362c75f8ebd1d6e03044358eb29b8733747198c4f01d636ae03587f70fe61c64014800300fd362e3428ebf22be3af2051cebb0a16313c07580d50116028c6f1806d03c61f9c39a87f30f8214e42778eb30b46153463dd1831d71028e0458ebb0a1603ac06a80d3019a31ec71981072da63374751806b1b1640cc0418e2101463ac26bbcebf01823af2051c12119ba00fc7518c4f01d655b485287170e42028c3428d769b17313c07587f30a721a14ab68d7789de3afc0608eb299a3337401f806b1d46022c2858c4f01d6034c27584130a720adc15d87f3199e3a848198083246238841dc8eb098f7022c75d850b189e034c63d802900d6000466e81091d46334475b84131a7b0adc15f82bb1ce6464c7504cd180d633740428fa698f7313c07587150fe614e427784eb1d663adc7d384b921da3372627c0d5093e313c75c84ad094e3acc88b8eb498b32fe475b4c4f9d7a313c24f9235189e035475f8c5923063aca63ac1ad203245ba62cc4af19ba042462ac6851d45313e24f80eb0caa3ad40848101020e01c428484a11d4635bc7198eb31d7a022c02c872107663afc17e8c2e8767042475180710a12041c71981011ade022c02c871f248e3ac41d992a31d7530be39681d510d305846f143b3820e38cc0ec886880b3016459184eb1d6e11041d98b689647387c0b68dac90d301640808d6f0116041c71981091d46142403880eb185e3adc220816d02c236b46f181ad02220ecc391871f0e4a1d04923876b10a6113c758820106ca21a475d43b396460ecc2fc8e72985f142403881011ade13ac04581071c66042475180eb185e39cc02480f1057e1c7c39289fb248e1dac75892a31d7616dc621c327041130be2fc857d0ca130461358ea097ff4a8c7584bf9834a161c7104be9a12203c415b82bb1ce62ec618b8ea096eb429466e40a38146028415d81a1247e3a825b4c53f1b592c8e23e853f09ca387c6d640f78eca03dc2de8c7a8e5f02c4b1046b78d6e0f7c337944a874f19b41d3872f0f6a1a2c59141478656094c0a34b2390f220c209ec40502792aee2d79450949f19e479c4a49839a0a848ca49c387aa0ea2441d57500750dee1a483db0cee176c91e872f10e21ebc1bd95aa90c321c40fd8a4e8f631af4aaa45e1865a4f82236c26906763a1a1fcc6610d7a322c2ee8f6f0d390d2e1278329107221043c7879b0f9a0b24a24836321160d2c2ac430b8d76) (q (ReplayFast.packedGroup 6 0x1394061410d8a7e3acc086816d19ba0114afd87170fa64c7c22b8eb508723e9c75b410d895e05b466e40c38a7e3acc0618eb502da3e9c66e8eb7020b12bc02280f1abf6139c21c931a818714fc7598003094210dc09a816d0cae33746b780452bf613bc98d40a38956028a055cd1b1c41028e86e90a4813f337407c809f082a10847588f031d4255bc66785f91fc5027e02f8003206a13e48fb8cce80b319cc75f40498622147c875402982ba378a00ac50d0a163afc4a38eba800f13bc3944003800e162c001801503420edc0248eb0802b001c75d850b01d600546b780a31c66041c0858cdd1d4600a42d98eb900b205746f1809f233a02ac710409f807e01ac04590230e4a032c190809e8157042c751810719ba313c078885c80b3001c75d800303be078c0f28e211bc63ac41bf9200805303ac62780071d76142c00a8d6f014638cc083810b00b200a475940a3802a35bc0038ebb0a16000c62780eb0b6e07640248eb11316378c02c8eb30146168c3e0876d0405028e0038ebb01aa155c2a68c7b1d69016627794f91cd101260038ebb0dde459c75f4015800e3aec2858003189e03ac0808105020633747518e3300d616dc00a898b1d6210a420482fb242a1d94061808322ca24fa00ac0071d76040c71985b7020a3a8c0808cdd189e03ac06a8de310961da43b287190c5a57ec0518eb50d0a3acc8ab861f1d7d001e0018c4f031638cc07b80071d66005466e95fb008a1c5438b874d0e42043471080591cd241240248d6e80b301646b780071d6600540558cdd2bf61c543e789c11d6e11148998540821b001c759801519ba57ec38a87cf0b0e049a02cc0071d66062c00a8cdd2bf61c543e78e3317f2049a00ac007031638cc0808d6f002a06b46d6816d0a8101260828ea308123ac44c581890232378a00ac0071d66000c0c58e3301ee03ac08481011d4635bc73487250ed61a1475f92a321c23ac2003c003031638cc07b8c4f01d6005466e810902023a8c6b7808b000e3ae46ce84c31d6a01c4284804900b205b46d681c7008e03c404f871f01861f9c75882fd25463afa02cc18b1c66005466e81011ade001c75c8049098604247518003189e03ac06880d3021a262c1db8de31c4242dc02c8ebc821b3a8c7198eb10852431a024c1ad16d1001e00a8cdd020235bc0848ea30006062c71980f7189e03ac06885bd009206840d28bf91c423adc07895850a0e104c1cf83bb0002001c6f28ea08093005466e81011ade000c0c58e3301ee39743b687fb021a012421f84411d6a3adc2758e66821b062c719800301ee39743b387210b7a005466e81011ade042475180eb1e0a028410084eb08823ada07bc1d703aa3ac44c58de2809304046b780030d32033402480471ce636b408f90a2802b062c03d80f7002a0602052c54f109100560c58e3301ee378c0ea807b00d6000c0758d9d1d6a1424086810500be3a8c091871924d63a8412080a50122023475b8e21024a0052052c00300f6062c7198d9d1d6a04340828ea300d603dc6f181d50a1203ac02f81230e3249ac75080a51aaa3ac2091c07b0006333c05182372419029603d818b1c66367475a810d020a3a8c28480f71bc607540358409248e1d940528bdc81ef01ec035818b1c66000c62780eb01a2262c091814f1d620d4407b8dad030601046ce807f1d6a1c54284810d020a00547518eb70122491a07bc00301a2048c0a78351069e262c758818b1c66055c96c8eb91d6e024428380f70342434207bc1d71cba03dc3b48ea30c5204146b7418b83163acc06680d501a623bc75180d1119e35bc0838cdd04d613942758e371d6d080600180d3019a0adc15f82bb1ce63a8411b806512460aba0c5c0cd01aa034c4778ea301a2233c6b7810719ba000c34c8c4f01d613bc0c58e211c6a42440d482b7057e36b4739811f00c226fc87984350bce3d620c5c0d101a603544678d6f09de03344778ea3020e3374627909101e3000c34d869901a60adc15d80f0824f270475b40f19ab23a82051ccdd189e42946b781052add00a666e8ea3000655b46678237241d000e0c58d6f020a3a8c16b82011d6a14240c58d6f01463ae40788cdd020638cc0828ea30052313c093902d00062ffc07bc06b03ae491c07b4127831635bc0518eb9020638cc2de81051d4600a4075871b0ed64a8c0938eb08403080475980d5087e12ee24a83b3896e3af2100c0a31d7203c466e818b1ade040c71985bd020a3a8c014844d015657ec38e87fb0d0a21ac75f8eb7088a3e9c896861f09a1062e10080cd01aa00a4069818b1c6623bc75180f119ba313c69e909084d7313c84882b7057e0aec7398ea100ca09ac2fc8ebc840f141c75b420189ca00a42758eb709de38dc759418b81e2337401f80a31d7200a462785bd205a1c5c38d871d0e421dac3fd8f471c42062c27582008317313c07580a10a72141c62c40f181e23ad40848ea30d0a3afc75e84bf246903c60808d6f0116041c71981091d46028c75c802901d603c42758eb70b0e38840d281d3040e08440c48dad0232062a103c50900e216f4811874d01961d94193820681e314240838e33020235bc0518eb90052313c73387f70fea40a43f487211c3e36b40788009090e0bde2a7818b82a6378a078c1011ade041c17b8e32814700a40518eb501e235bc0c583b31d66) (ReplayFast.packedGroup 6 0x24400a8dad014e3374035804101ea0306805902c814f029c75980a11d620c240148eb91d76054475a807103ae001475b8091000603f42de92d7221e1fec0d0818b2301013e0028eb7087200546d6804f25cd029e014801529f502860148eb91d76001475b80151b5a000c02480fd0b7a35bc04988c31d7e028466e804105ce12c48168eb30e2a1c74342805f0f061fec751818b016e49041a182b71d4239cc1158e74814301246b780291d723aec0028eb7002a36b40538eb501823acc27380a10185030675e84c50181030e27384a28183012406040a78006024c4618ebf03f21484074830f18a9016675c849f095a129c75991291d6900a675d8029014e01640248655018338946b74059802a36b475d80c319ba010407a807f0e2a1d3412a80051d6e00a475a850f00e202440248d6f0182378c08881d502821f9c02c81f303f2388475883e521fd030675d80c1009235bc02f8093014e00cc0148eb5000a3adc287843b002a36b40618cdd008203d403f87150fb2122435a80710ac602440018c6303ee01640e980f703ae388475881212402230c1c28ebf0886182401d82270dfe045408b86950a79016604980051d6e143c21d87d9091201c404880030fce0bd4074852500b1030e06080a70006592a060c0051d6e00a475a850f08763acc06087170186122403880912bf603f466e8c2f0c0e0bd433989711d7d030e3ed80c1800a07a475b40a7814e130475e40a79d66001475b8ebd098e01960828cdc805300546ce8546800b001400a8546800f00546d681110051001600580151b5a029c6b780c31d6a001c07981ad035238cc710817319ba1954002871502ba378c3168064814f002c2bd800309ee493402f80b50882106c03b80151b5a030466e80410342002c0618eb5013212a407c807f0e2a1c5c3ec900f025a043c00b8111022600ec41f8de31c42570c30381ef029e1b4471480a70df9030602f80030016130c04340a18faa1fdc7334067800659fa032c5871d75012600a8dad035a001a005c0150a85001e086800b2ade002c751810d19ba001c0768065002a36b403381131c4204446f185f90092217415b82bb182101260328095093e195421f8499132e4802005c10d000e028415b800b093e195421f90cd0929002e08680a1056e337400380ed00ca00546d680670226388404a81111bc6002c08780f3008e000c0a190a509d61c6475b89390b0e08d475d8ea10a160304719804922b23afc75881e5168d043600380ed0006440c75e40ed9d7a03b400380031f2903b666781190143337400a8dad00ce04446f181131c42001c04d885d093e1954258843f1d72126424a920102ba1afc86690c11abe0f3c0e74067802a36b402380a11d7203b4033810d19ba1ce48524119856e026c0018ccf24660af2086c007000659fc0508eb901da019c00a8dad008e3ad409687370e7e1d34403810d1d76152c2d9856c821b00546d685871c4208449478e3280cf129c0338eb481db03cc00a8dad008e3adc2759328814303cc00a8dad008e028466e80ed1d6e42ac90e40ed8142337400380f3002a36b4023809b01863ad439c9320814303cc00a8dad02e638cc0b08de301da3ad4284810d1d6e028402388008143026407985b71d7614742c38e210a6201b400a8dad008e000c0508f65030e0bd471e8eb0821b13ac2ac40ed800e05cc71981611bc6075400a8dad1b3a3aec06185b71d6e13ac2fb4007802a36b40238eb31c6a39a466e87230e76001c2568eb901da04b2003ceb3002a001c6d640ed802a36b40888868800f39a4391873b01e6485c00b8006818712d47d340c1802a36b40d685b7024502ce00a8dad03ee07b40f98de31c6638840d1884a8157024428384e71f21005600a8118814713dc32b4015802a3ad40618eb9094e04d405585ab000602cc66e80f901461fdc38c88031d7a429493385711ade39cc36186570bf211ac32840a381863ae425381dd014635ba059ceb501863ae425382f70066131475e401581863ae421f801519ba12e40a98de3023e04340194015816635bc21f801509d63adc28d84ba802b030c75c84b1214a1c743fd871b0ed61c5c39080ed015616ac29c850b0a1a141c75d8ebf1d6e161c04c8be91c423a8c7a380151c6502ce0618eb9026a000c059865709ee139475b85070402337407c84b103ba1fdc3fa87190fd2499c03f8e73001240f416984d72ade0304168420180c6000c25c808683bb04d4001865701863ae405585ab01f212c40c5c4e509ee081c29c412381da4294091871b1d761dac443415783b609543a687e7203e486c17a83e506ca0e7c1fd8eb082a312e48944143a14a03b48a541278eca310a092c7d904aa121c00b8142824703f485287170e361c843b5921d1e8e0c5a08fc54d224e3aea08cc0c30a81043600184ad09623acc66e8063010d02ae06180ab021a3ad408c811b9f4e162208cd1290a8104360618eb9094e02ac019854b0a9e3aec6f18137025e04d40a881f7023638cc2de89630a82077447d8c050b5214948e140ab8186150475e849f01863ae4001846b098a12dc66e8eb5014635bc4d286568147429438d871d0ed61fec051854b0a9e3aec6f181511c6616f47a383d71ccd028e852871b100a1c5412a80a30ada3adc2de85b31c663aec0a885870156378a061c57b021a)))) (q (q (ReplayFast.packedGroup 6 0x340c67d86212cbe153c66d87490e9608a438487e3195e09f2026d02d05261c5412a804d0c423c24b2f8df8809b3784b2f8ea88093187c3138d0305263aba007c49f00860554303800f194207548138cfb096e33e40ea806d03f6127c3138cdb0b7a1434183837d0156267c8b28cfd0b0e32ca007c155093e181c81682930e2a1c5c38c82550fa6003c02680490c4e378475390df08ba316a026c5172cbe37546f74049a05a1c5c3e9871504aa3bfc6f893072769003e12a849f052601ac0aa8563096e01247548df106e6075486f93b51df2003c9a6404984aa1f64303911d2cbe37cc04c844119e1010e0fd86070ac609a473d8181030633d402180f5205a0a4c38a80030fb218843138ef71dda41f428b8489223a152c6ea84351dde3bcc7758099026e265c8da402983f6158c13483650d5a0e743638e7b030633d442c92c1025201ac02180f5205a1f3444987190816296c47081d7269a4c1200ec01b0ca2127c3248607150e09a419d84c5097e007473d8eeb1dda014422c82b1086e35d43ed91132679007600d8651098a00542b1852c80370054543800704d20cec7438ef525820e741b2801b005201246fb804d02d600746dc404d84d23bd402481fb0ac6335c0bd8283026a08c49388e5880930ddc0af8cd6803b09440fd86070ac64de409d811110a605ec3a1874900f6403c3848049009a1b1c00e885514b61dfc124870d053a0c1413e404d8c0e1aac3728f8b264a1e0428680fd22320a72024c1af025900a619d8a871dea39140ad8df7073a001c1348e8725820d940b88d01081e1f1c42886c70d56059c6dc8111028a0a4c75683731dfa07843a0806d154e093c03988e101f24d3200dc2691d0e006c20787c710a21b1c354804880370d9400d82691d0e00a4024cab5049e2c6a014cef51a0205ac6dc815f1bee214c3a1900f022209a474386a9003a45ec6bf8e25231e4cf200ec12b035e41ba00dc1fb1dea09a4743856300f601ac02180f5003605ec6fb812903aa4e1c139837324a63bf476d808f0602007458d86a915b619c425880c0803b08ac1278ab50d524ee4070936510aa1e1434888271859006e1bb82931d590056543833b002a3bd4778857b0ca1005654380070d9621643e680152582103c19d839d06ca006c3288f0b02de058c0bb8db91bee340442980f50e821da4a3781af0b76212a00dc49f0d9621643e6840f10fa075c42a870f0efe213c3c7946f0d0e16ec2868309003a476400d806f2b06237a00dc0fd0035007607e88b91176006e39a910f0ff6246429c4015950e09a419d8f490af63a0a005c26926e208c2003c33b04d24ce45488e7b1e920e7457e8f6c800b25bc96f4003800a3acc00183b3000d0016003849f002a36b400d8cdd008200140788eb6800f001475b80071d66006c032400780363374001801d1c6610fc24a944301ce14142908ebf1d76001c75c84b10b66002c342821520fe3a8a003c003087e1254a21801d1c66001c0ae80030a423aec75f85051bc601240148c548093078c00d8cdd01f23afc03580051d6e024400a8dad1d424aa45a383030e321cb497d87e90a5e1362014c0030a423aec6f181e30036337407c8ebf01ca039c035801d1c66001475b8091002a36b401487150e3209543a6934d0a523ac41b2841920ae0fec19c8e208053000c2908ebb1bc6078c00d8cdd01f200546d6804100d6007471992fb00523ac4184852f219a004415b8c791add00a607391408037000c033801b002a152200dc01d02e638ca005c01d1c66001475b80151b5a010407c82e700fe3acc38e87fb0a72139427590791add000e00e8e330006057400540039d6a00747198de30052000c2a781731d71000e75a80051d6e10ec2878de30036013c24680030c0e19e2001ceb5000a3adc21d850f1bc6006c027848d00061d0c3f492a709ad000e0028eb71d6a378c00d804f0e0a127c21d850f005200546d6811100e202440019607089e346cafe83651d76388475890e51ce6013402484d70fd61c0c11590571d410126001809511860014024404f802a36b408880051d6e10ec28780030fb61f7c3f48fb509ae581c2278d1b2bfa0d9475d8e211d6202544618049a0ae4aa2014ccdd0036195400a8dad0082001475b8eb501f201fc38a87cf219d006e6f184e5002a36b408880051d6e3ad421d8071003a38cc048800309d6139c6b78eb300be41e492681bd034238840ed802901f203fc66e8ea302e60b3416e8eb91d4239cc2a78fb90456006a014c1db002a36b408880290e861d3c0c4402983b600546d68111000a3adc75a850f00e2007471980912b46113c2a78ebb1d7207b40b98cdd0caa010403f809f02ae1c5200ec01d0b3200142c4401d800a3adc28380291d7601640538ebf01423ac40eb80291d723aec0028eb7012200546d680030092337402080f5205a030438d91550ed600742de80b28093029c75f80a11d6200a475d81fb002a000c07e804f00924554061801c809f3aec0028eb700e23ad40a88eb309ce013a061c1f702f9012675d80a71d7e14940508eb103ae00a475c80051d6e024400a8dad00061f9c3b280491ade024c06181a31c4207cc07483111d4610242de82088187075c0028eb701221f9c3b28e5c814f029c0248d6e818301ac06040a780523aec02c80a11d620c240eb80051d6e) (ReplayFast.packedGroup 6 0x64458c807915ca2964566807d028e2c4c6a38ac7195202820e9ccbf14b22b3458a81d300fa1d540ebc2710cf5074e58a8191163201e45728cbf159a29641d18ac7298e06b6412883b296901e665f8a5906562b340c88b19080e0cec0d68b150bb601e441d8825298a2b1c0d8c399292906b65668a59197e546c5898191163218fcad3855f153906a62978af283234f0456640a187ce02820c5caf326be14bc57f418980fa419442c87cd0312475457241898bba23740c489df130a2bfc85090d312dd0626832884d1ee6177446e960d15fe2b34a28852f15e619047bb898e830f2c5449e8acc80cb2c6458486ab15fe2b3433680648307113422994f30a8105ce57f866d02e505f696884e71b6905ce0b98b1900ca1aac58440658baa1b1c575806482e717542978af30af20cbc3438839103233820b8c8dd0baa176c58983f91629058e9f68acd080e058c34485d10d16176c7fd8b151db20f7c56386bf0191058e5848aff27da2b3462d86b11632058c3508b130abe4ef20b1c85f219220842cc90850cb1057e0af825d065a0b24351816306c606b40d994e482c71e8c3cd86e50f8a06c4845415f84ba1a8c3c887970f26086c3e48363211606bc372415d9d2e3bdc14b8d1282ab1504a0f854682a341a482c41458656093c83494488287095c9d185ee80fb01f40a18bab028a04a42bc8542828b05145ca814317562b5c03e855f174a095c1b1879f131a207427685ee828b050c5d592c700f9050e03e937102862b5c0a29013026a27fa0a2cad7173e1aac3639365109e1a4440c879b06c6091c0a2823d0a8e3f3c5d24145a31e01f20a1c12927ea01f60a2815d175601f4123907480fb01f456b815d175605440af8ba70d521b14427879b02860d8c094814515ae05745d5815102be2e9c35486c5109e28048e992691729050e0a2960d02a901f656b815d17562e2c0a8814302be2e9c53c832b0d521b14427879b14f25124349869106c621343fe8855104e1dfc1b2891d05320a7c13c807d173e120c7f486110ac214640f1965c82bf05745d581510d96213c3cd8ad702ba2eac0a285dd2412091c0a186bf02af0d741a2869c828705745d58151028a2cb435686c5109e1e6c0ab8143174d055e0ab815d828a05540adc47526f505460a2891f0ac6056c5d581510d7a0cda0a8cad702b62eac0a2856328760544a6d89fe82a3056c5d58563028a0574493815082bb2cb43518145174e09dc53c815d25562dfa0aecb2d2a1e2e9a0adcb8b0ad22e7a0a2c14517562e94ad68ad6828b0514718857d07361a6434b8f991f4105165d2814502b6247c74d415b974a2b5c12b8ba716fe49141978c8682ab0c4c5c5414582aa05120a1c5dd028648220abcbab26b62cb20aac151174a2cb45bf91b7246e2b5a0a8cb2d16fe177431f8ba9294e4cac4388a790f36050ca844145974e2b5caa981b48287091c9d88ad6828319bca23413b879a06440dd8a02825b163c27a8a6c825724c46cc412397ea2e1c5478efb15dd04862ea90c2823f0cbcb24411987924d74a2f41158c7e0c2a089c6e50f9a103c0fd8f5c8223352c4de9342821f0f1c7c0410d8aae31d2082c5df0c0503f6ad98e9281ef2814aa889e281eb4c7468240f3852623da078c9e714962914a6889f881db2a4474a40c7878e0bcc8ad80af055a00ea061c66d17f6549a060c6650e5d02ce82b82ee815744246769212814f0f1480440a5aab211d4b1d83d881430a8c1d3409f878a0aac1f883c080f71984033c3ef00ce4cdc4ba40678cc211e472f4065a4562b3202fc27b0005016681f8c94809f17cc2a3404d879e02c4524872a809319bc4fa40439a260a5477b404192c2344a014c2471e8500761ed87aa80371a8c143401987b619b4358944a802f19ac19787a0802b12dc7ff400f867609a400b8019000e003c1958e7b073a0d947a4849f1d0e3db49e280150bde39fc9168c8d103e12dc26286ab0a1a1e047408ccd091603e414c87e10fc60c1c384871d018d005619580150bb217ac40f87810f2e0a641169480802b39ec1ce83651d0e006c34585eb103e20643c088390d0e005414f401b9cf60e741b28e870d8e2b6c42a80150efe0a7a00cc269000e003c00b93c500320e749998a5114ba0cbc57e8f48803309a4003800f002e0cec73d832f2666294200bc007001e4b0419794b31d390056303850d01f23754afd8e810e2a189c3b88b251ce1003e003826906762a1c00a801b0ca2003c00b839d06ca0064717816702b605c46d48ddf199a007435585670a9e1b1c7408859096e1f342078f4117b10076020849f2c0e3ed438d80f900fd0066003800f150e4b04687840e802f2a1c134833b1cf64b0420787c50f8e1e6c42886c70d1a1aac6df812906be2c2a007c01b0ca2127c3248607002a2a1c0038269067600740148043073a003c6668049205a1c5438b87d90ee21f4c00b8ddf06ee05541ba8e711b5239f4182827d00324f5c73f84b7107e3a0200bc49f205a1c5c3e9871504aa4ed4b2f80171d0212dc22d8e7e809301140208e7f1b5212dc0aa8e81014a377a007c251093e010c0fd86070ac6003c0bd837706ea013481682930e363a943b581d70ac609a4024404d8ac609a466d8cf70452075c182827d0eee1dac024ce5d03422604118400f81fa127c02181550c0e003c024804d1942)) (q (ReplayFast.packedGroup 6 0x433c3f587d508aa11ac63641e3a58e315a0e9c9a10a6a07040f183db07ce0bdc2cd86b103a621c43789453177e2d3c6098d471931074e0e0879b057209c40e081e305ee0e7c0e992e483c70bdc2c9859b0d62416c43888770f361ebc1388813139616fc4d1853503462b7c0e9cafb0df20e6c3ee855514a62b343aa8af6834716d40d1905c8383078c0e081d283c70bd42c9853515de263403a41d3860a068418581d30a6a2ed20e9c2d70bba1aec31f839f0b561be46a381e30bfe1804a8481d30dd629b4af48af114cd0c2e2af8305860a268417b9110860b0bdc2c985ab18561a846e88a6b034e2d6c57e8cc685ef164c7ba42f583420e7c173c57b05450b5e2cd86b10b560b9c29a8bf30cde52b49a0917510e62fdc5da82d715dd0b9e29a8a1a85af206ca6d857d22621504226934305ae50ac1d242d78d4617d49f98d7285a719b462642cda3de23b478042bd8d763fca158c59110bd0abe34686c68553174c3ce825725010a8e7f583a4850f0774884428383c63d0a13ec6a30c1649e4372831f048e1ed4ad882ea84f317740e941178cda1a8c1ef94a7068e1acc43888791ff61e6c13888450f9a49f432c843d022e10340d7873c84d750ec11e41a98d4e19b4a59928b1b661eac67982fb0b2a06a212ac32f296504b60cb812c84a3166483841bba32e15d42a08a6d03763d72120c8430f52060c9f34237848e04a48e9823c825b04b42a0422d9c72517a115c6a10ef108a665891ae844f49c474d42058df60812111d63b1ff1084635392f4841300d454f4207ac720e0209fc6b9027d0816068822284070e5479842018df236920f9d3e908f907be34f895a83d3091c0aa41e38c7e183c7fe86632ba507865e0832d153507060ff84f082c70f3445e41418cde1eac9a081411b66058a0d4c0ff0a1607020b8c07502e206a45a281e913da07845a8823d20ca213c3cd81e283c3323c0f489ed0d46078437b863f169a19bc7ce807714c907a63518595251620545a888710c7e2d3497485310b3241c45a441a980ea1a8c33081a903d218fc5a6866f03de29943ee8b35065e3b14a5083c726ba366c41e41ef8d463e744078d9a83d32d4432785dd24ae11d40aa41a9ac1a299419581e903522d44a598b4e83d311d4015943516a105c64808ff902e106a637c81a882e32d140b889ed03c24a2c5a88f931a9107862c89125169105c65a286a30b2a20543e28171025207849458b5083c344c48cb8b35111e2d220b8cb450d46165442388291086086c40a887120ba0d8c7ea81e1164e091c1a28a65047a198c1e38b5102e22d3a0f1c24720b22c9c1e4836306ba04a41a28197040a42641e141e18d46210c12792ca83535834a1f8a65164e3bec5a74171a3fa3d0c5a6407583522d2c57a80330d6201d460686c7109a3dcc0f08c0302e22e5c5c641e1a8a6302a03ac1a9169601d469b8bba835306a42cc8075177642f444f8c02835306a43cc8f732926302a0d4caf506ca0aa4606927d031304a48d64187832e45e203ac07516960cbc9df8c0a80eb01d47b8818680eb01d46068171030d01d603a8b8c80330cbc00c41879806101c0c481a9030e07840ff89e51441078698c8815262906a61a78c0312d6164c2c88a2117e227940cb91b329820f2480392272702137c1e1924b128506266018af526322e341ed93a5144206242c88bf107522a54196818b9e0e00ca0c4d319023d061e1e98af5065e182a0c1c34723c205ce1488fc682270cbc08941718d4e41bc35386c7109a3dcc1a7817112060f4c4188c0a82e31a9c363884d1ee616ac4b2896914421654605883128a252cc0b1c1e50a160bec2d0407587b6302c336807480cb2b340b1817100ca2c640b98aff0a5e4514579417382c601e403287dd163101960b98b1300f2058c1e586c300ca19948dc417382e20d940b1840711ae236c0b98d471632060c1cf91f3054219b4a5987ab19e64194198832503ca213c1f682710f764cbc8e0418382e2058c0b98d471632062403c417380f2198c0b1818726fe2c620b8c17316322b1c9898b1502e22c4c0c18641261221347b985dd0d5a01e40b183cb11ba45ac90481a915fe474c0c5866d0de649ec13283d300fa047448b41a982e22c4c0b98b19158e4c4c58a81830c8206a20c1cac702e62c640b88b1326262c5403c86632bca569c54e417382c61be403c817125122c4a0b8cac702c6196c58c8b0902c61be435c817115fe19b42978af31fea060c0888b1482e3058c03c8665233201f41f38a4082c7058c5898acd02e205cc572416395ca05c4566866d02c6078458a807911ba177419794b3163218fc0f18027131d078e54e817195ca05c4563832f277e2b320b8cacd0cda01e457281e329661a1c2088b1910720f4c76c8271078e0d3c1de82a102e2535a0f1c32f15c907860f08b190056078458c9065109a3dcc427827115ca01e4aa5807d078e0d3c8fe8acc83c32b940f08ac719aa21cc41281e315e6157c5ac8b1283c721cc412866f163a2c220f0c1e11626157c579852f02b62bfa0f0c66f0d5e2b9403c832f1d8a18dc3438ed910720f1c1a78acd04e247f20eec5d310e221cc40c88252686128467f41dba2da211a0e9c6bb0c7e3f34300407983a601e457283c503222c6437c8cbf14b20cac566868710722064af58b130abe440454e41d383a6) (q (ReplayFast.packedGroup 6 0x16444c380b11c7245a40cb813902620b421d9d4db0122023c4e28f9b137258342988986875b536c109894f0d4602344e183d520c2261c82182b086a3536c109894f0116023ca1983510f3d0e768e0894a870b197c34486e483db072c2c581ed1bf90dce48a8de911910dc6ab388c886a31e4c8d3421386e608041b888a7076623044e28373073a26e41c2808d0122022c047878911e224b41d687b30f261fbc4148351058e084c32f43b3870a3ef41b9439d870a27141b9839d1f7a23021ced19110661e5c1ce4385938a0dc445383730df61bac47889770b2a261c7bd910111820e144dc439d8116023c5234371938a23c41b883d30122023c1ce89b9232220cc3da8de9125a0fbc48986b3229d0e761ce83730df601da1cec8c1071b2714478808b011e093c1c6878d058d0e36048808f19b10e16045808f2322472c6e2437191e20dcc04783712c7a26e412b8ecd13890dc61c2892d06e600f418f808b011e23041278371068a240a1c2cde90f6620a40478091238227121c0d1c71bd10dce1b9837f8afa029a1bbc5930b2222421b9c091011e23c44e28373125a37a41bad1ed0f650dce4e28373114e0f344d5945f2bfe244c3598197011a0244045808f0cda14c48a7898707a602c4a6083c1083a35821b9c8f11356164c35183698122023c6b889c486a31134048808b011e37144dc84f308ea261a1a1c5e706731b0c0074191a84e0adc0c89065109a3dcc5668abb271d0cde55d8acc864322542d68fee860b0c1403240b388523834059430b9b7a0baa17fd09b05e50b4601d89232bb109b69f4826c85470d7403240f381e60102140cc7328bd091611982fe83a7074c8934243926a0efa11cc64523c507d67928cbd05d5074e290912d0c863e920a2c967276504ee1f380dc823b20bc7ff8cca814f0e6c053811d0df21b847f3813b158a051456486451582074c8468acc83a7029c7f381d315890516053813b1fce047456281d31f0904ee37c86e102761914053811d118e3f9c0a281d325d221cc41294c71599074e05385990b360a8c0324145828a2c2a09dc11d014e1be436e8699118e3f9c09d80a70a6a05768418064828b18ac02f824314ad04ee06e805f07a60f9c7b592cd15a5029e37c86e11fce029c100813b0bce19140b8853503e904ee2a08201014e047437c86dd0d2e1a643708fe71f320514337844d0d4611ac0e9859b1b063ecc5ab40a7823a19bc2a088c70df21b847f3813b0bf2029c13d80030ff232f40ae40a7a2c24c5c1408f95014e10a209dc11d09661be44638fe7027506d631d94b4828b2d7c315825714d20f2c63b41439ff620546d8413b868e09ec13b800304720f2c92c81b5156d04762a0811d21060c2c25986f90dc2231c7f381450c8a09a4226813b048a2ad4537834702850916226824f048a4d545b64245868e3f542dc8e90828b0474841830b0df21b844638fe71ffe192c2fc824516ce30140a28aae848b1be437088c70c96348c2f386f9118e0c2c2598fe70a6a05c41a38fd50a6209120a2c347049e051474684ab1d2109162c98f87287628aa09dcb67188e2abc1a3825d1f75047637c83cb250e1be408e83cb1ef6516c8418e570b11047637c86dd07963dec37082811fce231c11c844d21061a5c34c80e50c96118423885431bfa3a7c08e8fb10276226c16889750772134c1e98245048e0c846238531184d0c862f788171ee6454c3368c888277065c09d42d18cf2226c4ba83b90302091420c824705a2314c8d58fae862f138c7f8431386563482185d083118e0c2c58183118a620192185c065118e3fac29a8af68547088437c85ca8503458498b843284870f2c11cd017197a10aa031c0632515071603a856b0615018e12195bb0ac6018c0e2854104720a042b48c3d146a11d42ca8c1a850301d4512847521c508e62b181c50a8211342a181290d4e419442788190bd21a449b28acc838b158c0e286a71ed107162b180630a8604a42a09271038a00ac832884f109a1e6c1388f7308460a04247936f1cb208e2140c563050201d42b48c3a850309ac23a824706c617920e2c2430ac641da031c56300c61aac2a185411fd604a4226846f038a48ac11cd3eb0462091c9529064838b08c41238acd266645ca031c56324e2150c2a08feb0546018c226846108de08c405f803b137e08e4352917d050248ac19f81c51881090e2b1950b048615ac2b383110065090ea85856324e2150c2a08129089a0c44121806511263d9c8b1830b04d60cdc12386a51cd50c462a0844d0a8649c47f5846108de0a8c8d58231017e4fcc4df86a524550c2e9ff8074860b417403e42f581b625e459e42d7865652da15cc34729ba0f7c985829106d107d6a1d81f483c7416403e41d3a6e2074c5b5855f16ca01944c689a513dd074e0e989a116c9074e4d28280838314c4010c1e303820bdc2c981a1073e166c35885ab21a649dc0e986a12082432453583d307b619b401094f1044e2d02010cb7717d62fbc1ca936f00420e3472c41d383a6070429a937100e9078e0f181d303820bdc2c981a705ae218c43895e1258e0ae216bc1e305ee069c0e981c10b26166c35892c705721a848648a6b0cda2dcc69b8be6857314d403a41e38a6a164c6e8866f03a601d430381c105ee06841cf859b0cf2078c9ef8d7318e2434c8968c6f090a) (ReplayFast.packedGroup 6 0x76499d93931e5618c424884930d7e521c78f84d109ce015c4c48925209e0e2a0ecc0450c82177435f8635192e0a1432084910bba18d499d939303ea12d425c81d883eb1904795933b0bba3e3c2fe8f1f10f61b9c2738c9d0aaa30c20ecc5dd0c8218d47cf84d108e61b6c0024045808a177432095c708de132a022c641008a19a4318800300c63cc425e8d110d96215438782950d0d01162ee82370c824cec24f85e70d7e3ce431a8c970096124c2488d110a1a018c79884b51f1e3c7c43d84e3008a3274b308f2a83ab102c5e0416182de2cea093ccb103e904967868542821b579c2a340eb849e0c4a05ec36f1ec502461e4935c810307fc048406d81c6053a02ac425067500267128d8900aa03ac08481071dea02f4040810d02da054c15f807b1ca638040ea806d1e6216f46c48fa71e56141c27580090ece1cb41938d1c80131fa439084d50012466a086c055010202f40838e53021238946c4922f1b820b1c12c8e410e461cec0868d7b1c0104366c48dc11c821c943b581611e6216f472e81d91e6a44a47d38f1f095a2e2205ecf2700aa14240838e5302123bd40758e250102043479885bd094e02f40a98e010a9e004c0ea8125024d02f672985bd1dea36246e082c704b23904392876b065e02f2086c07b00aa02042848071020e394c0848ef501d638946c4816102da38046e081d5021a3cd416382c122f63904203840906ca1c7c78b87e707220bf479c42c79dea362415fc2b7057e4a6484b8e94821b07542db810c80ab021c02a964b0a8d0b1617f930e858338940b68d89245e359c6e042b199d6349c3068d32812f0c5404b8905226d0a96a8484630c9d08ee230897484733ff48c3831680bf017c5b142379c1208f2109c6bd294906de3368a4a809b04a40264189aa4e04c67db86f08123582ca71408f90c2545a046c5570065022e037806b053901ee098884f042601ea044d36f1dc501ee04587f1011201ec3538352811702240db89b300f6101c015808d011e419442787af23b6082c494407b811201ec36386a7011101ee0c4807b109e0244044865b1366022c42780912c7a2144044869f134e14c411b8ec3114108deb068982812309c468a408b909e09c4048808f2382022432d884f0f361e3c045808f121e26cc45f8acd24fa08dc163407b8312213c03d821384e2464404481b9ab5a2b3203dc1b700f606dc566407b909e06e410983c5047236dc45f807b1f1a269a03dc53100f6260a11cc84f0f1e022c047832b0589084e3d78de9125106e64d981b781120244047901b20c90626048808f0312213c138839c8313022436386ab127504c68328089836e084c464813111f20224457808b116504c61588131042606dc046808b1ee224fc2c98239031206e211cc131042606dc1588f71127e164c8de88c8836f022411c88ab0262022411c823b116e06dc3b087cb111d08ee15886f7047202247b88583115a0cbc11c80890562111c35b82570fe2045445d42398116023c194823905820b1211cc23b049e04c40ff806505621bdc11d8247049e094c2c1865d11c208e4468852f06d6234a11dc131054a08ea160c7930f92422a11dc3290116023c16087930f920dd411d88c486eb04c404482b10116023c8d387950ec206dc1ba82a506e50dd604482b1049e0dca152c6a3065a022c04791a70f261f24207879104360d8c0d782a486e73dc403c41318262084c444808910fe0244045808f234e1e3441091c111410dc6af391d286d31a843724089811204c4048808f06d20dc4450837506ed0dc60468091011e164c1b881b70ebe1d6441490432382476c494437184260234047837112290da6044837306d10dde0988213011a023c44291db11110dce048808f238220cc3da837704260dca1bbc091011e4704414887510661ed4158808d23b6529c03e8f7111e90da610980890562023404789291296269c8ed83db0f6a265443c86b104a21bd2044c2b102620f1c044836906ee0e044508983134e16544bb935c8703024404791c10cda26da1bbc377070a14c41c08890870b14c44c143818122023c0db875f0ec620a41c2436981120f1c109894b126e084c15880910cda14c449f86f7250e24ec2ba89450d62171c2ea905e81130f1c158813104260244047866526ba022449f88891296164c8e0882923ca2322044c36901120ac41e3866526ba0d5c0ce93971bf902261b482b11a9a0f1c332935d04260224048808f2c360d4416889750b0e0ee495192271dca0e3433787f086d30ac409883c70cca4d742c48381075a0da445089a703fe06dc3ac87611ee61f2c58b86f0875b4e6c2c484df01120eb21c0d39b0b12137c0448381075b1a9435787f1071b0d44491913c8703162415883c70cca4d741b489a70b3626521b4c4df0122023c8a783d312ea0d46057866528190ac609882130122023c4a788a70562164c2ca89ab130e2664358838d118227148a783d307b624b42bb855285630da435188f0827315cc5804131ab76536c048808f138a04c43e28271238104c6a6d8131122604e44968213129e04d470d41398426536c4a788f10d4604e446089ab011a023c6f4838124761ebc8218129048e1f146bc82b1130d0a96045808f1ad904e6a6d808d011e23c4152892d049e48ea098d4db11e2536c4d5808906a223041d6892d0766))))) (q (q (q (ReplayFast.packedGroup 6 0x8145138315172604c45e0820900ea001c0cb8e391bda304c09481fb018620b4419821b0f9a49f42068e0b16a1001e1048131000d08260988205144e0c545c9866104110ea632780a4862b0814513813117820f6c1d49595153508160988bc10d46081497884a517ee0eb418a820502622f0497888792a96069c1cf81a112f615dc8698e3f2876392419f8810875b08140988bc125e221e4aa581a706d201d42ee945925250c562c98c08840b39845c9820500ea0f5454d83c7075a2d441a7803318261ac4103881b25c5081e416887327761dd2102c6a302622f041038315040a3022103c13117820cbc1ea8a9b078e0eb45a8834f182619b4a578207034d0c561ea8a9b12f60c521eac3ad16a20d3c351813117820cb40af807503b232441a5949f240e105a1d6c1310d462f041d68a9b010230240f0857702be01d4a1d8bf70b2a4f9a1d6c13117820eb403a83b987be48da1d6c3c7034225ec33183ad18120ece2bb943b024a008c15682631ebd0eb60988bc10d460816b0587c5111d04c60988b93040a2a6c1d98afa8263081454d8afb0772289c1e283ad0b2616546048bf7251a01d4609803304ba19b42ea86b129fe20b443981310cb10eb61028a9b15f647943c983ad00362d421d6c20515362bec8f982a117f908161dc8a2707960f5460486fb075a2e4c1eb80751ef6304c5fb866d0b2a4b4426982050b110eb66098afb075a0f5e1ea963d18110f5660983b9144e164c57d86a3102a21c4a298032877335f41dc8b9328be08148d943b99afa302457d83b918260eb4b06910687732a6c1d9cefb18250eb61a4917700e90e765369412840b00cc102834f16a21ae42cc83ad073a065ca60809f043210146f68cc6875b0f2c57d86fb250e353403a8c1317ee19b4a4985d5105621c426992692982289a102cafb00660f2c4bd8599272e0eb437d85a5250e081403a86b107a60fbc37a8fc316a10eb61e5939700661664600839d95f6289c3518c090b26364a102c3c7077a0814454438d959a278c79e89d881db09a4076438586fa045a1c0c00916a50dde82c86c9165d0dbe88285450d9107ce2a1857b03e6151a1a9c6c30653011432742399ffa461c11c92c323d10a9e7c385fb2825078e27f80ad0f4a3d120b8c79b20b24baa08bc1e300c902f60b88ac0815b02b419481a7005602f461d82a70652069c11e8247015a2f4c58686a31832419408b884f0f8e1e6c1b1905902522e84b138e1b14650ca605e8c3b0abe00cc153852f18310a9e58682a70f46216405e8c3b2876158c365857d034d0a9e05e8c3b23a604a41b18183848e0daa05ec377017a179c7b8857d186a084c3258b0d131a16449638c1882e70a9c64f40bd96c202b45e98b0d017a060c61a81731832199452681a70dee46945d089c314664bc443c85831c5616642e581fb29921eb40d5836882e730d40568bd307be2c34350817310e221cc43c879b102a1ea43e693b124fa16548e7840b165210320b9c0ad17a62c34715859902e621648389065034d05ce1ef83470f9a1e8c388840b02e64ec20c1c0ad17a62d841ef8b0d065230642c883690c161c440c14329815a2f4c5868329294e3102194c0ad17a602f443888790f361f346c293ef146502f658680bd18762aa40568bd3080219b462040bd815a2f4c55480bd06523dc45b08b0d049e178205ecaa9017a0ca61c081a6817b30d4554835314660dbc5b080ad17a60ca4586824f068e447caa380bd07a62e84150855a86a730d41a98b6106df154429a803286a702b45e98c3503fe0d4c58640ad86fe2c340568c3b04ae069c0568c3b20ca213c40c836e815b069c58680ad15520f2c1c28c350cc63e321c5c5472b6a273a1c2c3771876069c1c286a70a62306423a960d146615042c9856328110e165548381815a2c321bbc1a7161a4194427881904ae0dbe9398c4086a750cc8fa908a815b0adc4c9836f20ca0d4c427879b015a091c82c945f174102b60568f8324110dd61a386ad2c0a091c51e823c86df28cc351906506a6213cb058c3486a74194427879b049e07bc82c8363174204a42c28a3323a6165460c42c783ca0b1a11bc0ff0a1608da163c2c707d90c9e31f86bb1f910c5e127927885ff49c47d5416182c20e0a104d2dd029756ec37e405d84c6052a022c0450bba1afc832884f0f3601749044157868a4a842a3405d848e055a022c05d267615bc031804514aa246476889c8808b017418b8209072a0112104d33b20ca214434f8ae1083e3b444ec405d80ba494417f8209062e2b7c2978ae0862f0cb4a598acc862b098c8a4420980ba1774904820904c649c48a4420994aa14bc529405da70a0174234941304124eba02ec5dd24120c5402e82af06250c562ee833e862751dc03242ff86261d1417f431380ca51dc2ee86bf2c760bfc890960d23a60f2c4b7955b1982434a17fc5dd24121afc81f42098bba482435f903f2c76177490491212c1a474c1048bee85fb14c456a42c7886208da157c6612b71045e10d8851055e0d7203dc07b022d050603d8140835301ec0d442c180f62fb215fc07b221d020e03d8082850b01ec405425980f61cd2065c07b019508de03d873283eb354c03e41d9849e2bea022d3c70bba190402295c700961332022c64103b218c42498045097a55bc437867e808b11bc3208f9f008a) (ReplayFast.packedGroup 6 0x1bac3738007159a199c33694af03062bda04ec07b159a01ec560805115be1bac373809d00ea4a1c9958a52813b01ec560805100f62b7ca53887104e21a8400c93bf065a294c3328aef2c4e030c4ed401980f6014456f8ad3159a0064019407b80f601d402880a5177e1bac37392871502001c336809d017a0b5c87e8b79069e52bc0c18bbc813b1bac03d807500a202945df86e7250e2a041a380a116f2006c03d80750cc201440528bb5000e16442ca8bb9013a282a052c6eb000e01ec03a86610dce4a1c052811f0b2216540918a9303762732091c00700f61b9c12785e107fe02f208fc6eb0dce01ec03a9287000e19845fa8a8f0cda0cb49df80bd02460d3ca578190814b1bac003807b00ea014437392870cc21a8c37281310f9a02f416b811f25f23f7c0fd83d3025a4054052819197e6060e1cc8554825b001c35e86eb0dce4a1c53a8399281d029635186eb1086086c4238793049e51245fe80eb0592334c1a282a1013604a41de81cf13f902762ba812c80f701ec02886eb013a2a0412e8bbf0cda533c93983450d1a0d2440d820716f1027603d80a5153219b404e417daa964bc443c408f87b6023caa540a5880209741968fd702be01ec3368a252a5a2e4204eced529e901ee332807b013a029205cc5d502f9027603d866500a24b8c40c88390cda539c6c6407b800e19942f38051013a01ec5df898d0b2a28948178575280653045c8407b80f60d9415b91770d1a19b412b8da729ea53b4a7581e5045d02763328051176a2fd4336899112b901ee3328051013a2d145fa8953176a19b42ea8fd904be093403d409d800e15d404e866500a21b9c336898d0b2a56ec01989ed14161ac49df83df1fb2150c18f914d048e070caee409d80a22d3c5df81310b2a56ec5124051800e029c2ba809d0cc601d40288665159a029647f898c813b014405286e7000e027405c8075169e2a6413b8c0f0736155205cc09d00a20294003825701722d3c54c88e727660cac31588b30ef620e43cf8c0f01360a64a5a881d04e619a447585ef0ba211349c581419f4e13f205cc5e70ccd02765668051800e0e6c02880a50dd61b9c003814100ea02f49438555013a04ec028409d869a028454b4051814a050405e80750cc21bac37392870cda001c053818314a62b4c577832b296a20ec41b88251ee6531ca498af70b3218fc0c8805113b63e7404e8c670172317a0c8c6eb0dce4a1c82685cd28bd060e0a080750cc21bac3739287014a02f400381830f3650cc53a8a8f276249a412389cd18ba41348b84183828201d433086eb0dce4a1c3368007014e20e4a5a8a8f0a6215d454941418cda02940a08ac104ae4b8c644881d103220e4a5a8a650cca2d1427491e48283050433686651daa49cc40c8839296a53445294141800e534457780a70aea4ef2052c0a50cc601d433280fd02822fd42988c068283001c1d181f5231a0c4a07ec201000d029600383a3135e0e5c37586e7014a155433085f5193219e40918c6b1e4213b47ce81430d5e2a5a052c007072e029c37586e700ea09a476a8033014a10ac21690cd021620348a380e181fa3a5a052c3d30dce1ac4a758acd1532239c19588711cf61bd482d91590b3217346034051800e15d450f4007800e4a2c00380a500ea4194427881902820ccc56692c500a24194427881904e203820a0c007014a56b403a40e1a58a19b43b940a58282001c0c180e10bce4194427879b014a08f412396052aa20d8c1ae80bd02521a440c886fb079a087448d81c9032e2e420c8d06510b21f344278271032219b412a865909d22ed20c8cbbf1c362e42052c141000e060c07085e7000e0dd4052832901790506003818301c2179c35381e912e628942ca8141181e0dd40c841e9a0ca213c13880e10bce16aca59866d0f5633cc17d850b01fe07a444580830fe614e496483750322288a0f4d06510aa209c2f381a900de34e41ba896d0323011405e40e1919a2b3407081a913b5038656690310322294c566802b15be0cb4070804515ed064633183cf159a3e3412a8ade8307064403a820903d2060c1fa960d1aad060e0c8807503d2082400381832c1a45ac11e92710066018c12382630d5649d4a0e8dc902520e2a0c1c007032201d41048a1f23a604a40318183283907a60c880750412001c832884f0f3609f40f48a1f03c2474c094824f06c507a6a2f81e9047a49846e441e9ac7611d41ec81e9192909f6104819100ea0fd412d8d5684134a2c0034191800e419442795e10412001c832884f0322199461981b8832341944268f7303222a6455d8a928413001c832884f0d3e205447f800720ca213c40c92c5089a504c50f42058cda081a0ecd20503f607620f0cd35152507661ed89f683ab11a41324007800e2bea098c6a30481001e0038075040a289c01986b1026246cca608c130b32134c79f4131800e01d40988bc1205e2e4a003c205144e04c45e081d5079e198c0ec800717264bb413e4007840a289c0038197073907660038bf70b22302410295bb144d07560038bf7040a289c0988bc10d462a6c0ea812903c207ec84587c50f3620542c88c090b0a2e4c0ec905883c30754094813103c22a6c1278205144e04c45e091711fae2e4a0eac13103c22a6c1028a27290a0d8c3cf879b0f261f1416181d525da0a841e9855a800f)) (q (ReplayFast.packedGroup 6 0x1c00c80290dee3e22047c3db2b2a00ca046c007005215d40198051144602342ca8bf3232e1504094943b089a01d4607825727f9023600380290aea00cc351811280e722d43e2953b25f100ce019800700521bdc2ba80a72a762b7c0038029065e01cc56982511dc101ce56f800700521bdc00c91a514a632fc0394029805202340038051044e2bda046c051011a001c047837f1779023607e808f011a030c03a809d116a21c46ee40fd811a001c06180750052006437c83a31f0e26342c98d95231a2892061c00701fa00a2047c02900a2023c0618b8f069e0234351810f2c160744511410f90e2030c046803319324352061c029000e030c07ec63f0afa084a061c09d011a01d405ec8b5131a1f14993409d8032001c1238f430139023e046832f03150236003802900a2301400c808d00ea0de4645408d80ca02345dc8257116a20e453b94e6811b00a40328365011a46346034029800e0dfc0148bb9017a023c03a8a0b0b2600cc2cd86a1166a1acc864866d177d023e00c80070506023a05ed4db000d029606192f8813b095c03a4029800e02741ef80a5005201943518241143e15f4a1d923700e900a604e8007014a01941a380bd0342257c04780190066043c3cd80fd276200a403a410f87be1e9c3e288711f8e04fc2058e2b26b20c1c07d859f057d03f604e80a51216019205ec0a5013a0f7c0478007081a1f143e3879b0f5201941a393b11f8e091c139879d04f201d2052c09d011e0f7c00380192a9a0cbc7ef93bf0f8a1e6c05280751e86091c4f840a58b5e578204ecb49017a2b04817898d164e14c46cd8b45026a08b2047c00706fe014457b805100662d346028bbd0b360ae2046c00716920e8c03e4051813a023c00380a700a202942ba812680a303f4047808d0796014400c812300e90296028808d0d5e023c07e83cb000e1be42f388151046092ca6380a481fb023c04e8bf50a6203f4603409d800e023c3ee808c811f181c04e808f1a8502760478111068e02743d388232a9e531c5df409d8d46014440a408f811e02343038007013a043c5128bbf02fa2e441a78ec507a640ac92987b0821f023404e86a300a22054438885f1042043c41c88230c0e326469c86872a8a0a4493c8b78813b0274046408f811e181c04686af00a2001c33c8c99025a0e5c04e811f0c0e3264028813b8d46551208fc08f000e181c028808d0d5e19e464c812d072e00641e7935d177e047c6c6412d800e00641e7935d18d6293c325960d2a8a363437c8142824f1a8c18941238d42076a08fc08d2c1a030403a408f811a0f3c3038019024e023c0918111023e03741ef8bbe822301440884123811e350208fc67704f601443038679298e31949324111969e3b1c05e40c3abc21f12052c3970179023604680a5065a101c02886070cf232647ce833b18d1029604680070cde101c303832f1d8a0cec1ef81b114c90286337949e811b02341bf8006811b2b7c540805101171a8c80a4051800e0dfc045808d15820144529809d95be19bc762832f25ca0f1c1a794af159902360468075011619bc06e8b591f0a04441f4882510761a1c19885af0a1613b429c87f3119a020a046c13b011601440038a5315a60284b0687311aad022e045813b01160d1c0288019000e023453a942b15020f7c66a866f209621c47ec81fb0f36091c1af8c5d035e45c44e6408d81160064003809d28560f1c9ae8033011a02944398825298e23fa052ccd5295a2ee2046c08b0142583404640a18032001c1e3935d285631fc6d1409d86ca006400380dd26fe371a046c2a900e9022e0288007011a29940458a81011e3dc40f0408f8032058c003408b80a2022c0468a7507b63b12046c08b003202347c48019011e027459389ed02fa3ef459a409d9ee2001a047cd95143e001c3ee808e811b022c00386f70df202346ca808f9b4605f41bd8a24811b001c37c86e90116023400386f90dee1ba46e4808f177216445da408f8cde1abc047408dac1a01d40608bbf0a022e42045c0510032001ca15808b150246941e386f7177216442c98bb5141602c40cb81ec811719bc35780071d8a0cbc34383d307c60f8441c883b106e210440c879b0efa20947b987cd27324ba497c80bd069e022c1af869100f701ec309408b8b62022c0d7808d0c2a0a7428a82c0811b0d3c03d800680a31abc00380510cde023404e80a108020cb405e944b069e0f4ca5a883b0efa01ecac140a18032001c04e942b011a19bc02882b7166a0d3c16b94b5049e20e441b81b50f1e3dcc5fe82c922120a840d983d3077a0f24505409d811a014404e866f000e18aca5a832b049e02f441c883b106e1e6c3be8f732b020d74ac1910916f20d1413983d327950276046866f0d5e001c04e94b5049e0d2c0da84e50252465c6e4408d811a19bc02886af000e2b04569809d15be00cc05094ad161e0192050c8750e1e52d204ec32d227d023600c800728562b7c028866f056e001c56094b5106e01cc7b992e90b620dca03dc2730f610146357827b0cde52d441d88370f5220947b994c50c2a4ba4348808d06d90066050809d00a201ec56f80190dce001c330866510ce4c6452989db01020dca050c07b00a22b7c197807b15de02740288adf003202843318acd00ea19b405c84110b2a0f4c4f289da8143006404e834f00f6) (q (ReplayFast.packedGroup 6 0x4dc436181b08393193cae941c5832e0f243ab8fc4814f416412380a7047901ce0e78073046204d40e29065109e20642a3844d258a3a720e2c0631a8901ce0399065109e206412385ef089a114c00392830bd61a443cd8857054506e6672800680e7073c2f38073037201cc32d9065109e20640e782b3048e08d493991f303d106e613682b280e7073c0dc8231048e419442788190bde113415a85e70a8215dc03941b9839e06e483281c9251616ac4278271103207141e781a100c60764962866d28da549c285843914c507264268f73109e09c40dc81cf00c607ac33681c928d907ae0f98bca837307141e3802b069e419442881eb037107ce60d8c2310c62e6a0f5c6a7040907a65cd95f515990766832884f0f5e1e6c5cd8acd03b22f2a0f0cb9920b22c0a0e7d5ad039d077e8f8821503bb0f3c0588665042d076e50391d5142d07469318ce2839f41944278acd038a199461941c5a0ca213c13881c50cda54140e4cfb72a4d07161a1865b072a3a741a185e70d8609a474a8651019f4dc44be403d987e1ac49bc8c57007a033c9588c4b0b3652420dac1850741033e0da908317c900f601e81b517c900f66be80cf2c3e30ac01e85311895033e067945f175d033e55c8b1f1df6315a01ec6fb038a469462b866d080e072401e8b7107a61acc41888750e1e4ab406788991fa100f637d821d007a0e1c17190bf0b9d07265f281c917ca2ae458f8c572bfe3bec5d741c9859e07165d78c57079a087458f866d137636bc2cc85a50b4e30fc4a486b1007a1bc41e98a70838759ac82e81850f321c4c2c541bb8d46217a0dac1bb080e003c0da83d307be070c5b841b5836a3f7a0e1c34f065e0f1c1de82a118ae19b4a5781a70d7e330c13894d70ba21a720ddc407239a06d420391cd1fbd06d662b87c31ee620c43588c3e832330fc34f80630cda1e1c36585af20d9062e33694390a62305a0bbc3c707ee339a0b1c663078e0d3c13182ad28c647cc13f415b87061324003412582c6001c0928535179d04960ad8bd102c62b8c0928bc302ee095c047877b0316475c134833b053e11b400384b10fa1062e0bb86f71a9a2df48c68bd482c7058c092cae302ee062c5e7815b00ea5454092418b8b222b8c0ad898d17a1056e0ad8bc302ee157c03a415b82b605de5eb8ae30316283c0bb8bc30462165412381ee82ef05dc5e88bd720ca0644427417797ae05dc02b81b18652088a0c5c17717ae062c0d8819917a106c65eb818b15c6509c54183cf0cca02c409a82168333015c02283a88317062c5e14191811e2b8a0c5c07502ef2f5c8ee8177289a11344d08bd110324b145ea404da0b24174123804c82ef4dc45eb89a117a24194427879b10322b8c118824729f9058e9b88bc282874dc4003412597a2095c0568125278a2f5a092c57509662f4412b8bd1195a02b2059ccd329164a52043d50300c9015e015818b274e050c0b1815d24e23e5c02b8e2504ce484404383cb024a03440bb80b31bf9062e9d381630286015c0ae80391c4a021c06a82af0307138c57c8588828705740a191d302c311d40038fcb1f4e05820a1c06302864e9c0b1824706261b2435389ef20dd050e0ae81630286018c0c1802b0d8658f435383cd048e085409a96472b6a151c132828f25de407436081eb062649d46a9414380560f340c1816302ba085409a8e991fca56d42a180b701aa0a9c2718142830705740b18247000e44d4b1d847507b25834a2f818300f2255c03e418388ea15ac365946f109a3dcc0aa833682c7057411e8d5119de18120aec02b2106018c32d815d02c6060c1b7806302ba060ca18865b13e62d9417b8b5e830735f432d81c50d4e058c0ae869f0d8a213c42688510f363dcca2f838506ee210c94a8abb1bae2eb20b1c15d0cb6001c0b18183031608c412381910ad658145b241918cb64fcca37418b813a05740b1865b16ca1ab44499065025221347b995071bae01f428889752a7a31220c1d61f056628a409a81f282c7058c0c1821d0df60f2c0ae9065109e1e6c0c8891b0252196c0c58b6e8323060c10e86fb0796073c17282b283170e4c9b041838df659020b1c15d0796227432d8231048e581487881ee82bb02740ae41438b12170472b413f9676001a09cc1dd25d104b6234847b1249049e29a80648247072c1d582ee817b095c05e411f889a360a00ed06510b21f344268f73109e1ebcad58fd3240a3fbc844801d03be0c0c07d85190f09044670c8138821f0c7c2cc819881fb0f24106935081870f7c3cc879b1ee61f148ef8e2a814f09ac7f691d2813b14d40034091878e4a1a047c257116902361b5823080eb14bc00340738462091c9f9933327d901461b2802a806712b400340298cda314a00cd3ef0eb64042003c007005208040148019000e02340478033141602445bc403380a200cc00380290dee15d408a809d00e601d2046c08d011f0144003803300521bdc04e8583022a01d4949918d177d02360468029000e3dc40198051013a2de42238b26811b023401980510052001c04e808f27623dc459a408f811a00cc003805100521bdc00c879f103a469454085750a820454226933100e9023600380291ee20144003803300521bdc00c808d00ea46941dc815f14c902360148327000d01460288bbd0052001c0288019011a02445c7808f152e) (ReplayFast.packedGroup 6 0x69c0458acc805b2b340008b77000216aca2f92b900362af2015cacd0d460202010c00118a200846224029800219b455e40278cc2119c082401d8cde00a2006ce251f2e0b12005c32b065e2a22000c001009a011400681a100150036026802b00021b0c00691f327560674046927127d208d484b803b1c22198c0e4400da0ca213c3cd80270002003400e808d00c61a9c1238117005a49d44ff8a5e801b000483a8001001a08e2026c0011342015a016d065109e1e6c5668531127a0782015c6c3004e00ac00086fd005a0f740d88663047a091c832884f0d3e05c440a91a513fd00b60138001009a151c2378007024e0004013928b005a08f4938918700564194427879b0d4e01342a3826f046611bc2fc847b009e3ff41238363001640fc19f81a10b2a36cc0d9805b193619e40958c20809b0004013928b005a08f47fe824724e200ac832884d1ee6213c3cd812900c20d8c4928065206e4fb48f3832105f900b601581b10001009e0138001011a0004026802b005a26841a9402da7d20004013802d009a468c7fe802b008a126433c806304ce08cc84b833b0362002c9db928b0b2a15dc7678d971e163b9c15d8aa0809b088437d804d251600b4000800b20ca213c3cd878f00a22b3402a832b049e0d8c0d982c880ab029c53e4051a0ca21347b9900328a1013600083c5251a08f43c485fb0df6175c7b08056805b0004b1e8027000200b4015906510b21f34428869f009a01440ed841f03622e6a028c255127a01145c1404d80560004832884f0f36013412a893d014e0114574404da0ca213c3cd8001014e2b32016c0010056082c0b196392291009e000802d009a001c6be802b034216ac0288063004d014611e824704aa24f42978bc915c2082caa88b7a804f08f412380270a5e2f2a013d06510b21f3442a877f0d4e0cbc97c870d07c2511c14f850d10da009a026d1a3000100b60cc8000804f01ac160400b80160034000401da6e2015c23a960f008a43a417f84df089500369b881b100ad002e9388001047a002c131914900022684000823d0016098c331824724e21b0c0038057008a43a400686790c9e574c1328fab003a02fc87280f70cde372a006d271004e0754a09400b800208f49f4824720ca213c3cd86a70016071481f8ffd04ce08cc00694130bf617e4237800700ae326c35f8117070219e4031801d00aa50248728ecb0b2212a415881e0803b03540c1400dab76002e000823d27d2091c0068057047240fc84b86bf23e6018c005804d0719002e000823d00c6091c9d7800b03dd00364d08000801741944268f73235658ac55d89d0800301cc01680010016290cb1589d280170004016800b02ba09a400e928b0b26162c2cc82310b1e137c2699065109e1e6c028800d0b1e093c1b18155036606ac27b8d5a80a349c40398ab7155a4f7c0448ab4803b00b4000800b04d208c40ae801d08ca54cca8390d309be05340b485d706710076005815d0002018c361801d012a3b8c2bb936f0c9a080c007401d800201cc3128c492c562ab2006d62b1599002e000802d00150006000802d001a15dc0008073005a0034566906500c61a7c5218851083e30a402682490cca26c44da88590f9a0adca998fbd17c639647ef801d00460f4c4ba8bac809b3734a0e400d80e6290c624807305ee30f2000c10f078e0e7c02685ab20ca21347b986a7056e00b4a2894b31062095419883250a1607940bb800107da2d540284001a0ca21543bf884f00e61ee43df87bb0ede1fec065853900de01ac000800d112e49a40674177a0ca21347b994510d4e20c40f2850b00e6127c297815d06ca0fb43dd80cb128243e44bf410fa0ca21347b986a7005a01cc087800702ba0d940bb892128a252cc41882550a560cc419282c682ef52cc18f802d009a043c003818b02ba2534a59831f04aa41944268f73109e09c403981771dae554433288d921ad062e832884d1ee61ba4a2885991a9d043e9b88231048e01cc0878a8b03de2b62087c231048e127c832884f0f3601cc82c89e100e626144bf81a8809b41944268f73005a01cc02694530c4a28c2067c261053501360168073133607ac51c83cb009a057424f81a8809b41944268f73296601cc49e8c47063e213c13886bf130a307c33290d705420c2a016c02d019e57fc087802d00e6062c566804d1759062e087802d1afa41944268f7300e61b0c0c8804d031601f20c8d065109a3dcc03986c300ca062ea298190809b419442787af0f3655440268392821f00b46be9065109a3dcc427879b28be064c1c281d900e62b34ac08ab6819f00b46be815d005a033c039815d021e31249b88a3a821f41944268f7303ba41944268f7328a252cc087818a83bb1a9c03986c31b9e20c42cc91b31a61062e039818a832701cc5d6962b14f500b6361800f005a05de0398acd04aa2b9a016c1f30056419442787af0f3601340f481dd02ee32ec0c9802d1bd9077636181dd03e505de3328129237e0d8c1238177055a4bda0f9c1f30d4e00ac83288590f9a0cbc386908907a627940f441f38d4e00ac832884d1ee6213c3cd836500e62f8c4a08bc715ce52cc49e883128a20c942978be103ca08dc003843107da41740948a1083d701cc624825517b107a60398bad04aa2e020eccabb2515066636193710331073e9b8809c8363)))) (q (q (ReplayFast.packedGroup 6 0x360c40b85991042162426992b7004104360959371000e069c00080ab004243a40f48679021a120c02b8191027209742cc9085191104363238f56815702ac9b88665021a13ec0038d4d034e04ac33780010c8e0a1c1e99371000e48e433c897508ee2caa055c0f7021a069c0558075234615cc94180011c7e11849bb811c815703dc08681a701560f4c0aa81570ae64a0c71f823a82af00040d3800702721664341415581ee069c33791a30cf2001c10090e90c9e3d5a055c11d0002468c00380210156057208ec287037233a2086c0f7021a04742b983a4823b001c086815701ee0474b1e815482af02042ca806082ab069c0aa859502e205f40a841558a5e051208ec0f70aee100a086d371000e19940d3810d033204ac000811d00410436010937101ee19947de8007034e043426992b7201a20b41ed882524260492086c58906e204342cc811f0001052e1fe81e1176d04ae23a954101ef03dc0ec943b23a605b49b8816081ef0764010866d000217549b8800701ee151c22685e9257a14d440b84d303263dcc2c486b123a103de0ec812b004200049388129025e04dc0a581ef0cca04148d2897505a21bf41e9923f23e6290435980f6829700840fa800104ba49cc40f87a3275904ae00081f303ea048e8c6802081ef03dc046411da42619ac54241058cca586a07bc5930089033e70b8e130a9a3d42065c453000d02fe1be92c1274a112204ace4b0dae3992045c11d000d01be1a4834700dd01de032966b00f900f605883cf004200f403e819900ee21c486a81dd0d7e45a40f6936f11d24e04a098195121a220a03bc81928261134962403d81620f3c01e806503220f6c78384f110c60c7c0fd88710f5e048a01ec3cf0a0100b62c88a6a8057019408b81710d6216442cd95ce804302fc010810500ee00ac045832f1dc100ae01e802b005a198c01080cb234a1bf4044c3c70cc60eca03bc03d005600b433180cb040601dc1e383b280ef16642c5818504062b34010810501160f6c01e802d2cd6490c61b403d805600b4010814b00ed00b6015802d007a05541e786650042052c376402d807a05549b8800700021a840108105019604ac04a808b07b60a1c9d281a7019e434c016808901ed00b600086a1004204ac04a808b020a0f6c05f86b11aca00b40d781c31599025604a80f70002008408283df246e2b3204ac021000204145668095011e0cbc3e28839273a1a1a04ac03d02aa00ac6a680210dfa48e49b880070002032c09c8089034d00f60008acd007a04ac4c685912b76033a01ec595131900ae01e812b0056055404a8021020a0cb456686a3049e324201ec02b02aa01d40af8001007a00840828095065a102c3e18f732212069c3e2879b005611bc9e38acd048e3f5c0ab91e70115057e01e8021020a0254196840b0f863dcc88481a70f8a1e6c01581550196215c067852f000e0444b22936f0252381c07b403d804204141ef80f707b6382c045402b80420414015812b007a0f6ca96808a807b057c01e8021020a0254196840b0f8a239c566415fa6e2001c2bb8535019d00ae01580cf0aee02540108105159a057c01ed43b000100ae04a802100560412000c00100790856000929681db0004076405f8002017a106c0012ac106de00081b681e3000407841a78002069a104c0011521081e000957c8407000473b4201800233220fac00127f107ce00091a083df000495a41eb8002331a0f4c0011a7d07860008b4283bb0004ab941db8002550a0ecc001147d075600089888393000447941c58002228a0d9c001135906c60008950835700042b841a980022d8a0ccc0011745064e0008c3883230004588418b80022e120c3c00117bd060e0008b5a82ef0004552417180022c1a0aec001183905560008c3082a300045e6414d800230920a2c001145d050e00089d482570004525412780022bb208bc00115b9043e0008ace820b00045f540f780022dda067c00118a1032e00089c6817f000462240a780022aca04dc001151902560008abc811b00045b5408b80022eca040c001173901ce0008a7e80df0004599406b800224ba033c00114e5018e0008a1880c30004504405780022aaa02ac00114c1014600089e6809f000451b4045800227e2010c001004201140288c3121f24ae40274051800201145258595009f2b34000804f131a00f2022c045298200040108045032e027c8d982191afa31442028ded2845013e00080210796198c7c68c51284600040108acd248658341e586631f1a4ae4351884304364c340108067008b00040228d7d18a2508cb0f8020808b00045d98a4b008a31440e08c44808b008487c8c36805b375c42f402180022b3455e8021007a09740168bb3131a0cac92f815109da12bc0a18c308043000402280210df60f348808c31009b14bc8d18006808b0084022800118a2164412d8c30808b00045668abd005a0c5c5d94021800201145258acd005a2ecc55e91e50f2600840758c308043000452584e5287615dc01040458002292c2ca92b924a230c2016c001005a31441e28abd159a1a8c1278045251a30c43c58a4b209a57fc5bb88b30136061a022c001159a2af412786a3007a54b4525832b1a16023c3c582a10ef630c48f9829f26e22ddc00384af028900b600083c5157a16aca2f92b9005a0fbc1ca940f0d7e) (q (ReplayFast.packedGroup 6 0x2be33581a6813f2cdc08e8cc480cf390c119915a80bf0e8c1e395af004a017c10591f3055a09b202fc3a323e60ab41f783c72b5e0e549298389004a0b2c9f4826d1bfe56d44524027827a0752012c089004a0fcc1e3819b0782008407290b90542034405c83550d361a649d5802f013e01342c7858b09a6009c7cd8000804f0c7423182a5225257b2012c089013e0f1c01380d301ce0cd41f882ab21f60ba405a802509c6162402f85a8804f009c841808880bf1bec11092fc804f027c044801700ce1a6434d8027015e0d3c06c92df00be058c08180c701d1058e34d8699129234b402f80c78d4601342c48599167a031a02fc0010042013426990bb272618f40f492d0804f058c0128067013e009c08180e9016a13840d982e8804f009c02f41038112459c010869b0d32027c1e380d9000205f48ad82e9020610bc1db858f0b16134c9c9859927be57540d3417d813e013415083bb02f9058e012808900ce005c1a783570d32027c4a484e10d4601342c4859902c6031e10881e92191017e0338357069e1a6404483c70cca02bc01284df0b1e16241dd905105d610944a48d2d02c6148487a81a703d219247ab845f01e2017a057cd4d0cca0d5c1e38923018e02bc4a482f109ba06ce1dd858e81b31a6c06c802720d6248a06cc69b06aa0d5c23181ea80cf005c03380d90002027c026898c81b3198c8ff920b08ea07aa033c021013e0f1c0d385db0d5e019c0d980010cc6008433686a3009a1a1c18f82eb054203620d9c1a70bb61abc66f820480cf20e441b82711ee6019a044c021011200042ea86a1013e0134423881d11d6005a044c017013e1a8c02683c70042022440a885f069e082c438882123fa069a044c017013e0134351881510e20f1c0109519250e1bf441883d32c5e02220d7c691068a1a340334121824200820d6c09d014d06ae04e8064835304740cac0f71a11064e6c8810d1909063e08e80f71905062608e80f7196d058e07392df05e903660d380d9004101e603c8064827b14c40d9413382ee05c477d808081fb006c04640d983d2427a06bd5bb015502de068820f031e4afa058c58b0b1e15042d2945a803f065c05880cd01ae036406d801f1f462552058c58f015602c47d183c90dda027c2c594410b8a072c3ae80a90786059449180d309be02da054c3c91c4602a426f88d5122d02c62d291b28157517c04fd5bb0792065c04f86650162401c37e8427190203f204fc0ab0042065c2c7858b013e134c2cc81628157065c1e486fd234a02ac1e082d903d902ae0cb83c907a604f415682d9076a072c0e680ab0b1e0084269900d034e1afc96d948f09c656a40998fb0827b0f4c010819707920f0c34c869b069e163c2c584d3272605941c8900d063218f40d3409f813e0f249d5858f0b164e4c85d948f0a3a00e42f193d90b0103f605880fd032e37b404f8219027a03a426e858c82fb163c2698f9a82cb0f241e183c103f247e20b1d3df034d0586315805482bf06a402b82750331055e037835e80b3016402a415580ea05c20a5c00104ae005c1044059997e016203fc49f00fd051e24f81aa828b127c244400788fe001a09cc481000d04b62508006825714ac003411d894e001a086c4a9000d0416257800681ef12c400340f18906001a064c565000d02e61e2824280bb01740b14005800a0eba055c3c72309005e65f80ab002e000401080c9017205c2064ccbf0156005c000802126f2211c33292d109a63eb480087268157013405589a5000d02ae0108017000214bc0608170802f02ac064801701e2082c08740f1878e05c4331831100423e3409381db277d005e0d380c9078e02ac0b886630042005c2988fbd00c9005e337812703b6005ca57834f021d03260558171062256ec61b80ab8392583c8e98105133901661038021022e0cf408780f70042045c0a3800100b215dc247405980b2008203cc53102e1016603c811700b203240284059840e01e465f811701e2043c055805901ef069c0eb947280b323940008abf24e21774903936f0d7e04b4133805907d607aa055c591015503c61a683e7074d03260e081908157073c0b84083a11631841764067a9ae47ec418404d81ee49c4055804d26de284c0338c3701ed0136033804d0b2a05c40c1834701ee419c094835f0f361f148418d3b02a10136033814501ee020c02680f08107019c07b8c3700a2013c35880ab0d7e0d3c06492070ba200044758021036e04ac40b406780ce4dc400380ab01ee15dca9992712c2e419c2a090d1023a4dbc24a84f7210622040a583fd03c205ac0b28e270105019e07b806724a20002033c02101ee019c0c88cbf0d62275c086412b9ee620840c4410d8baa17a495e881709a63dcc8e8858880cf00842ea80f724e20434a8c8067078e353491c9541089a11dc2f4892310360812033c0f7021a00842ea857720ce1504094844d0bd2207c3d193fb24fa019a08ec5771cb1043693880ab195603da041c05126e2001c09580010042175402781c509ca03dc2d581b701061144086881711d504363588f7310421bc4a93859f14c5020e35885d50bd24df43db88170a6e0c047b986f10106165a055c10d0156069c07b811d0cde468c0038139040205dc0aa81ad19fd05560d385db004104e607b804d023b069c000810d01ee055c941844d2686) (ReplayFast.packedGroup 6 0x3842007c1eb000e0004b0691d3009a04a400b836b048e334a003c01b000e003c0a8809b000211d409386a3003e01344218847043620a4387854706b6008409494d70cda50f41b1401f8036001c007815126e2000423a925b004d003e003801b003e16440c3809b001e56ec031401f8042001c00d809b001e018c09284e50d62049c35194910b32007c2c581b50315003e00d81270b2a47943c980ea800f000401291a300ea003c0268007000200948d181550d46211c3878177005204c40408183041602840d34025800e00044d081ea803f006c00f83c9015646cc0cb80b71ad202c42d285c30b1e4afc9ab80a901a60592007c001026a151c23780072b7607aa003c00108ea504c026800123a604a4a1d800706d605bc0b4824719a60154032805103fe020a003d2510003003c0008025134a0132000c001000e07aa000c01b018e00f4003802d00021a8402b804f07b656ec037804d00c2050a02bc00702a9013e003804580ea020201ec0172b7600b400086a1009a06ec37288431ee61f343d1881b009e00b400381bb208600044f5808101964b14010402d803600b4044818b024e00f40268007010e054201ec01b005a02240c58045000e00f409383490ae600040a881b1004212cc05881111faa0614034966b034e4dbc0f0403d8036049c00381510002032c0168089007a062a022c01b030e001c0a88591005a02240c58001024e0da43d1825720b100b6000801b000e054404d802d01ae062c02281870b220da43d18da1024d0116add802d8036026c000805f000f001c00d80450112015c016804d26e2000404e9503014d015e0168007009a4dc400086a1003601940288127032203240ff9218808b001c0269371000200847d6844d0a8e15040b7812f02da3fc47d3813e805b001c2bb804d000215042268044800f035c0038059002e001eadd802d26e2000401080c10002175406b800700ae0664039821500fa08340649413089a48a42f687ff0ab9015e1ed86a1282611349378057014e04ec35884f10b764102016d5bb01ae006c0c58349024a4dc40038001030e216c2cd802d013609741ae879f0f3220743fe868f29c2504a016c01b0fad001e01680070246000201ec14b101100b603c80d70002066401e802d034e03c40358573011a16642c5854322ba1722046c00100f2035c01e802d00d606640d380f1023e4a0a035c199034e03c49b880810d4201f40ee8fb2807b01e406b801b0332003c00081e1026a00f403e905b10e2215c0ef8080807b56ec03c402d800e000412b807901ae01ac00d818b001e000401680810cca56ec01e402d80f2035c003800100ea53fc272806b0d42210c70780d880571ac48e286f4800f001c00b8054800f01e4add807901ae045c00d812707b6064400080710d4200b4032802b0b2213c4783905b26e203ec0fe832310e204e4003825904e21fb426a80b8810f006c0148531030d01e6007804d004b009400040618dca1ed4421821b0346414a027c01b0112013c03086b107b6040a037c04d0d42006c912805f80c62ac40a8402dabc221c482d80868053373492e4027803602740c3400f801e006e8418027134a009c00d82e6804f006c02f8161004e00b402681eb004201640378029089a11d47d680008053013435186e50f4600842a3812906c204bc1238ff11aa2134c00092d104ba00a2016c01b00be009c03c809901b203f40c2802d02ba05340c19055210e446a016c01b01b21b8c02f8591005a023405383e7049e411207ed413079a3f6a076c13d0809036603e85910101026603c801b004e017c010805900de504c23a80010baa139422681a12a3217a411588172086057c29d81ad013a04ac12e8a63257501e6a09844d03d611d400080459f5a0082013c027009a587c0f540278036017c00b86a30dca1e8c012800102ae04a48e981ea804b263400b401b8156013400d80270cca51ec0228025048e3f2c87a8001089a0482022c02709be006c01383c509ba1994a3d835112460084055804d0b0200942c58247033a0994a5e8000804f008400d8017078a017c35180ab009a217c410881510e21b943d195190cda06bc01390c90b3216242c5819d004a134c123952706c2000409495b504c9006e00d80ab009a017c0e7806501fa029a00dc0ab00be006c35180788037013400d8099008a06440328cbf1f65011602686e50f2e03ac022409980ae029c0148fb280bf058435f809900be24aa04cc09901b2198c3308021026614c4032807d1df6029a06cc00101da01e4010918d01b102660b0936f021e07ac0b180991c21058e0b0936f072a058c35f8589027a395c2928021215209b40a58e7882c7043c0b095e503d5043e9b880ed08ea47242818395027d03b69b88651021e0e54076410f802e587c0be402d8322019408b802d021d006e00d817082c3058c4d0816082c705843278223210607aa0b0d083034e058400b816302fb01344c6800082c7420c0d38161002e02ac0d380010ba623ac0a58f85103e32d410641618002174c10481610bd63d2c40b881f009a3dcc3d180ab20b20834974413b8276029a09ec0e31fb904ee2cd8056808b01140a141039062008206cc07d0a62020200dc1770036060a063c089001d02e66c78020815f01d409d920b015d01a633584ed00d10116026801b0089))) (q (ReplayFast.packedGroup 6 0x26c30f8f23001a04e408480f0801b023c07d861f1e46188400180b901061ba4373809b02ca3bc4078800d05223a42052d59d19624ea2047c08f1e5e2be409e8107014a54d2058c08d0039023e08d8679024205b4068812d015a023c0468b04811f16642cd80650162311c047958f0f8a3f7a096c1210cf2166409d830f2b2103460b6849b1e4604b40688f3122c23c72090c6792a69046e33c866f1e65045e145828d00723d6a086cf3300663c82083c13d12e1005608280f1002a06547914105820a00cc07b8d06820b3c740828d0c81e304740868d0c81a704d40a840d181a23434082810d1e3a436479140d1806603dc08e8d0721b2342201ecf19007a055204fc0a9013d033e08380d701fa020c98b90e5236102ee07b8cf480d301a407b811d1a2d01a668c810d1e750176727811d1c9500c602e810901e2035406880d3007200d40188023000e150c2d491a90b16067c0b589230176062c07d80e3024e0a34374806902ce4aba05dc039004600c401a80d12352035407880070b52162c0cf89230b121504a2e80350062008c32589791f31027e0f1813f02aa033c7aa405d813e00e40188023024201a4078805d023254dc140405d804600c408b8121013e00e4034805d01e250ec05d4117822e192c08d41218236045c3258127004600c401a89590242027a02ec1170236027c01880230c96026402e812700d5046e08b808a813f045c045809f022e192c23a80d50072125c0ad409f804600e4018809f124a030406a8117092e00d40ad903b2229027e06880d50072045c24b80f1006a027c0a785a900c2046c2db8000813f03c40034001813e03dc0868000823f047c0c981a51c5a043465c411f831e06940c44117806200d401189790172035406980391fee19fc08f40f18072035424a80f1020e0354069867f006a00c4011808b12f2045a078c0f12876087c083815b01aa1ef4a2d85888237046c692811d1a55046e07b810d1e9d03c632580d501a600d40188023017225e49b792df0cfe046a030c0a902ae13fc015403ba4e200ec491806101e104962fc917e81d70494075929b26d106668858540812b2a8c174404d809a525a000c0950001065e0268ce6813f027c00040bf809a02fa0c8c04d03a1002e026800a82330464000418b842600020c3c04d23ad045608a800083073df4000417f809a54920bec04d253d05de0268a8682e7183c0004171809a11b20b7c04d05bd05b602690c082d301348404167809a07c20b2ca1d0001058e812800082c339bc000415f809a241a0aec04d233d055e02691b682ab01343174151809a3aaa0a6c7530001052e02689e88287013459f413f809a2cc209dc04d192504e602690ae826701349604131809a3b4a095c04d1cd9049e026952a824b54540004123809a2832090d3e50001047e84a800082374e2c0004117a5aa0002089d35d000104463808000821f013483f41039fea000207ecfc1000103ee7cf800081e301341e840eb8afe0002071c6e10001037636c800081b31b4c00040d78dee0002065c6cf0001031e366800081831af400040b98d76000205bc579000102c60268bda815f013450a40ab809a2f12054c04d07f9029e0268224814b01341a040a18c7e000204dc64300010266026833a811b191400040898dae0002043c6df0001020e36e800081031b54000407d809a44ea03dc399000101e67ca80d5222d01ce026812480df007412b8cbe801b0034134406b807201a649182ad2055018e000854108c20af40e990ca80c31504234943b1c7e150c33182631d1e0f1c9b5405fa252046a02cc57d0001015ea6d800080a33ffc2a040198002014402b85750032150ca1d82cd02ce3d7202bc01903550146028801906250146028801900aa19e48958cbf000201642ba805680b3000430d8f7c80af015c7a9810d1a5d015e07b811d1a510156838800080a30064189804f80021aec780857d1eba059c8334019800215e400c80510002015402785790a82118471f855f00324dc402b8b1b27d6238c337832f1d8a249434383d3107220ec40a88250d1201ea02bc00100aa15e42a0844d26e21a8402b85e5014a044c0ff806480af00046b18d8327da16648234055809a00042bc8541089a157c9b88ae115ce2ba42ca8d6280a3190c10940198002013400c812511960144574951500ca070456880010d7615e42a185411c7e1184097891080a30004026937115c216542af8ae70af215042268d62803300649b88ac30b2a0c44000855f15921a8440a88710dee54545658b3921b5006600085790032019437b951d2a9900660008579164216642c58543030a04a400c404f8d5e1ac4056404d86fe0002022c28d0516038c01a814e807b380c79b854d1e6500b6001817f262215349e6402b815a03745ae402986ce3b7c9888172804f1bbc77940259946342402080218a9e02b200fcd051d160a5c774401b80ea307a00bc16b0115003e00086d90d76022a003cf5d0003001c00b86a3003602240008021001e58348e9804d02522054336925d10721a1c197818a801f001c00b800f0036022400f818b004a0134014401f803e0134012d5bb001d007e0078001000e468c00d8089008a001c00b86a310be410c40a88710042000433183db24fe56ac0c2802b015e0572007d2770002001c007846f22a2) (q (ReplayFast.packedGroup 6 0x2647c2800b1cf6094c760400d8332148c290815d022e000c04c800d011a038c04386e70d2e17f4062956e801b0034001826901c24a54099837d07be16cc78a4005800603040b18087001a023413480050cf212dc0cc85210a92034c03a837d00223a5a002c0030182021c046826902c602640028013003a3bcc749832f026500760b1813d0b5206340fb81608027000c134800d013216cc1be8e8d011e39ea002c1630006026400284d300b9001633c80e501aa039c06d8527000a4dc46cf854108c247a2002c16300060304043808d01061ba43738099281e04641e983b10026007c002801c803f000c1348c6b017e3a5a008c66f05a5000e00180c10022020c37386e902be007c70880570046347a00fc00326e20046060808302c6007c0044003802201040148021000603940b6814f199e55bc0468cba800700940108029002200e4013802d02d204ac0a78037093a00bc001936301e604fa017c021005a05a40148ca7021e48040b782db00f2162a016c027004a00840148041002200e4667802d2ade1274046802f197601b4340402f800603d4019813e804f0094010920100820f1ca3483bf06aa3842012c021240200a40ae8127131602a404b8fbe804300a40208039002200840ae910d00fa000cace802d093a00cc01280ad052a4dca010c021007219e2010c0390042009c0cc402daade333c0468a28804f008401480d501ca009c02b8044804f148402a4021805200440018039004200bc0169591004e0092016c03d01ca035401780110072010401680290a3a010ca608045814e329a021c3c701ae020c34c902b0226004416a8cce807b004401c8041005a0f1ca348029007a035c041869920560efc155804301d2087c2e7404383ce060201ec02f002200e400180210052003401280270f7a0602013c043052a009a017c011007201040168003005205a40b6803d11fa40ac34c808301ae00342d48025010e0a4c04680e105ba00ba01ec1690216329a017c16d02d223f4815869906aa020c136817c8053010401c8011008a05a40b6812b021205fc47e8029005e00f4016902b0d320d54041808702fa0234987403d808a05b401c8198805b000c0108155027e2234016808d0b323e140a140219bf626a478880211e2500be0148045021205b40b488fd02fe00e4095831f0022000c15b8153240205640a781c71aba00dc017814b093a3b747238f19135236ec6c08049015e03bc02393bf20f500a6022813b05c20b8c03c80292402162a014c04502d205b409d82e105c601e408488fd02fe00e40958011005245840628087013e1a64815402980824dc4020804505ba05340378087097e0424029816902da04ec17082e300f204440bf80390256564447e801100060adcb08804b0782018401e85b30cda00a2037c04505ba00e4095816902fe05b409d82e105c601e4070810911fa1a64815806f007901e6089813c80eb16f42d98e50809748040de81bf02f1011602080450096010407186e70dd20bcc080805326e2015c05a404b80824dc402580e30dd24a14020808500ea08d4708407581c61ba43738057071d012e0208045898a1502020c0390082011400480fd0c96198c0678182808b01e47cb964d0106038c34b831d0c95010600a8039817203ec04d808300ea007e0b6807901a2041488b81a88023012c0088f250072007c05c8165010609148ad401f8096004401c8f2501260a2c80b8cb1022e3854022802322b601ac0718041003e3ccc0528e911e2632fc7128257011a050a020cf291dda3a347888cbf052e095c6848143011a389200fc041197e02ac745801f04ae02c471240ab8cde04fa020cf190082380a008c04b002200e60b4816d214d004602580110182020c37486e7010e058c01c806680230304043816324a6004404d8008809702ac06081630106021c00686e70dd2012c929809b0c4e002409881a880970bc4177804b061a493c970809b035102ae79282290172059404186e70dd20524033407982da03c203ac0b901f6026c041807181ae002202ed371002501062a781548073023400440338006010c020860d25e50076046800300ba144c01c8033087618340a287db0fd2136c4e084d50ca613a46da801c807312fc29085a90f7a55c2002c05d05120a340118039047e03040024013801a002402e803300e201d407f8509015602ec00182f9019a2be40838f2d01da147403c85a9002607dc70140cd8cf23cda05dc0bb027a0c6c79b40bb80ba0a2401c86791e5a523c79b40ab801a002402e803300e21a1403a4079801a3944726813d0a3a161c0c685a91c3a391c0fb81611bb20a342a78865000501d67778ef30a3a2be40768107031a16a471d8ef71dd207dc18480131bd501c601980710012017400685150a9602b403985b3182a14cc76283e103ca0a1202ec09b01f500ce77680090d0a3c9c794809b0cf1002600680bb019a04740048033262e01e402e8eed0b7a01d419780aa806702ec0068009023a00cc78d8eeb246a1a1408640cd8176389400680cd0282047405d80cd001a00cc78d40cdac9603340188e58817702ec00ac015011502ee07d800d0236187c05d80f71b0d046e0d4800c811f152c0c3400d801a54d404780fb013602e4041816d01a203c60848f971c4a05f2068c0f1213a0412006c08f01f6) (ReplayFast.packedGroup 5 0x28001000602e400340038006000400585891d92002405b84ce80130004004400b8002002400080b72535002602c808a800f016406e400180060054003800d003a0004002800926e2002c0c88e11004600d403582ad2db2003c7d480630021003e09a800f02f50046006812700fa0252004c0110306027400a8007001a002c00080050a8604d40948d4d00ca22c400d948b068e45dc8d5400780020014048800a80070164010854280030034008800100ae0b9a000c059000a000406e80b9000500062a080010152150c02f802100d100062a0801d000e055406492710a86017c1ac8021024a04d4097899d1fe2052c0188ff70146002463e811f00010026003859b01bd001e004800702ad00260088183001201cc5ae8065000a005c01540098022060c054800900b2060c2c58543030a04a400940098b321ac437a88710f360c1409480088027396c03b40058dd21b9c002815f0015001600580051c22008c00293710dd2006437389a51a3d001600686e9003e006437380130016057c01480251c92009c0029221288900a600f80130007000c2a140278dce1ba4006800b02be007c00c8013004a39240028638804b007c37389a12696574c0b940178206004402c81150b9e027481084468007005c001402182d6000a00fc0d90005007606580028033031c00140158112000a009c081000500460018175001f4cb4001400d80f6000a005c00300b20044005854902d6056a005c003001611ec234800d0be217d406c80cb00b2150c376812f026a00ec34e400b8006003406c800b00b201ec007929502660df4add8449018628b400c400f801e003432590b30016004c027804c80270044007805901323a0c08e8e808023000c007800d0016016403d809900a2187c0508269002244a488b8055009a0df40ae8e851d121bbc73e401180b21502007c00d0e8e002c003804d013201644d0826906fa3a0c0a388050e3633349b880f900fe00fc6b589a500b5001e0018059265a001a006c003001a003c833816b01d5003e00689a100160df40268170801b01642a1854124e2017c00180590a8204dc097816b00f6003c00b80c70c662422005c057039e02744d0800902520034298800a801b000c2d5807b0166048c05e93f2801700644ee400980b2150a001c0590005001637486e71e4a019c1869005032d000e0018005017203ec04d8083013201c2002c0050006002c04c80088017150407e80d7000a005498b87e4800b001400680fd011a002c06b951c801b00144d0800d0026002e00182690132002c0bb8e7b252a5534099400b8006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37930 : (runProg 6 (evenMask 217) (s37930,get4 s37930 0) p37930).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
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
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6625 := (m.poolC false [33, 54] [57] 0 0 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h52 h54 h56 h63 h64 h76 h84 h90 h106 h107 h109 h110 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s37930 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3722,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z779 u12 12),Z4972,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1603 u127 127),(R Z5678 u107 107),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2610 u122 122),(R (R Z7255 u28 28) u52 52),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u76 Z178 76),(R Z4058 u90 90),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z956,Z5235,Z956,Z956⟩,⟨Z1770,Z6723,Z1770,Z1770⟩,⟨(R (R Z2876 u120 120) u127 127),Z7515,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4324,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1143 7),(R Z5367 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1975 u110 110),(R Z6837 u52 52),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3319,Z7708,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z597 76),Z4535,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1381,Z5515,Z1381,Z1381⟩,⟨(R u76 Z2286 76),(R Z6992 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3784,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z803 76),Z4996,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1646,Z5733,Z1646,Z1646⟩,⟨Z2646,(R Z7322 u28 28),Z2646,Z2646⟩⟩,⟨⟨Z269,(R Z4107 u117 117),Z269,Z269⟩,⟨Z1023,Z5263,Z1023,Z1023⟩,⟨(R u40 Z1819 40),Z6753,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7568 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4397,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u20 Z1183 20),(R (R Z5408 u90 90) u117 117),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u71 Z2021 71),(R Z6861 u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3373,(R Z7747 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z652,Z4654,Z652,Z652⟩,⟨Z1458,(R Z5554 u107 107),Z1458,Z1458⟩,⟨(R u63 Z2420 63),(R Z7072 u28 28),(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3832,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z854 65),Z5042,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1692 65),(R (R Z5807 u107 107) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2695,Z7437,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z309 7),Z4247,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1097 u30 30),(R Z5315 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1858,(R Z6783 u28 28),Z1858,Z1858⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7603 u52 52),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R Z514 u12 12),Z4445,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5439 u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R (R u106 (R Z2183 u105 105) 106) u110 110) u122 122),Z6890,(R (R (R u106 (R Z2183 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2183 u105 105) 106) u110 110) u122 122)⟩,⟨Z3422,Z7791,Z3422,Z3422⟩⟩,⟨⟨Z686,Z4703,Z686,Z686⟩,⟨(R Z1497 u125 125),Z5596,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2486,(R (R Z7135 u28 28) u52 52),Z2486,Z2486⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3874,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z889,(R Z5206 u90 90),Z889,Z889⟩,⟨(R u106 Z1740 106),(R Z6309 u28 28),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u126 Z2815 126),Z7464,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4291 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1116,(R Z5341 u90 90),Z1116,Z1116⟩,⟨(R u109 Z1908 109),Z6810,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R Z3123 u122 122),(R (R Z7650 u28 28) u52 52),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u76 Z581 76),Z4486,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1312 u28 28),(R Z5476 u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2213,Z6931,Z2213,Z2213⟩,Z3456⟩,⟨⟨(R u7 Z722 7),(R Z4946 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u63 Z1562 63),Z5638,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u121 Z2542 121),Z7216,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3742,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z783 u12 12),Z4977,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1614,Z5691,Z1614,Z1614⟩,⟨Z2625,Z7262,Z2625,Z2625⟩⟩,⟨⟨Z194,Z4071,Z194,Z194⟩,⟨(R Z966 u84 84),Z5242,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1788,Z6731,Z1788,Z1788⟩,⟨(R u57 Z2935 57),Z7521,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4346,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1149 7),(R (R Z5383 u90 90) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z6841 u28 28),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z3326,Z7717,Z3326,Z3326⟩⟩,⟨⟨(R Z621 u45 45),Z4548,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1388,(R Z5523 u107 107),Z1388,Z1388⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R Z6999 u28 28) u52 52),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3801,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z814 1),Z5006,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1653,(R Z5739 u117 117),Z1653,Z1653⟩,⟨Z2651,(R Z7355 u28 28),Z2651,Z2651⟩⟩,⟨⟨Z288,(R Z4189 u90 90),Z288,Z288⟩,⟨Z1049,(R Z5280 u107 107),Z1049,Z1049⟩,⟨(R u40 Z1825 40),Z6758,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u57 Z3020 57),Z7581,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z440,(R Z4407 u117 117),Z440,Z440⟩,⟨(R u20 Z1193 20),Z5420,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u40 Z2035 40),Z6868,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z3380,(R Z7753 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z657,Z4666,Z657,Z657⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5568 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2452 u107 107) u127 127),Z7084,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3840,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z866 20),Z5049,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u65 Z1704 65),(R Z5839 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7445 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4263 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5321 u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1866 u104 104),Z6790,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7615,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z519,(R Z4454 u117 117),Z519,Z519⟩,⟨(R u57 Z1242 57),Z5447,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6894,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3428,Z7802,Z3428,Z3428⟩⟩,⟨⟨(R Z701 u110 110),(R Z4921 u90 90),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u126 Z1536 126),Z5603,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2502 u104 104) u110 110),Z7148,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,Z3617⟩⟩,⟨⟨⟨Z88,Z3878,Z88,Z88⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5213 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u106 Z1746 106),Z6529,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2825,(R Z7472 u52 52),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4298 u90 90) u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1123,(R Z5347 u90 90),Z1123,Z1123⟩,⟨(R u40 Z1926 40),Z6815,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u126 Z3203 126),(R Z7688 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z585 76),Z4491,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1363 u28 28),(R Z5490 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2250,Z6945,Z2250,Z2250⟩,Z3471⟩,⟨⟨(R u71 Z736 71),Z4952,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u63 Z1571 63),Z5645,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R Z2581 u52 52) u54 54),Z7231,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3760,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z790 76),Z4984,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1633,Z5700,Z1633,Z1633⟩,⟨(R Z2634 u52 52),Z7275,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4079,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z971 20),(R Z5249 u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1794,Z6741,Z1794,Z1794⟩,⟨(R u57 Z2946 57),(R Z7527 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4362,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1165 71),(R (R Z5388 u90 90) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1992 7),(R (R Z6846 u28 28) u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3339,(R Z7734 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u109 Z629 109),(R Z4602 u107 107),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1392,(R Z5528 u117 117),Z1392,Z1392⟩,⟨(R u62 Z2362 62),Z7018,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3808,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z830 1),(R Z5023 u107 107),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1657,(R Z5748 u117 117),Z1657,Z1657⟩,⟨Z2658,Z7404,Z2658,Z2658⟩⟩,⟨⟨Z293,Z4206,Z293,Z293⟩,⟨(R Z1072 u117 117),(R Z5294 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u40 Z1836 40),Z6766,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7588 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u106 Z473 106),Z4422,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u56 (R u20 Z1201 20) 56),Z5426,(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u56 (R u40 Z2044 40) 56),Z6882,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨Z3386,(R (R Z7764 u28 28) u52 52),Z3386,Z3386⟩⟩,⟨⟨Z667,(R Z4677 u117 117),Z667,Z667⟩,⟨Z1476,Z5579,Z1476,Z1476⟩,⟨Z2458,Z7104,Z2458,Z2458⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z876 20),(R Z5195 u90 90),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1715,(R Z5848 u117 117),Z1715,Z1715⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7450 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4267 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1107,(R Z5327 u90 90),Z1107,Z1107⟩,⟨(R Z1870 u104 104),Z6798,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z3114,Z7629,Z3114,Z3114⟩⟩,⟨⟨(R u76 Z573 76),Z4464,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u121 Z1276 121),Z5452,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2200,(R Z6899 u52 52),Z2200,Z2200⟩,⟨Z3445,(R Z7828 u52 52),Z3445,Z3445⟩⟩,⟨⟨Z705,Z4930,Z705,Z705⟩,⟨(R Z1547 u90 90),(R Z5619 u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2507,(R Z7156 u52 52),Z2507,Z2507⟩,Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3882,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5218 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u106 Z1753 106),Z6705,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u56 Z2831 56),Z7490,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4307 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1127,(R (R Z5354 u90 90) u107 107),Z1127,Z1127⟩,⟨(R u40 Z1939 40),Z6821,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7693 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z589 76),Z4495,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1370,Z5497,Z1370,Z1370⟩,⟨(R (R Z2268 u12 12) u42 42),Z6964,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,Z3498⟩,⟨⟨(R u71 Z745 71),Z4959,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1581,Z5657,Z1581,Z1581⟩,⟨Z2589,Z7241,Z2589,Z2589⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3776,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z798,Z4989,Z798,Z798⟩,⟨Z1640,(R Z5720 u107 107),Z1640,Z1640⟩,⟨Z2642,Z7289,Z2642,Z2642⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4102,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z5254 u117 117),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R Z1815 u107 107),Z6749,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2957 121),Z7548,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4386 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1172 71),(R Z5401 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1997 7),Z6852,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3353,(R Z7740 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z637,(R Z4615 u107 107),Z637,Z637⟩,⟨(R u76 Z1430 76),Z5537,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2401,(R Z7036 u52 52),Z2401,Z2401⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3827,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z847 65),Z5036,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1666 1),(R Z5800 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2663,Z7427,Z2663,Z2663⟩⟩,⟨⟨Z297,Z4229,Z297,Z297⟩,⟨Z1077,Z5301,Z1077,Z1077⟩,⟨Z1848,Z6775,Z1848,Z1848⟩,⟨(R u57 Z3034 57),(R Z7593 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u106 Z484 106),(R Z4434 u107 107),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R Z1229 u84 84),(R Z5434 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u40 Z2052 40),Z6886,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z3413,(R (R Z7768 u28 28) u52 52),Z3413,Z3413⟩⟩,⟨⟨(R Z677 u30 30),Z4687,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1487,Z5591,Z1487,Z1487⟩,⟨(R u40 Z2465 40),(R Z7126 u52 52),(R u40 Z2465 40),(R u40 Z2465 40)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3864,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z880 20),(R Z5201 u90 90),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1735,(R Z5864 u117 117),Z1735,Z1735⟩,⟨(R (R Z2740 u54 54) u61 61),Z7454,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4286 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1112,(R Z5334 u90 90),Z1112,Z1112⟩,⟨(R Z1895 u45 45),Z6806,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R Z3118 u122 122),Z7636,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4478 u107 107),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1282 u90 90),(R Z5460 u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2208,Z6916,Z2208,Z2208⟩,⟨Z3451,(R Z7849 u52 52),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z714 7),(R Z4939 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1556,Z5632,Z1556,Z1556⟩,⟨(R u57 Z2516 57),(R Z7192 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3886,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z924 20),Z5228,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1757,Z6716,Z1757,Z1757⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7502 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4319,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u7 Z1135 7),(R (R Z5359 u90 90) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1969,Z6831,Z1969,Z1969⟩,⟨(R u126 Z3303 126),Z7698,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z593 76),Z4506,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1376,Z5509,Z1376,Z1376⟩,⟨(R u106 Z2282 106),Z6984,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3505⟩,⟨⟨(R u71 Z751 71),Z4964,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1591,(R Z5673 u107 107),Z1591,Z1591⟩,⟨Z2602,Z7247,Z2602,Z2602⟩,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3727,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z780 u12 12),Z4973,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1604 u127 127),Z5687,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2611 u122 122),(R Z7256 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u76 Z182 76),Z4062,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z958,(R Z5238 u107 107),Z958,Z958⟩,⟨Z1773,Z6724,Z1773,Z1773⟩,⟨(R (R Z2877 u117 117) u127 127),Z7518,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z362 71),Z4326,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1145 7),(R Z5368 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z1976 u104 104) u110 110),Z6838,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3321,Z7712,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z598 76),(R Z4539 u117 117),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1384,Z5516,Z1384,Z1384⟩,⟨(R u76 Z2287 76),(R Z6993 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3786,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z804,Z4997,Z804,Z804⟩,⟨Z1649,(R Z5734 u117 117),Z1649,Z1649⟩,⟨Z2647,Z7325,Z2647,Z2647⟩⟩,⟨⟨Z270,Z4113,Z270,Z270⟩,⟨Z1032,(R Z5264 u117 117),Z1032,Z1032⟩,⟨Z1820,(R Z6754 u28 28),Z1820,Z1820⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7578 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4398,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1184,(R Z5410 u90 90),Z1184,Z1184⟩,⟨(R u71 Z2022 71),Z6865,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3375,(R Z7750 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z653,Z4655,Z653,Z653⟩,⟨Z1461,(R Z5557 u107 107),Z1461,Z1461⟩,⟨(R Z2423 u45 45),Z7074,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3833,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z856 65),(R Z5043 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1695 65),(R Z5809 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2700,Z7440,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z312 7),(R Z4254 u90 90),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5316 u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1859,Z6785,Z1859,Z1859⟩,⟨Z3071,Z7605,Z3071,Z3071⟩⟩,⟨⟨(R Z515 u12 12),Z4446,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5441,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122),(R Z6891 u28 28),(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122)⟩,⟨Z3424,(R Z7792 u52 52),Z3424,Z3424⟩⟩,⟨⟨Z689,Z4704,Z689,Z689⟩,⟨(R Z1498 u125 125),(R Z5599 u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2487,(R Z7136 u28 28),Z2487,Z2487⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z897,Z5208,Z897,Z897⟩,⟨Z1741,(R Z6409 u28 28),Z1741,Z1741⟩,⟨(R u126 Z2816 126),Z7467,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4292 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1118,(R (R Z5343 u90 90) u107 107),Z1118,Z1118⟩,⟨(R Z1920 u117 117),Z6811,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z3189 62),Z7672,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u76 Z582 76),Z4488,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5479 u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2242,Z6935,Z2242,Z2242⟩,Z3458⟩,⟨⟨(R u7 Z723 7),(R Z4947 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u63 Z1563 63),(R Z5639 u117 117),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u121 Z2547 121),(R Z7217 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3754,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z784 u12 12),Z4979,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5694 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2629,Z7264,Z2629,Z2629⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4073,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z967 u84 84),(R Z5243 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1790,Z6733,Z1790,Z1790⟩,⟨(R u57 Z2939 57),(R Z7522 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4350,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1158 71),(R (R Z5384 u90 90) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z6842 u28 28),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z3328,(R Z7728 u52 52),Z3328,Z3328⟩⟩,⟨⟨(R Z623 u45 45),(R Z4594 u107 107),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1389,Z5525,Z1389,Z1389⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R Z7000 u28 28),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3803,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z817 1),Z5007,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1654,Z5741,Z1654,Z1654⟩,⟨Z2652,Z7370,Z2652,Z2652⟩⟩,⟨⟨Z289,(R Z4191 u90 90),Z289,Z289⟩,⟨Z1051,(R Z5283 u107 107),Z1051,Z1051⟩,⟨Z1827,Z6760,Z1827,Z1827⟩,⟨(R u57 Z3021 57),Z7584,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z461 u12 12),Z4414,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5422 u107 107),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u56 (R u40 Z2036 40) 56),Z6878,(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨Z3382,(R (R Z7757 u28 28) u52 52),Z3382,Z3382⟩⟩,⟨⟨Z659,Z4667,Z659,Z659⟩,⟨(R (R Z1471 u30 30) u61 61),Z5570,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2454,Z7088,Z2454,Z2454⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z868 20),(R Z5052 u117 117),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R Z1706 u105 105),Z5841,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7446 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4264 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1103,(R Z5322 u90 90),Z1103,Z1103⟩,⟨(R Z1867 u104 104),(R Z6791 u52 52),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7616 u52 52),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4455 u117 117),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u57 Z1245 57),Z5448,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2194,Z6895,Z2194,Z2194⟩,⟨Z3430,(R Z7813 u52 52),Z3430,Z3430⟩⟩,⟨⟨(R Z702 u110 110),Z4922,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u126 Z1541 126),(R Z5604 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2503 u110 110),Z7151,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3618⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3879,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z913 u84 84),Z5215,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u106 Z1749 106),(R Z6565 u28 28),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u56 Z2826 56),Z7473,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z334,(R (R Z4299 u90 90) u117 117),Z334,Z334⟩,⟨Z1124,(R (R Z5348 u90 90) u117 117),Z1124,Z1124⟩,⟨(R u40 Z1928 40),(R Z6816 u52 52),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u126 Z3208 126),(R Z7689 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z586 76),Z4492,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1364 u28 28),Z5492,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2259,Z6948,Z2259,Z2259⟩,Z3472⟩,⟨⟨(R u71 Z739 71),Z4953,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u63 Z1572 63),(R Z5648 u117 117),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z7238 u28 28),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3762,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z795 76),Z4985,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1634,(R Z5703 u117 117),Z1634,Z1634⟩,⟨(R Z2635 u52 52),(R Z7276 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4086 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z973 20),Z5251,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1797,Z6744,Z1797,Z1797⟩,⟨(R u57 Z2947 57),(R Z7528 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4363,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1167 71),(R Z5397 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1993 7),(R Z6847 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3341,(R Z7737 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z631,(R Z4604 u107 107),Z631,Z631⟩,⟨Z1393,Z5530,Z1393,Z1393⟩,⟨(R u62 Z2364 62),(R Z7020 u52 52),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3809,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z840 65),(R Z5024 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1658,(R Z5796 u107 107),Z1658,Z1658⟩,⟨Z2660,(R Z7413 u28 28),Z2660,Z2660⟩⟩,⟨⟨Z294,Z4209,Z294,Z294⟩,⟨(R Z1073 u117 117),Z5296,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1842 u52 52),Z6768,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7589 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u76 Z477 76),Z4423,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u56 Z1202 56),Z5429,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u56 (R u40 Z2046 40) 56),(R Z6883 u52 52),(R u56 (R u40 Z2046 40) 56),(R u56 (R u40 Z2046 40) 56)⟩,⟨Z3388,(R Z7765 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z670,(R Z4679 u117 117),Z670,Z670⟩,⟨Z1481,(R Z5582 u117 117),Z1481,Z1481⟩,⟨(R u40 Z2459 40),Z7119,(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z877 20),(R Z5196 u90 90),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1724,(R Z5853 u117 117),Z1724,Z1724⟩,⟨Z2731,(R (R Z7451 u28 28) u52 52),Z2731,Z2731⟩⟩,⟨⟨(R u71 Z321 71),(R Z4271 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1108,(R Z5328 u90 90),Z1108,Z1108⟩,⟨Z1871,Z6799,Z1871,Z1871⟩,⟨Z3115,(R Z7630 u52 52),Z3115,Z3115⟩⟩,⟨⟨(R u76 Z574 76),Z4469,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u121 Z1277 121),(R Z5455 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2204,Z6900,Z2204,Z2204⟩,⟨Z3446,Z7829,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z707 7),Z4931,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1553,(R Z5620 u107 107),Z1553,Z1553⟩,⟨(R u57 Z2509 57),Z7157,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3883,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z917,Z5220,Z917,Z917⟩,⟨Z1754,Z6713,Z1754,Z1754⟩,⟨(R u56 Z2832 56),(R Z7491 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4308 u90 90),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1128,(R Z5356 u90 90),Z1128,Z1128⟩,⟨(R Z1949 u54 54),Z6822,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7694 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4497 u117 117),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1372,(R Z5499 u117 117),Z1372,Z1372⟩,⟨(R u106 Z2279 106),(R Z6969 u52 52),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3500⟩,⟨⟨(R u71 Z746 71),Z4960,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1582,Z5658,Z1582,Z1582⟩,⟨Z2596,Z7242,Z2596,Z2596⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3778,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z799,Z4991,Z799,Z799⟩,⟨Z1641,(R (R Z5721 u107 107) u117 117),Z1641,Z1641⟩,⟨Z2643,(R Z7292 u52 52),Z2643,Z2643⟩⟩,⟨⟨Z247,Z4103,Z247,Z247⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z5256,(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R Z1816 u107 107),Z6750,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2962 121),(R Z7550 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4394,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1174 71),(R Z5403 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2016 71),Z6856,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3355,(R Z7741 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u109 Z641 109),Z4649,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u76 Z1439 76),(R Z5538 u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u63 Z2407 63),Z7042,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3828,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z849 65),Z5037,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1672 1),(R Z5802 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2664,(R Z7434 u28 28),Z2664,Z2664⟩⟩,⟨⟨Z298,Z4231,Z298,Z298⟩,⟨Z1079,Z5305,Z1079,Z1079⟩,⟨Z1852,Z6779,Z1852,Z1852⟩,⟨(R u121 Z3046 121),(R Z7594 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z493,(R Z4435 u107 107),Z493,Z493⟩,⟨(R (R Z1230 u84 84) u120 120),Z5436,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u57 Z2097 57),Z6887,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3415,Z7778,Z3415,Z3415⟩⟩,⟨⟨Z679,Z4688,Z679,Z679⟩,⟨Z1490,Z5592,Z1490,Z1490⟩,⟨(R u40 Z2469 40),(R Z7128 u28 28),(R u40 Z2469 40),(R u40 Z2469 40)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z881,(R Z5202 u90 90),Z881,Z881⟩,⟨(R Z1736 u42 42),Z5961,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7457,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4287 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1113,(R (R Z5336 u90 90) u117 117),Z1113,Z1113⟩,⟨(R Z1897 u45 45),Z6807,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R Z3119 u122 122),(R Z7641 u52 52),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4479 u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1309 u28 28) u30 30),Z5462,(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨Z2209,Z6918,Z2209,Z2209⟩,⟨Z3452,(R Z7851 u52 52),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z716 7),(R Z4940 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u63 Z1557 63),Z5633,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u57 Z2518 57),Z7195,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3644⟩⟩,⟨⟨⟨Z141,(R Z3939 u107 107),Z141,Z141⟩,⟨(R u20 Z926 20),Z5229,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u106 Z1758 106),Z6718,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7512 u28 28),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z342 7),Z4321,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1137 7),(R Z5361 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6832,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u126 Z3306 126),Z7701,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z594 76),Z4508,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1377,Z5510,Z1377,Z1377⟩,⟨(R u106 (R u76 Z2283 76) 106),Z6985,(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,Z3509⟩,⟨⟨Z758,Z4966,Z758,Z758⟩,⟨Z1600,(R Z5674 u107 107),Z1600,Z1600⟩,⟨Z2605,(R Z7248 u28 28),Z2605,Z2605⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3729,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z781 u12 12),Z4974,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R Z1605 u127 127),Z5688,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2612 u122 122),Z7258,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u76 Z185 76),Z4067,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z961,Z5240,Z961,Z961⟩,⟨Z1779,Z6727,Z1779,Z1779⟩,⟨(R u56 (R u40 Z2888 40) 56),Z7519,(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4334 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1146 7),(R (R Z5369 u90 90) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1977,(R Z6839 u28 28),Z1977,Z1977⟩,⟨Z3323,Z7714,Z3323,Z3323⟩⟩,⟨⟨Z599,Z4546,Z599,Z599⟩,⟨Z1386,Z5519,Z1386,Z1386⟩,⟨(R u76 Z2288 76),(R Z6994 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3787,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z808,(R Z4998 u117 117),Z808,Z808⟩,⟨Z1650,Z5736,Z1650,Z1650⟩,⟨Z2648,Z7346,Z2648,Z2648⟩⟩,⟨⟨Z271,Z4114,Z271,Z271⟩,⟨Z1044,Z5266,Z1044,Z1044⟩,⟨Z1822,Z6756,Z1822,Z1822⟩,⟨Z3018,Z7579,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z430 65),Z4402,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R (R Z5413 u90 90) u117 117),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u71 Z2023 71),Z6866,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3376,(R Z7751 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z654,(R Z4658 u117 117),Z654,Z654⟩,⟨Z1464,Z5566,Z1464,Z1464⟩,⟨(R u109 Z2429 109),Z7075,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3835,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z859,Z5045,Z859,Z859⟩,⟨(R u65 Z1698 65),(R (R Z5812 u107 107) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2706,(R Z7442 u52 52),Z2706,Z2706⟩⟩,⟨⟨(R u7 Z314 7),(R Z4255 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5318 u90 90) u107 107),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1860,Z6786,Z1860,Z1860⟩,⟨(R (R Z3092 u52 52) u64 64),Z7609,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R Z517 u12 12),Z4447,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1235,Z5443,Z1235,Z1235⟩,⟨(R (R u106 (R Z2186 u105 105) 106) u122 122),Z6892,(R (R u106 (R Z2186 u105 105) 106) u122 122),(R (R u106 (R Z2186 u105 105) 106) u122 122)⟩,⟨Z3425,(R Z7796 u52 52),Z3425,Z3425⟩⟩,⟨⟨Z692,(R Z4715 u117 117),Z692,Z692⟩,⟨(R u126 Z1530 126),Z5601,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2490,Z7138,Z2490,Z2490⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3876,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z909,Z5210,Z909,Z909⟩,⟨(R u106 Z1743 106),Z6445,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u126 Z2818 126),Z7470,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4294 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1119,(R Z5345 u90 90),Z1119,Z1119⟩,⟨Z1924,Z6812,Z1924,Z1924⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64),Z7677,(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u76 Z583 76),Z4489,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1341,Z5488,Z1341,Z1341⟩,⟨Z2247,(R Z6936 u28 28),Z2247,Z2247⟩,Z3469⟩,⟨⟨(R u7 Z725 7),(R (R Z4948 u90 90) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1564,Z5641,Z1564,Z1564⟩,⟨(R u121 Z2548 121),Z7220,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3756,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z787,Z4980,Z787,Z787⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5696,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2632,Z7271,Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4074,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z968 u84 84),Z5245,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1791,(R Z6738 u28 28),Z1791,Z1791⟩,⟨(R u57 Z2941 57),(R Z7524 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4354 u117 117),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u71 Z1161 71),(R (R Z5385 u90 90) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z6844 u28 28),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨Z3333,Z7729,Z3333,Z3333⟩⟩,⟨⟨(R Z625 u45 45),(R Z4595 u107 107),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1390,Z5526,Z1390,Z1390⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z7012,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3805,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z823 1),(R Z5008 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1655,(R Z5743 u117 117),Z1655,Z1655⟩,⟨Z2656,Z7379,Z2656,Z2656⟩⟩,⟨⟨Z290,Z4195,Z290,Z290⟩,⟨Z1054,Z5292,Z1054,Z1054⟩,⟨(R u40 Z1829 40),(R Z6762 u52 52),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u57 Z3022 57),(R Z7586 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z4415,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R u56 Z1197 56),Z5424,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u40 Z2041 40),(R Z6879 u52 52),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z3384,(R Z7758 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z663,Z4668,Z663,Z663⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5573 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2455,(R Z7097 u28 28),Z2455,Z2455⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3858,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z873,(R Z5193 u90 90),Z873,Z873⟩,⟨Z1712,(R Z5843 u117 117),Z1712,Z1712⟩,⟨(R Z2716 u84 84),(R Z7447 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4265 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1105,(R (R Z5323 u90 90) u117 117),Z1105,Z1105⟩,⟨Z1868,Z6795,Z1868,Z1868⟩,⟨Z3104,Z7627,Z3104,Z3104⟩⟩,⟨⟨Z531,Z4462,Z531,Z531⟩,⟨(R u57 Z1248 57),Z5449,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2196,Z6897,Z2196,Z2196⟩,⟨Z3441,(R Z7817 u52 52),Z3441,Z3441⟩⟩,⟨⟨(R Z703 u110 110),Z4925,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u126 Z1542 126),Z5606,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2504 u104 104) u110 110),Z7154,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3880,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z914 u84 84) u90 90),Z5216,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1750,Z6625,Z1750,Z1750⟩,⟨(R u63 (R u56 Z2827 56) 63),Z7483,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4300 u90 90) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1125,(R Z5350 u90 90),Z1125,Z1125⟩,⟨(R u40 Z1935 40),Z6817,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z7690 u28 28),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u76 Z587 76),Z4493,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1365 u28 28),Z5494,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2264 u12 12) u42 42),Z6952,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,Z3475⟩,⟨⟨(R u71 Z740 71),Z4954,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1574,(R Z5654 u107 107),Z1574,Z1574⟩,⟨(R Z2585 u54 54),Z7239,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z796 76),Z4986,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1635,(R Z5718 u107 107),Z1635,Z1635⟩,⟨(R Z2638 u52 52),Z7287,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4094,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z976 20),Z5252,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1813 u107 107),Z6745,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z7529 u28 28) u52 52),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u1 Z395 1),Z4371,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1169 71),(R Z5398 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1995 7),Z6848,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3351,(R Z7738 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u109 Z632 109),(R (R Z4607 u107 107) u117 117),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u76 Z1426 76),Z5535,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u62 Z2368 62),Z7021,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),(R (R Z5025 u107 107) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,(R Z5797 u107 107),Z1659,Z1659⟩,⟨Z2661,Z7416,Z2661,Z2661⟩⟩,⟨⟨Z295,Z4226,Z295,Z295⟩,⟨(R Z1075 u117 117),Z5298,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1846,Z6771,Z1846,Z1846⟩,⟨(R u57 Z3032 57),(R Z7590 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),Z4426,(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨Z1210,Z5431,Z1210,Z1210⟩,⟨(R u56 (R u40 Z2047 40) 56),Z6884,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨Z3390,(R (R Z7766 u28 28) u52 52),Z3390,Z3390⟩⟩,⟨⟨(R Z675 u30 30),(R Z4680 u117 117),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1484,Z5587,Z1484,Z1484⟩,⟨Z2461,Z7120,Z2461,Z2461⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3862,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z878 20),(R Z5197 u90 90),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R Z1733 u42 42),Z5855,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2735,(R Z7452 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4278 u90 90) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1109,(R Z5329 u90 90),Z1109,Z1109⟩,⟨(R Z1893 u45 45),Z6802,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z3116,(R Z7632 u52 52),Z3116,Z3116⟩⟩,⟨⟨(R u76 Z575 76),Z4470,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u121 Z1279 121),Z5457,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2206,Z6906,Z2206,Z2206⟩,⟨Z3447,(R Z7830 u52 52),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z710 7),Z4935,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1554,(R (R Z5621 u107 107) u117 117),Z1554,Z1554⟩,⟨(R u57 Z2512 57),Z7189,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3884,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z919 20),Z5223,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u106 Z1755 106),Z6714,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7494,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u7 Z339 7),Z4315,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1129,(R Z5357 u90 90),Z1129,Z1129⟩,⟨Z1956,(R Z6829 u28 28),Z1956,Z1956⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7695 u28 28) u52 52),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4498 u117 117),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1373,Z5501,Z1373,Z1373⟩,⟨(R u106 Z2280 106),(R Z6982 u28 28),(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3501⟩,⟨⟨(R u71 Z748 71),Z4961,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1585,(R Z5659 u117 117),Z1585,Z1585⟩,⟨Z2598,Z7244,Z2598,Z2598⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3780,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z800,(R Z4993 u107 107),Z800,Z800⟩,⟨Z1642,(R Z5723 u107 107),Z1642,Z1642⟩,⟨Z2644,(R Z7297 u28 28),Z2644,Z2644⟩⟩,⟨⟨Z267,(R Z4105 u117 117),Z267,Z267⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),Z5261,(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨(R Z1817 u107 107),Z6751,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),Z7561,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),Z4395,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1175 71),(R (R Z5404 u90 90) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2018 71),Z6857,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3359,(R Z7744 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u109 Z644 109),Z4650,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5540,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2408,Z7046,Z2408,Z2408⟩,Z3566⟩⟩,⟨⟨⟨Z35,Z3829,Z35,Z35⟩,⟨(R u65 Z851 65),(R Z5038 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1677 1),(R (R Z5803 u107 107) u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2665,Z7435,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z304 7),Z4235,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1082,(R Z5308 u117 117),Z1082,Z1082⟩,⟨Z1853,Z6780,Z1853,Z1853⟩,⟨(R u121 Z3048 121),(R (R Z7595 u28 28) u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z506,Z4442,Z506,Z506⟩,⟨(R (R Z1231 u84 84) u120 120),Z5437,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u57 Z2099 57),Z6888,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3417,Z7779,Z3417,Z3417⟩⟩,⟨⟨Z680,(R Z4695 u117 117),Z680,Z680⟩,⟨(R Z1495 u125 125),Z5593,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u40 Z2472 40),(R Z7129 u28 28),(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z882,(R Z5203 u90 90),Z882,Z882⟩,⟨(R Z1738 u42 42),Z6029,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7458,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4288 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1114,(R Z5338 u90 90),Z1114,Z1114⟩,⟨(R u109 Z1899 109),(R Z6808 u28 28),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R Z3120 u122 122),(R Z7643 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4480 u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5474 u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2210,(R Z6922 u28 28),Z2210,Z2210⟩,⟨Z3454,(R Z7852 u52 52),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z719 7),(R Z4941 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1559,(R Z5634 u117 117),Z1559,Z1559⟩,⟨(R u121 Z2535 121),Z7202,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3645⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3947,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z943,(R Z5231 u117 117),Z943,Z943⟩,⟨Z1761,Z6720,Z1761,Z1761⟩,⟨(R (R Z2874 u117 117) u120 120),Z7513,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z4322,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u7 Z1139 7),(R (R Z5364 u90 90) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6833,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7703 u52 52),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4518 u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1378,(R Z5512 u107 107),Z1378,Z1378⟩,⟨(R u106 (R u76 Z2284 76) 106),Z6988,(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,Z3510⟩,⟨⟨Z768,Z4967,Z768,Z768⟩,⟨(R Z1601 u127 127),(R Z5675 u107 107),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2607 u122 122),(R Z7250 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3732,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z782,(R Z4975 u117 117),Z782,Z782⟩,⟨Z1606,(R Z5689 u117 117),Z1606,Z1606⟩,⟨Z2613,Z7261,Z2613,Z2613⟩⟩,⟨⟨(R Z190 u84 84),Z4070,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z964 u84 84),Z5241,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1787,Z6728,Z1787,Z1787⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z7520 u52 52),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),Z4342,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1148 7),(R Z5371 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z6840 u28 28),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z3324,(R Z7716 u52 52),Z3324,Z3324⟩⟩,⟨⟨Z620,Z4547,Z620,Z620⟩,⟨Z1387,Z5521,Z1387,Z1387⟩,⟨(R u109 Z2336 109),(R Z6997 u28 28),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3789,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z811,Z5000,Z811,Z811⟩,⟨Z1652,Z5738,Z1652,Z1652⟩,⟨Z2649,(R Z7353 u28 28),Z2649,Z2649⟩⟩,⟨⟨Z287,Z4115,Z287,Z287⟩,⟨Z1046,(R Z5279 u107 107),Z1046,Z1046⟩,⟨(R u40 Z1823 40),Z6757,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7580,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z436 u105 105),Z4403,(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R u56 Z1191 56),Z5419,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2024 u104 104),(R Z6867 u52 52),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3378,(R (R Z7752 u28 28) u52 52),Z3378,Z3378⟩⟩,⟨⟨Z656,(R Z4659 u117 117),Z656,Z656⟩,⟨(R (R Z1469 u30 30) u61 61),Z5567,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u109 Z2431 109),Z7081,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3839,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z864,(R Z5047 u117 117),Z864,Z864⟩,⟨(R u65 Z1701 65),Z5838,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2713 u120 120),(R Z7444 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4262 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5320 u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1864,Z6789,Z1864,Z1864⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7614,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z518 u12 12),Z4450,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u57 Z1239 57),(R Z5445 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),Z6893,(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122)⟩,⟨Z3427,Z7799,Z3427,Z3427⟩⟩,⟨⟨(R Z700 u110 110),(R Z4716 u117 117),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 Z1535 126),Z5602,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2501 u104 104) u110 110),Z7145,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z3616⟩⟩,⟨⟨⟨Z87,Z3877,Z87,Z87⟩,⟨(R (R Z911 u84 84) u90 90),Z5211,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1744,(R Z6525 u52 52),Z1744,Z1744⟩,⟨(R (R Z2821 u117 117) u120 120),Z7471,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4295 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1121,(R Z5346 u90 90),Z1121,Z1121⟩,⟨(R u40 Z1925 40),Z6814,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u126 Z3201 126),(R Z7683 u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z584 76),Z4490,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1358,Z5489,Z1358,Z1358⟩,⟨Z2248,Z6939,Z2248,Z2248⟩,Z3470⟩,⟨⟨(R u71 Z733 71),(R Z4950 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u63 Z1566 63),(R Z5643 u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2560,Z7224,Z2560,Z2560⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3757,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z788,(R Z4982 u107 107),Z788,Z788⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5698 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2633,Z7274,Z2633,Z2633⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4078,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z969,Z5247,Z969,Z969⟩,⟨Z1792,Z6740,Z1792,Z1792⟩,⟨(R u57 Z2945 57),(R Z7525 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z387,(R Z4355 u117 117),Z387,Z387⟩,⟨(R u71 Z1163 71),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1990 7),(R Z6845 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3335,(R Z7732 u52 52),Z3335,Z3335⟩⟩,⟨⟨Z628,(R Z4598 u107 107),Z628,Z628⟩,⟨Z1391,Z5527,Z1391,Z1391⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),Z7015,(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3806,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z828 1),Z5010,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1656,Z5745,Z1656,Z1656⟩,⟨Z2657,Z7400,Z2657,Z2657⟩⟩,⟨⟨Z292,Z4203,Z292,Z292⟩,⟨Z1070,Z5293,Z1070,Z1070⟩,⟨(R u40 Z1831 40),Z6764,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7587,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),Z4416,(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z5425,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u56 (R u40 Z2042 40) 56),Z6880,(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨Z3385,(R Z7763 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z665,Z4674,Z665,Z665⟩,⟨Z1475,Z5575,Z1475,Z1475⟩,⟨(R u40 Z2456 40),Z7100,(R u40 Z2456 40),(R u40 Z2456 40)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3859,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z875 20),(R Z5194 u90 90),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1713,Z5845,Z1713,Z1713⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7449 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4266 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1106,(R Z5325 u90 90),Z1106,Z1106⟩,⟨(R Z1869 u104 104),(R Z6796 u28 28),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z3106,(R Z7628 u52 52),Z3106,Z3106⟩⟩,⟨⟨(R Z545 u107 107),Z4463,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u121 Z1274 121),(R Z5450 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2198,Z6898,Z2198,Z2198⟩,⟨Z3443,Z7827,Z3443,Z3443⟩⟩,⟨⟨(R Z704 u110 110),Z4926,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u126 Z1546 126),(R Z5618 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2506 u104 104) u110 110),Z7155,(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3881,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z915 u90 90),Z5217,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u106 Z1752 106),Z6649,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u63 (R u56 Z2830 56) 63),Z7485,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4306 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1126,(R Z5352 u90 90),Z1126,Z1126⟩,⟨(R u40 Z1937 40),(R Z6819 u28 28),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u63 Z3231 63),(R Z7691 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u76 Z588 76),Z4494,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1369,(R Z5495 u117 117),Z1369,Z1369⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z6961 u28 28),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,Z3491⟩,⟨⟨(R u71 Z742 71),Z4955,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1580,Z5656,Z1580,Z1580⟩,⟨(R (R Z2586 u52 52) u54 54),Z7240,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3775,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u76 Z797 76),(R Z4987 u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1637,(R Z5719 u107 107),Z1637,Z1637⟩,⟨Z2640,(R Z7288 u52 52),Z2640,Z2640⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4097,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z982 20),Z5253,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1814,Z6748,Z1814,Z1814⟩,⟨(R u121 Z2955 121),(R Z7530 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4374,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1171 71),(R (R Z5399 u90 90) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1996 7),Z6849,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3352,(R (R Z7739 u28 28) u52 52),Z3352,Z3352⟩⟩,⟨⟨(R u109 Z635 109),(R Z4614 u107 107),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1427,Z5536,Z1427,Z1427⟩,⟨(R (R Z2370 u42 42) u45 45),(R Z7032 u52 52),(R (R Z2370 u42 42) u45 45),(R (R Z2370 u42 42) u45 45)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3826,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z845 65),(R Z5027 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),(R (R Z5798 u107 107) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2662,Z7420,Z2662,Z2662⟩⟩,⟨⟨Z296,Z4227,Z296,Z296⟩,⟨Z1076,(R Z5299 u117 117),Z1076,Z1076⟩,⟨Z1847,Z6772,Z1847,Z1847⟩,⟨(R u57 Z3033 57),(R Z7591 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),Z4427,(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨Z1222,Z5432,Z1222,Z1222⟩,⟨(R u56 (R u40 Z2049 40) 56),Z6885,(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨Z3412,(R Z7767 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R Z676 u30 30),Z4686,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1485,(R Z5589 u107 107),Z1485,Z1485⟩,⟨(R u40 Z2463 40),Z7121,(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3863,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z879 20),(R (R Z5199 u90 90) u107 107),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1734 u42 42),(R Z5858 u117 117),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2738,Z7453,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z324 71),(R Z4285 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1110,(R Z5333 u90 90),Z1110,Z1110⟩,⟨Z1894,(R Z6804 u52 52),Z1894,Z1894⟩,⟨Z3117,(R Z7633 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u76 Z576 76),(R Z4477 u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u121 Z1280 121),Z5458,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2207,Z6910,Z2207,Z2207⟩,⟨Z3449,(R Z7832 u52 52),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z713 7),(R Z4937 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1555,(R Z5623 u107 107),Z1555,Z1555⟩,⟨(R u57 Z2515 57),Z7191,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3885,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z921 20),Z5224,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u106 Z1756 106),Z6715,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u63 Z2836 63),(R Z7499 u52 52),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z340 7),Z4318,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1132 7),(R Z5358 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1957,Z6830,Z1957,Z1957⟩,⟨(R u126 Z3302 126),(R Z7696 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4499 u117 117),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1375,(R Z5504 u117 117),Z1375,Z1375⟩,⟨(R u106 (R u76 Z2281 76) 106),Z6983,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,Z3503⟩,⟨⟨(R u71 Z749 71),(R Z4962 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1590,Z5661,Z1590,Z1590⟩,⟨Z2599,(R Z7246 u52 52),Z2599,Z2599⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3783,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z802 76),Z4995,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1643,Z5732,Z1643,Z1643⟩,⟨Z2645,Z7300,Z2645,Z2645⟩⟩,⟨⟨Z268,(R Z4106 u117 117),Z268,Z268⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z5262,(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z1818,Z6752,Z1818,Z1818⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7566 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4396,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1182,(R Z5406 u90 90),Z1182,Z1182⟩,⟨(R u71 Z2019 71),Z6859,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3372,(R (R Z7746 u28 28) u52 52),Z3372,Z3372⟩⟩,⟨⟨Z646,Z4652,Z646,Z646⟩,⟨Z1447,(R Z5552 u107 107),Z1447,Z1447⟩,⟨(R u63 Z2418 63),(R Z7058 u28 28),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z853 65),Z5040,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1689 65),(R Z5805 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2694,Z7436,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z306 7),(R Z4239 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1088,(R Z5314 u90 90),Z1088,Z1088⟩,⟨Z1854,Z6782,Z1854,Z1854⟩,⟨(R u121 Z3059 121),(R Z7596 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z512,Z4443,Z512,Z512⟩,⟨(R Z1232 u120 120),Z5438,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u106 Z2177 106),Z6889,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3420,(R Z7780 u52 52),Z3420,Z3420⟩⟩,⟨⟨Z683,Z4702,Z683,Z683⟩,⟨(R Z1496 u125 125),(R Z5594 u117 117),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2477 u64 64),(R Z7130 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3612⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z884,(R (R Z5204 u90 90) u117 117),Z884,Z884⟩,⟨Z1739,(R Z6093 u52 52),Z1739,Z1739⟩,⟨(R (R Z2744 u54 54) u61 61),Z7461,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4289 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1115,(R Z5340 u90 90),Z1115,Z1115⟩,⟨(R u109 Z1902 109),Z6809,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R Z3121 u122 122),(R Z7649 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u76 Z580 76),Z4485,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5475 u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2212,Z6925,Z2212,Z2212⟩,Z3455⟩,⟨⟨(R u7 Z720 7),(R Z4945 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u63 Z1560 63),Z5636,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u121 Z2541 121),Z7204,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3647⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4055,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z954,Z5233,Z954,Z954⟩,⟨Z1767,(R Z6721 u28 28),Z1767,Z1767⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7514,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4323,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u7 Z1141 7),(R Z5366 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1974 u104 104) u110 110),Z6835,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3317,Z7705,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z596 76),Z4529,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1379,Z5514,Z1379,Z1379⟩,⟨Z2285,(R Z6990 u52 52),Z2285,Z2285⟩,Z3512⟩,⟨⟨Z774,Z4968,Z774,Z774⟩,⟨(R Z1602 u127 127),(R (R Z5676 u107 107) u117 117),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R Z2608 u122 122),(R Z7254 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3718⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37930 ok37930)
