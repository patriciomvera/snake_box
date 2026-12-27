import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s20753 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7114014772) (lf 90117) (lf 90117)) (node (lf 11363716796102272647188) (lf 15435907174) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101321437) (lf 666609712812425228) (lf 15101321437) (lf 15101321437)) (lf 3490135)) (node (node (lf 3288604689) (lf 7822284278442500816950) (lf 3288604689) (lf 3288604689)) (node (lf 106115624304816) (lf 137998776573974) (lf 106115624304816) (lf 106115624304816)) (node (lf 69826438324303) (lf 738671705165398036) (lf 69826438324303) (lf 69826438324303)) (lf 864785690750451723)) (node (node (lf 18143888187405) (lf 109958276907066) (lf 18143888187405) (lf 18143888187405)) (node (lf 1663051) (lf 1130511268676403222) (lf 1663051) (lf 1663051)) (node (lf 1007725) (lf 8191210146121038413866) (lf 1007725) (lf 1007725)) (lf 125351439925259)) (node (node (lf 401447) (lf 1026926275271098432) (lf 401447) (lf 401447)) (node (lf 12691792317210438565960) (lf 1130525564072607792) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3260711) (lf 8486529180390187106332))) (node (node (node (lf 1597603) (lf 14227767348) (lf 1597603) (lf 1597603)) (node (lf 105015777091735) (lf 981901275455766612) (lf 105015777091735) (lf 105015777091735)) (node (lf 107598678076771388835266596) (lf 6051225687487578062860) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3457381)) (node (node (lf 46732801187861) (lf 123157516910646) (lf 46732801187861) (lf 46732801187861)) (node (lf 8338874188302428700867) (lf 1130494775062216712) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2023669) (lf 8191210135125922136086) (lf 2023669) (lf 2023669)) (lf 136347495333899)) (node (node (lf 2214846491) (lf 116556688949306) (lf 2214846491) (lf 2214846491)) (node (lf 7449731143) (lf 1130534358689366042) (lf 7449731143) (lf 7449731143)) (node (lf 14093884496544902529118) (lf 8781541996272953114686) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 819740897981153308)) (node (node (lf 26941055082509) (lf 954873077937373256) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232909905947) (lf 1130514570298343492) (lf 52232909905947) (lf 52232909905947)) (lf 3424565) (lf 8412535047308448284716))) (node (node (node (lf 13221666949) (lf 123151745466420) (lf 13221666949) (lf 13221666949)) (node (lf 34638576115739) (lf 1026943867054456918) (lf 34638576115739) (lf 34638576115739)) (node (lf 1108016365720846502) (lf 6272640659568023879692) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3408249)) (node (node (lf 10134659209) (lf 8265123229802647207990) (lf 10134659209) (lf 10134659209)) (node (lf 1630279) (lf 1130488178260787212) (lf 1630279) (lf 1630279)) (node (lf 958549) (lf 909831583300042784) (lf 958549) (lf 958549)) (lf 7114014727)) (node (node (lf 2885984291) (lf 136347495776314) (lf 2885984291) (lf 2885984291)) (node (lf 48933972254741) (lf 101166076616740) (lf 48933972254741) (lf 48933972254741)) (lf 3326217) (lf 85770363158556)) (node (node (lf 130303739076749) (lf 9150620998433449492552) (lf 130303739076749) (lf 130303739076749)) (node (lf 6241869909) (lf 5682263782215928414216) (lf 6241869909) (lf 6241869909)) (lf 3309887) (lf 119858310889516))) (node (node (node (lf 9887652990688889487364) (lf 136347495776308) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 69823216705567) (lf 1035947769519194202) (lf 69823216705567) (lf 69823216705567)) (node (lf 61030076801067) (lf 7453340366678639755276) (lf 61030076801067) (lf 61030076801067)) (lf 3408255)) (node (node (lf 1269787) (lf 1116992771199942710) (lf 1269787) (lf 1269787)) (node (lf 48933166964745) (lf 1130500273425743892) (lf 48933166964745) (lf 48933166964745)) (node (lf 16712130791) (lf 972878685722574886) (lf 16712130791) (lf 16712130791)) (lf 16643981319)) (node (node (lf 125905692565637) (lf 954868679890862144) (lf 125905692565637) (lf 125905692565637)) (node (lf 52232775720983) (lf 1130507971483648042) (lf 52232775720983) (lf 52232775720983)) (lf 3277079) (lf 10470015004)) (node (node (lf 1958079) (lf 1032278) (lf 1958079) (lf 1958079)) (node (lf 69825364451415) (lf 828759097586614280) (lf 69825364451415) (lf 69825364451415)) (lf 3227975) (lf 9150566939844758159404)))) (node (node (node (node (lf 155659) (lf 954868679756480564) (lf 155659) (lf 155659)) (node (lf 34638307680279) (lf 1032298) (lf 34638307680279) (lf 34638307680279)) (node (lf 1859683) (lf 6493920523659648335884) (lf 1859683) (lf 1859683)) (lf 3359067)) (node (node (lf 1812127763) (lf 8412580088802280210486) (lf 1812127763) (lf 1812127763)) (node (lf 4765294659) (lf 138001460928574) (lf 4765294659) (lf 4765294659)) (node (lf 1958119) (lf 882786895388737556) (lf 1958119) (lf 1958119)) (lf 1008900880973791243)) (node (node (lf 86322065875085) (lf 704570) (lf 86322065875085) (lf 86322065875085)) (node (lf 12175328513094792527882) (lf 1130534358420930582) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2056429) (lf 7969849220534656024624) (lf 2056429) (lf 2056429)) (lf 8456585227)) (node (node (lf 303113) (lf 1116998268758081600) (lf 303113) (lf 303113)) (node (lf 136903762026697) (lf 134703329247300) (lf 136903762026697) (lf 136903762026697)) (lf 3260715) (lf 9150620974244193681436))) (node (node (node (lf 4630585349) (lf 15301640244) (lf 4630585349) (lf 4630585349)) (node (lf 100617327796375) (lf 1008922873220038740) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003074083391570215076) (lf 7010456379322219577356) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457387)) (node (node (lf 10537312403) (lf 136351656640566) (lf 10537312403) (lf 10537312403)) (node (lf 11953940559313576148996) (lf 138001058430984) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2056439) (lf 747682203089240090) (lf 2056439) (lf 2056439)) (lf 954863182198259723)) (node (node (lf 2080595991) (lf 8456421434) (lf 2080595991) (lf 2080595991)) (node (lf 1728595) (lf 138000118136864) (lf 1728595) (lf 1728595)) (node (lf 3260675) (lf 8781650087062056714310) (lf 3260675) (lf 3260675)) (lf 8043600157037493141532)) (node (node (lf 11068262641749675245580) (lf 954873079279550536) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 104576584825608357357961242) (lf 1103512763877933126) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3359031) (lf 11543199788))) (node (node (node (lf 188423) (lf 8456421428) (lf 188423) (lf 188423)) (node (lf 11585104751532957843482) (lf 1035953265466703958) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9076870067985174806694) (lf 7453232280287582666764) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539321)) (node (node (lf 14563860617) (lf 981884782781349942) (lf 14563860617) (lf 14563860617)) (node (lf 98531217785703672605851654) (lf 1130496974353940492) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007253) (lf 828759099465662500) (lf 2007253) (lf 2007253)) (lf 12885426187)) (node (node (lf 12013838499) (lf 7822320312737077985344) (lf 12013838499) (lf 12013838499)) (node (lf 102762974726246480931749908) (lf 1130496976098770982) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3260685) (lf 864776897476165660)) (node (node (lf 8707709976289488486540) (lf 14227783764) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6241820701) (lf 7305586267904576503816) (lf 6241820701) (lf 6241820701)) (lf 3440961) (lf 11543593004))) (node (node (node (lf 11544002701) (lf 12214288438) (lf 11544002701) (lf 11544002701)) (node (lf 12953575607) (lf 8486529217773582450784) (lf 12953575607) (lf 12953575607)) (node (lf 109412288176133265261412394) (lf 8191246158425383026700) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 774704900767711243)) (node (node (lf 85232590957989897477251082) (lf 12885426234) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4899512329) (lf 1130525562193559572) (lf 4899512329) (lf 4899512329)) (node (lf 1693419988264583256) (lf 8191210143922015158310) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1026937269984591883)) (node (node (lf 125355399856260) (lf 1008911876090413120) (lf 125355399856260) (lf 125355399856260)) (node (lf 103367511405016791359471638) (lf 1130525563669954602) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3277083) (lf 981870486714236956)) (node (node (lf 1369129474381414416) (lf 14630600794) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 15034212570) (lf 1071957875511640072) (lf 15034212570) (lf 15034212570)) (lf 3162443) (lf 9150620983040286703660)))) (node (node (node (node (lf 548883) (lf 105561572507700) (lf 548883) (lf 548883)) (node (lf 11437512784544503578662) (lf 1026937269984608340) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15369789635) (lf 7305577262904345001996) (lf 15369789635) (lf 15369789635)) (lf 3539291)) (node (node (lf 14161191059) (lf 109963377180726) (lf 14161191059) (lf 14161191059)) (node (lf 13624713411) (lf 1103463281693196296) (lf 13624713411) (lf 13624713411)) (node (lf 1007735) (lf 7453340371076686266388) (lf 1007735) (lf 1007735)) (lf 100059182432267)) (node (node (lf 103914386137229) (lf 15435874362) (lf 103914386137229) (lf 103914386137229)) (node (lf 1663170) (lf 1130496975293464602) (lf 1663170) (lf 1663170)) (node (lf 2007261) (lf 882809992917844030) (lf 2007261) (lf 2007261)) (lf 9150359765465805717532)) (node (node (lf 10994520700901422022666) (lf 13422477384) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 15101272265) (lf 138003608961118) (lf 15101272265) (lf 15101272265)) (lf 3440941) (lf 1116978477951549468))) (node (node (node (lf 9463472261) (lf 1032244) (lf 9463472261) (lf 9463472261)) (node (lf 9076653869361651925142) (lf 1026937271729553492) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7449927751) (lf 8191048000041778364428) (lf 7449927751) (lf 7449927751)) (lf 3342703)) (node (node (lf 14295408773) (lf 8265096208204882935862) (lf 14295408773) (lf 14295408773)) (node (lf 125908377215173) (lf 1130512367248523272) (lf 125908377215173) (lf 125908377215173)) (node (lf 2056419) (lf 891797393312579610) (lf 2056419) (lf 2056419)) (lf 100062672109579)) (node (node (lf 6375596055) (lf 1117012562409111610) (lf 6375596055) (lf 6375596055)) (node (lf 5839151123) (lf 138001997414432) (lf 5839151123) (lf 5839151123)) (lf 3449251) (lf 819740902544556060)) (node (node (lf 11068532859376786243596) (lf 1026930672914841672) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 122610245001371) (lf 1130534361910591562) (lf 122610245001371) (lf 122610245001371)) (lf 3359035) (lf 105564659515436))) (node (node (node (lf 9740205138888510980100) (lf 119853881704500) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12684992669) (lf 126452293746774) (lf 12684992669) (lf 12684992669)) (node (lf 991335) (lf 7305676342096147333132) (lf 991335) (lf 991335)) (lf 3391869)) (node (node (lf 14564139157) (lf 9150593966940080570422) (lf 14564139157) (lf 14564139157)) (node (lf 126457260597442) (lf 1130534357749841932) (lf 126457260597442) (lf 126457260597442)) (node (lf 8121147479) (lf 828759099599880230) (lf 8121147479) (lf 8121147479)) (lf 105560230330375)) (node (node (lf 8338730055520019054755) (lf 116561118134336) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119311307415701) (lf 1130507971215212582) (lf 119311307415701) (lf 119311307415701)) (lf 3260687) (lf 9150485866255372320796)) (node (node (lf 1450151) (lf 126458065109076) (lf 1450151) (lf 1450151)) (node (lf 15101305045) (lf 792708304429383688) (lf 15101305045) (lf 15101305045)) (lf 3547567) (lf 8265096202707324796972))) (node (node (node (lf 253963) (lf 1008906378532044854) (lf 253963) (lf 253963)) (node (lf 175926223028272) (lf 1035951068054077536) (lf 175926223028272) (lf 175926223028272)) (node (lf 7315742821) (lf 8781559983183671934988) (lf 7315742821) (lf 7315742821)) (lf 10469212171)) (node (node (lf 119857237680274) (lf 1008911876090232890) (lf 119857237680274) (lf 119857237680274)) (node (lf 110514274869385) (lf 1103472078725873686) (lf 110514274869385) (lf 110514274869385)) (node (lf 1121531563521802424) (lf 8781541983078813581350) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 7114244107)) (node (node (lf 10847144912192639614982) (lf 8486484164185122619456) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 66526426882133) (lf 1130507971886301232) (lf 66526426882133) (lf 66526426882133)) (lf 3490077) (lf 8265123215508996046876)) (node (node (lf 3691421747) (lf 126458870415456) (lf 3691421747) (lf 3691421747)) (node (lf 1843297) (lf 7969876220142187741192) (lf 1843297) (lf 1843297)) (lf 3342667) (lf 100061329932340)))) (node (node (node (node (lf 1335429) (lf 1008916274136809524) (lf 1335429) (lf 1335429)) (node (lf 105015777091763) (lf 8265123246295321624660) (lf 105015777091763) (lf 105015777091763)) (node (lf 1876069) (lf 8781316788803793485836) (lf 1876069) (lf 1876069)) (lf 3440993)) (node (node (lf 12013756563) (lf 9150485880549023481910) (lf 12013756563) (lf 12013756563)) (node (lf 14161600707) (lf 1130488177992351752) (lf 14161600707) (lf 14161600707)) (node (lf 1007667) (lf 828753600967917590) (lf 1007667) (lf 1007667)) (lf 425995)) (node (node (lf 990895282651873428) (lf 116554004594746) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 5302214727) (lf 1130512368456482842) (lf 5302214727) (lf 5302214727)) (node (lf 1810621) (lf 999903583229689918) (lf 1810621) (lf 1810621)) (lf 1008892084880834588)) (node (node (lf 11544125602) (lf 126457259802696) (lf 11544125602) (lf 11544125602)) (node (lf 1794139) (lf 1130514569895690302) (lf 1794139) (lf 1794139)) (lf 3178801) (lf 981879282806980652))) (node (node (node (lf 10000375941) (lf 1026937269984591924) (lf 10000375941) (lf 10000375941)) (node (lf 136902151184567) (lf 1008926169741606998) (lf 136902151184567) (lf 136902151184567)) (node (lf 131407143526567) (lf 101164465258508) (lf 131407143526567) (lf 131407143526567)) (lf 3424627)) (node (node (lf 10256777031044682629126) (lf 1026920777310191670) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1026937276696404162) (lf 1103503963624030216) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1859763) (lf 7969885237237047148570) (lf 1859763) (lf 1859763)) (lf 475147)) (node (node (lf 10625756950164884652048) (lf 123153758814266) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14698569923) (lf 138004682096672) (lf 14698569923) (lf 14698569923)) (lf 3178761) (lf 981870486714007580)) (node (node (lf 103915728511141) (lf 981894678385999944) (lf 103915728511141) (lf 103915728511141)) (node (lf 9224362949183415074970) (lf 5682227753418909384712) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3506491) (lf 9150485875051465343020))) (node (node (node (lf 352267) (lf 1117015860944044084) (lf 352267) (lf 352267)) (node (lf 69823350956091) (lf 9150593986731289870426) (lf 69823350956091) (lf 69823350956091)) (node (lf 991305) (lf 8781415867995595816972) (lf 991305) (lf 991305)) (lf 3506557)) (node (node (lf 118759605059732) (lf 1026920779055136822) (lf 118759605059732) (lf 118759605059732)) (node (lf 48933166964805) (lf 1103472078591655956) (lf 48933166964805) (lf 48933166964805)) (node (lf 8523800631) (lf 855785095410728998) (lf 8523800631) (lf 8523800631)) (lf 14630469643)) (node (node (lf 6778363941) (lf 125357211287616) (lf 6778363941) (lf 6778363941)) (node (lf 9002984002601856041108) (lf 1130525563401519142) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3227925) (lf 123155772080156)) (node (node (lf 1564843) (lf 15033172054) (lf 1564843) (lf 1564843)) (node (lf 1826911) (lf 6494001586253917896712) (lf 1826911) (lf 1826911)) (lf 3260741) (lf 94565114232876))) (node (node (node (lf 2214731789) (lf 1116992771199549494) (lf 2214731789) (lf 2214731789)) (node (lf 106115691389105) (lf 1035953267077333092) (lf 106115691389105) (lf 106115691389105)) (node (lf 1941677) (lf 828747003763834900) (lf 1941677) (lf 1941677)) (lf 85770362912779)) (node (node (lf 1286173) (lf 1116998268757737530) (lf 1286173) (lf 1286173)) (node (lf 14564270277) (lf 1103478675795738646) (lf 14564270277) (lf 14564270277)) (node (lf 1007723) (lf 909828291207708714) (lf 1007723) (lf 1007723)) (lf 1026943867054456843)) (node (node (lf 3288653861) (lf 8486511185782886891584) (lf 3288653861) (lf 3288653861)) (node (lf 53332287332425) (lf 1130514568956166192) (lf 53332287332425) (lf 53332287332425)) (lf 3244321) (lf 9150566931048665137180)) (node (node (lf 12282388643) (lf 126459138850916) (lf 12282388643) (lf 12282388643)) (node (lf 53332555800609) (lf 8191327221019652587528) (lf 53332555800609) (lf 53332555800609)) (lf 3490133) (lf 109955995090996))))) (node (node (node (node (node (lf 155653) (lf 8456192052) (lf 155653) (lf 155653)) (node (lf 1387172460461588500) (lf 136354877866086) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15101321433) (lf 6051198665889813790732) (lf 15101321433) (lf 15101321433)) (lf 3178841)) (node (node (lf 1204243) (lf 864791189785149494) (lf 1204243) (lf 1204243)) (node (lf 106115624272048) (lf 137999045009434) (lf 106115624272048) (lf 106115624272048)) (node (lf 69826438291535) (lf 747678904554356756) (lf 69826438291535) (lf 69826438291535)) (lf 11543085067)) (node (node (lf 10478164982626875817996) (lf 1117002666804314170) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 58829979639883) (lf 1130514567211335702) (lf 58829979639883) (lf 58829979639883)) (node (lf 958573) (lf 855785096081817648) (lf 958573) (lf 958573)) (lf 1117018059967332363)) (node (node (lf 319497) (lf 1026926276613275712) (lf 319497) (lf 319497)) (node (lf 12691900407449987498056) (lf 1130534360165761072) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3309863) (lf 1026906484061798428))) (node (node (node (lf 106663500726404) (lf 704564) (lf 106663500726404) (lf 106663500726404)) (node (lf 101717107859607) (lf 8412724220483030745172) (lf 101717107859607) (lf 101717107859607)) (node (lf 125909316706469) (lf 6125012663782550487052) (lf 125909316706469) (lf 125909316706469)) (lf 3539301)) (node (node (lf 46732801122309) (lf 125356540198966) (lf 46732801122309) (lf 46732801122309)) (node (lf 1613893) (lf 1130496974085505032) (lf 1613893) (lf 1613893)) (node (lf 2056437) (lf 8781541974282720559126) (lf 2056437) (lf 2056437)) (lf 8456142859)) (node (node (lf 2214846487) (lf 119852807929914) (lf 2214846487) (lf 2214846487)) (node (lf 7449862223) (lf 134701180551200) (lf 7449862223) (lf 7449862223)) (node (lf 14093884496544902529086) (lf 8191264200311683235902) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 7084369465202851627036)) (node (node (lf 59926672416805) (lf 8265096218100487585864) (lf 59926672416805) (lf 59926672416805)) (node (lf 52232909840411) (lf 1103500669115629636) (lf 52232909840411) (lf 52232909840411)) (lf 3473717) (lf 8486322023603420708908))) (node (node (node (lf 13221798021) (lf 125351037157428) (lf 13221798021) (lf 13221798021)) (node (lf 34638576050203) (lf 1035951066443415638) (lf 34638576050203) (lf 34638576050203)) (node (lf 1071983720075411622) (lf 6494001588452941152268) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3424633)) (node (node (lf 12416376981) (lf 8412697182392592056374) (lf 12416376981) (lf 12416376981)) (node (lf 56630687899719) (lf 137998104789004) (lf 56630687899719) (lf 56630687899719)) (node (lf 958517) (lf 6494001601647080685604) (lf 958517) (lf 958517)) (lf 7114014731)) (node (node (lf 2886000675) (lf 8456585274) (lf 2886000675) (lf 2886000675)) (node (lf 51132995510293) (lf 1103490771363348516) (lf 51132995510293) (lf 51132995510293)) (lf 3178765) (lf 7822284264148849655836)) (node (node (lf 6936768500368374268044) (lf 1117002666804592712) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6241869853) (lf 666607513789169672) (lf 6241869853) (lf 6241869853)) (lf 3350935) (lf 123156845821996))) (node (node (node (lf 94568470126724) (lf 8456585268) (lf 94568470126724) (lf 94568470126724)) (node (lf 11732417495893935570974) (lf 1117012562409242714) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 61030076604459) (lf 8781505939988143390732) (lf 61030076604459) (lf 61030076604459)) (lf 3441023)) (node (node (lf 50031738724379) (lf 100064014712886) (lf 50031738724379) (lf 50031738724379)) (node (lf 4899528713) (lf 1130507970007253012) (lf 4899528713) (lf 4899528713)) (node (lf 16712130743) (lf 999900283486847014) (lf 16712130743) (lf 16712130743)) (lf 16643981323)) (node (node (lf 94569074278532) (lf 8265096213702441074752) (lf 94569074278532) (lf 94569074278532)) (node (lf 48934106488855) (lf 1130512369530224682) (lf 48934106488855) (lf 48934106488855)) (lf 3293463) (lf 954848888681562140)) (node (node (lf 1450033) (lf 123159932829786) (lf 1450033) (lf 1450033)) (node (lf 105785658228184424664121374) (lf 7010555456314998652936) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3260743) (lf 8412724198492798189612)))) (node (node (node (node (lf 286731) (lf 105558888153140) (lf 286731) (lf 286731)) (node (lf 34638307581975) (lf 16644030584) (lf 34638307581975) (lf 34638307581975)) (node (lf 7181475939) (lf 828743704692031500) (lf 7181475939) (lf 7181475939)) (lf 3391835)) (node (node (lf 10134659219) (lf 8486367065097252634678) (lf 10134659219) (lf 10134659219)) (node (lf 5033730115) (lf 138002266234954) (lf 5033730115) (lf 5033730115)) (node (lf 1958065) (lf 891794094777696276) (lf 1958065) (lf 1958065)) (lf 1026915279751708679)) (node (node (lf 103914386186389) (lf 14630469690) (lf 103914386186389) (lf 103914386186389)) (node (lf 12175328519692063694858) (lf 137999044313114) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 2056413) (lf 7969903263730184568880) (lf 2056413) (lf 2056413)) (lf 774704901707366428)) (node (node (lf 401417) (lf 105561572851776) (lf 401417) (lf 401417)) (node (lf 14564368585) (lf 134703463465030) (lf 14564368585) (lf 14564368585)) (lf 3309867) (lf 1035913684658733084))) (node (node (node (lf 1409392645) (lf 15435874356) (lf 1409392645) (lf 1409392645)) (node (lf 105015642742935) (lf 8486529211176512684116) (lf 105015642742935) (lf 105015642742935)) (node (lf 1099008066820014244) (lf 7231817308207136849932) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3539307)) (node (node (lf 14295408787) (lf 12214845494) (lf 14295408787) (lf 14295408787)) (node (lf 97926681115941660810297348) (lf 1130507969201946632) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2023651) (lf 101165404782618) (lf 2023651) (lf 2023651)) (lf 100061329932299)) (node (node (lf 4228112411) (lf 1026940568519524410) (lf 4228112411) (lf 4228112411)) (node (lf 5839167571) (lf 138000520839200) (lf 5839167571) (lf 5839167571)) (lf 3285391) (lf 8264961085922410414108)) (node (node (lf 11068532859376786292772) (lf 9150539933640156676168) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 104576584825608357357895706) (lf 1130534361642156102) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3408183) (lf 1026915279751823404))) (node (node (node (lf 319495) (lf 1008926169741606964) (lf 319495) (lf 319495)) (node (lf 11585104749883086422042) (lf 125351439925334) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6913040457) (lf 8191102043237306908684) (lf 6913040457) (lf 6913040457)) (lf 3187075)) (node (node (lf 14564139159) (lf 8412724203990356328502) (lf 14564139159) (lf 14564139159)) (node (lf 98531217821735768159698950) (lf 1130507969470382092) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023543) (lf 855785095276511268) (lf 2023543) (lf 2023543)) (lf 105558888153099)) (node (node (lf 15235063971) (lf 900825485704495168) (lf 15235063971) (lf 15235063971)) (node (lf 102762974726248130400518164) (lf 1130500274633703462) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3162383) (lf 864776898818342940)) (node (node (lf 8707709974640019669132) (lf 119860995244116) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101305051) (lf 693629111553441800) (lf 15101305051) (lf 15101305051)) (lf 3473729) (lf 136350985551916))) (node (node (node (lf 139275) (lf 954863182198292534) (lf 139275) (lf 139275)) (node (lf 12886466742) (lf 9150612004428334268512) (lf 12886466742) (lf 12886466742)) (node (lf 109412288167125515646877738) (lf 8781541968785162420236) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 85765396856843)) (node (node (lf 85232590957989897410068490) (lf 954868679756480570) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5973286921) (lf 1130534358286712852) (lf 5973286921) (lf 5973286921)) (node (lf 136905708437720) (lf 8781505954281794551846) (lf 136905708437720) (lf 136905708437720)) (lf 116556688949259)) (node (node (lf 125355869642884) (lf 1026926274868330560) (lf 125355869642884) (lf 125355869642884)) (node (lf 1777753) (lf 1130534359763107882) (lf 1777753) (lf 1777753)) (lf 3293467) (lf 1008892084881113116)) (node (node (lf 1450157) (lf 136354072559706) (lf 1450157) (lf 1450157)) (node (lf 15034212570) (lf 7969849198544423469064) (lf 15034212570) (lf 15034212570)) (lf 3195211) (lf 94566456573996)))) (node (node (node (node (lf 548899) (lf 13422362676) (lf 548899) (lf 548899)) (node (lf 11437512784544503578646) (lf 1035944469373567060) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15369789603) (lf 7453151215494289850380) (lf 15369789603) (lf 15369789603)) (lf 3277151)) (node (node (lf 10403111059) (lf 7822320307239519846454) (lf 10403111059) (lf 10403111059)) (node (lf 14161584323) (lf 1130484879457419272) (lf 14161584323) (lf 14161584323)) (node (lf 974931) (lf 693636808134836246) (lf 974931) (lf 974931)) (lf 3892740107)) (node (node (lf 121506572181645) (lf 868410) (lf 121506572181645) (lf 121506572181645)) (node (lf 1786059) (lf 1130500273828397082) (lf 1786059) (lf 1786059)) (node (lf 2007229) (lf 891817192172601406) (lf 2007229) (lf 2007229)) (lf 819740897712701468)) (node (node (lf 10994736873683535806474) (lf 119860189937736) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 16711950553) (lf 1130511271360757822) (lf 16711950553) (lf 16711950553)) (lf 3457325) (lf 819749693805723692))) (node (node (node (lf 10000343173) (lf 116554004594740) (lf 10000343173) (lf 10000343173)) (node (lf 9076626847213796245654) (lf 1035944470984310868) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7449927719) (lf 8781343810401557757964) (lf 7449927719) (lf 7449927719)) (lf 3482023)) (node (node (lf 954848892909928580) (lf 8412670160794827784246) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 117111478853765) (lf 1130514566271811592) (lf 117111478853765) (lf 117111478853765)) (node (lf 2056403) (lf 828753601236353050) (lf 2056403) (lf 2056403)) (lf 100064014286859)) (node (node (lf 6375858207) (lf 119855223881786) (lf 6375858207) (lf 6375858207)) (node (lf 14698586323) (lf 138002265882656) (lf 14698586323) (lf 14698586323)) (lf 3514795) (lf 864776894657544220)) (node (node (lf 97318390292645) (lf 1035937872303800392) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410684874907) (lf 1130525566756962392) (lf 120410684874907) (lf 120410684874907)) (lf 3391803) (lf 9150449846254446313516))) (node (node (node (lf 13422895236) (lf 1117012562409111604) (lf 13422895236) (lf 13422895236)) (node (lf 105565801250972) (lf 8456585302) (lf 105565801250972) (lf 105565801250972)) (node (lf 843849) (lf 7453250294686092181516) (lf 843849) (lf 843849)) (lf 3416479)) (node (node (lf 14564139145) (lf 1008906380545622070) (lf 14564139145) (lf 14564139145)) (node (lf 15436677319) (lf 1130485979774369812) (lf 15436677319) (lf 15436677319)) (node (lf 8121147447) (lf 7010555472807673069606) (lf 8121147447) (lf 8121147447)) (lf 105560230330379)) (node (node (lf 1351717) (lf 12885606464) (lf 1351717) (lf 1351717)) (node (lf 121510330671253) (lf 1103490771497566246) (lf 121510330671253) (lf 121510330671253)) (lf 3293455) (lf 900805695837372444)) (node (node (lf 1564849) (lf 14227947604) (lf 1564849) (lf 1564849)) (node (lf 15101304989) (lf 6125057697579801018376) (lf 15101304989) (lf 15101304989)) (lf 3178821) (lf 9150539918246993887276))) (node (node (node (lf 647199) (lf 1026920777309962294) (lf 647199) (lf 647199)) (node (lf 175926223028256) (lf 1117015860944126048) (lf 175926223028256) (lf 175926223028256)) (node (lf 7315742765) (lf 8781650055176219508748) (lf 7315742765) (lf 7315742765)) (lf 1008892084880637963)) (node (node (lf 14631010459) (lf 1026926274868150330) (lf 14631010459) (lf 14631010459)) (node (lf 14564270279) (lf 1130493676490096662) (lf 14564270279) (lf 14564270279)) (node (lf 136905573990584) (lf 7969903258232626429990) (lf 136905573990584) (lf 136905573990584)) (lf 8456421387)) (node (node (lf 127005875298467) (lf 9150566950839874437184) (lf 127005875298467) (lf 127005875298467)) (node (lf 53332287348809) (lf 1103489672657010736) (lf 53332287348809) (lf 53332287348809)) (lf 3522845) (lf 8412697168098940895260)) (node (node (lf 3959857203) (lf 15033253984) (lf 3959857203) (lf 3959857203)) (node (lf 53332690051161) (lf 7969885227341442498568) (lf 53332690051161) (lf 53332690051161)) (lf 3375445) (lf 981884780365135924)))) (node (node (node (node (lf 1597573) (lf 109958276907060) (lf 1597573) (lf 1597573)) (node (lf 101717107957927) (lf 8412697198885266473044) (lf 101717107957927) (lf 101717107957927)) (node (lf 59930162520133) (lf 6272568601973985820684) (lf 59930162520133) (lf 59930162520133)) (lf 3490145)) (node (node (lf 14161240211) (lf 900819989488533558) (lf 14161240211) (lf 14161240211)) (node (lf 15235342531) (lf 134699301470216) (lf 15235342531) (lf 15235342531)) (node (lf 811059) (lf 7305658333195195957270) (lf 811059) (lf 811059)) (lf 116553870114827)) (node (node (lf 990895282651873420) (lf 1008922871206674490) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 6375989323) (lf 1130514567479771162) (lf 6375989323) (lf 6375989323)) (node (lf 1126034063100707004) (lf 1071965575314260038) (lf 1126034063100707004) (lf 1126034063100707004)) (lf 85769020932124)) (node (node (lf 1417261) (lf 13422641224) (lf 1417261) (lf 1417261)) (node (lf 52233044189259) (lf 1130522266477199422) (lf 52233044189259) (lf 52233044189259)) (lf 3309873) (lf 1008900880973856812))) (node (node (node (lf 11074117765) (lf 1117009263874179124) (lf 11074117765) (lf 11074117765)) (node (lf 16711622839) (lf 1026940568519524438) (lf 16711622839) (lf 16711622839)) (node (lf 135805726941351) (lf 855760899175350284) (lf 135805726941351) (lf 135805726941351)) (lf 3506547)) (node (node (lf 84023517546408279781031942) (lf 100062672371766) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 954873085387358340) (lf 1130525561388253192) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9224480056518695862450) (lf 792724797103849504) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 116553870163979)) (node (node (lf 10625756967207516225564) (lf 125352782102586) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 14698569875) (lf 1103473179177041956) (lf 14698569875) (lf 14698569875)) (lf 3211529) (lf 1008892084880883740)) (node (node (lf 97318390243469) (lf 8486511190180933402696) (lf 97318390243469) (lf 97318390243469)) (node (lf 9224371956382669815962) (lf 630578716770140168) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3522875) (lf 900814491930394668))) (node (node (node (lf 614411) (lf 1035953265466703924) (lf 614411) (lf 614411)) (node (lf 69823350956087) (lf 1026940568922259546) (lf 69823350956087) (lf 69823350956087)) (node (lf 61030211084363) (lf 909828289194442764) (lf 61030211084363) (lf 61030211084363)) (lf 3539325)) (node (node (lf 972878684649324680) (lf 1035927976967716918) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 4899528773) (lf 1130493676355878932) (lf 4899528773) (lf 4899528773)) (node (lf 7986798679) (lf 882806693175001126) (lf 7986798679) (lf 7986798679)) (lf 15301640203)) (node (node (lf 6778429477) (lf 126456722931776) (lf 6778429477) (lf 6778429477)) (node (lf 9003002017000365523092) (lf 1103512761730449446) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3277077) (lf 125354795368476)) (node (node (lf 1958059) (lf 15435874390) (lf 1958059) (lf 1958059)) (node (lf 53332690034775) (lf 828753600028393480) (lf 53332690034775) (lf 53332690034775)) (lf 3342661) (lf 1116987273641639980))) (node (node (node (lf 3288473613) (lf 100064014319670) (lf 3288473613) (lf 3288473613)) (node (lf 106115557171377) (lf 125352782151780) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906676909) (lf 7010456383720266088468) (lf 15906676909) (lf 15906676909)) (lf 94561490010123)) (node (node (lf 18143888236565) (lf 105561572507706) (lf 18143888236565) (lf 18143888236565)) (node (lf 13490495625) (lf 1130500273559961622) (lf 13490495625) (lf 13490495625)) (node (lf 1007707) (lf 972878685991010346) (lf 1007707) (lf 1007707)) (lf 123152416636939)) (node (node (lf 2617548809) (lf 1008911876761583680) (lf 2617548809) (lf 2617548809)) (node (lf 66526963769429) (lf 1103500667773452336) (lf 66526963769429) (lf 66526963769429)) (lf 3277089) (lf 981870489130188828)) (node (node (lf 12282388627) (lf 15301689444) (lf 12282388627) (lf 12282388627)) (node (lf 1585320401457348696) (lf 8781623031379431981064) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3539285) (lf 475188))))) (node (node (node (node (node (lf 155655) (lf 900825483422728244) (lf 155655) (lf 155655)) (node (lf 1499191) (lf 15436071014) (lf 1499191) (lf 1499191)) (node (lf 15101305049) (lf 6124985642184786214924) (lf 15101305049) (lf 15101305049)) (lf 3227993)) (node (node (lf 1543675923) (lf 8043645207327418089526) (lf 1543675923) (lf 1543675923)) (node (lf 106115490054320) (lf 16845283360) (lf 106115490054320) (lf 106115490054320)) (node (lf 1648378493627318350) (lf 101165002129428) (lf 1648378493627318350) (lf 1648378493627318350)) (lf 954857684640038923)) (node (node (lf 10478164980977407000588) (lf 109959619084346) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 58829979607107) (lf 1130522263792844822) (lf 58829979607107) (lf 58829979607107)) (node (lf 893021) (lf 909828291610361904) (lf 893021) (lf 893021)) (lf 125352782102539)) (node (node (lf 3288637449) (lf 1035933474525855808) (lf 3288637449) (lf 3288637449)) (node (lf 136904298930389) (lf 104465953628222) (lf 136904298930389) (lf 136904298930389)) (lf 3162411) (lf 1026906485403975708))) (node (node (node (lf 872488965) (lf 14630469684) (lf 872488965) (lf 872488965)) (node (lf 135802102669463) (lf 8486511196778003169364) (lf 135802102669463) (lf 135802102669463)) (node (lf 1099008066820260036) (lf 6272586616372495335436) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3359083)) (node (node (lf 10182836931262867980292) (lf 126456051843126) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 55531042054213) (lf 1130500272620437512) (lf 55531042054213) (lf 55531042054213)) (node (lf 2007267) (lf 8781623039076013375510) (lf 2007267) (lf 2007267)) (lf 100059450884107)) (node (node (lf 4228128799) (lf 7114244154) (lf 4228128799) (lf 4228128799)) (node (lf 1843401) (lf 137999715434528) (lf 1843401) (lf 1843401)) (node (lf 14093884496544902398014) (lf 8191327250706466537534) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 100066027552796)) (node (node (lf 59926672416781) (lf 8412670170690432434248) (lf 59926672416781) (lf 59926672416781)) (node (lf 50033349713947) (lf 1130514570432561222) (lf 50033349713947) (lf 50033349713947)) (lf 3506485) (lf 819749697295401004))) (node (node (node (lf 7231862348606289805445) (lf 7114244148) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11585104751532957909034) (lf 123152416637014) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1108012517094375590) (lf 828753600296828940) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3449251)) (node (node (lf 14563860629) (lf 8486484158687564480566) (lf 14563860629) (lf 14563860629)) (node (lf 56630687948871) (lf 1103472078054785036) (lf 56630687948871) (lf 56630687948871)) (node (lf 2040053) (lf 828753601907441700) (lf 2040053) (lf 2040053)) (lf 136347495383051)) (node (node (lf 11208532131) (lf 136347898544186) (lf 11208532131) (lf 11208532131)) (node (lf 102762974726248130400632900) (lf 1103500666968145956) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3195149) (lf 8043645193033766928412)) (node (node (lf 8707709976289488486564) (lf 109959619362888) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510321749) (lf 6124985639985762959368) (lf 6510321749) (lf 6510321749)) (lf 3375425) (lf 125355869110316))) (node (node (node (lf 10470137988) (lf 136347898544180) (lf 10470137988) (lf 10470137988)) (node (lf 11732696719620923932702) (lf 119855224012890) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 109412288176133265261609034) (lf 7453376395475658784780) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3506559)) (node (node (lf 85231410240267290920763402) (lf 1116992771602710582) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5973286981) (lf 1130514567077117972) (lf 5973286981) (lf 5973286981)) (node (lf 16577781943) (lf 1071957877524906022) (lf 16577781943) (lf 16577781943)) (lf 1032203)) (node (node (lf 125355869642914) (lf 954868681233039424) (lf 125355869642914) (lf 125355869642914)) (node (lf 52232641372183) (lf 1130514568553513002) (lf 52232641372183) (lf 52232641372183)) (lf 3195163) (lf 8265096193911231774748)) (node (node (lf 4362477613) (lf 125358956118106) (lf 4362477613) (lf 4362477613)) (node (lf 105785658223678075989245982) (lf 7305703361494888349704) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3293511) (lf 9150593961442522431532)))) (node (node (node (node (lf 548875) (lf 1035933474257109044) (lf 548875) (lf 548875)) (node (lf 65425170161703) (lf 981901273039814740) (lf 65425170161703) (lf 65425170161703)) (node (lf 7181492323) (lf 7010429357724455305228) (lf 7181492323) (lf 7181492323)) (lf 3440987)) (node (node (lf 10403094675) (lf 864791191127326774) (lf 10403094675) (lf 10403094675)) (node (lf 5033746499) (lf 138003608412254) (lf 5033746499) (lf 5033746499)) (node (lf 15973843120) (lf 6494001592850987663380) (lf 15973843120) (lf 15973843120)) (lf 1026915279751708683)) (node (node (lf 103914386186381) (lf 15033172026) (lf 103914386186381) (lf 103914386186381)) (node (lf 99740291233317385788735498) (lf 1130493676758532122) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056381) (lf 8191327243009885143088) (lf 2056381) (lf 2056381)) (lf 8412490002516081475612)) (node (node (lf 1400875) (lf 1116998269160849472) (lf 1400875) (lf 1400875)) (node (lf 16711885013) (lf 138002266783818) (lf 16711885013) (lf 16711885013)) (lf 3375405) (lf 1116978477548781596))) (node (node (node (lf 4630618117) (lf 868404) (lf 4630618117) (lf 4630618117)) (node (lf 135801968320663) (lf 1026937270387376212) (lf 135801968320663) (lf 135801968320663)) (node (lf 1892455) (lf 7305604284502109274124) (lf 1892455) (lf 1892455)) (lf 3285391)) (node (node (lf 117108525670547) (lf 954863182332723254) (lf 117108525670547) (lf 117108525670547)) (node (lf 125907571876035) (lf 1103489669972656136) (lf 125907571876035) (lf 125907571876035)) (node (lf 2023635) (lf 855768595756744730) (lf 2023635) (lf 2023635)) (lf 1008906378532012043)) (node (node (lf 6375596059) (lf 1035947767908483130) (lf 6375596059) (lf 6375596059)) (node (lf 6107603027) (lf 138001460477984) (lf 6107603027) (lf 6107603027)) (lf 3318163) (lf 819740901202378780)) (node (node (lf 11068532859376786292748) (lf 954873080621727816) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 104576584816600607743361050) (lf 1130522267282505802) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3424567) (lf 1035922479140782124))) (node (node (node (lf 581639) (lf 1026940568519524404) (lf 581639) (lf 581639)) (node (lf 12953559213) (lf 125352782102614) (lf 12953559213) (lf 12953559213)) (node (lf 843877) (lf 828755799320117260) (lf 843877) (lf 843877)) (lf 3219847)) (node (node (lf 12416360585) (lf 8486511180285328752694) (lf 12416360585) (lf 12416360585)) (node (lf 13423403202) (lf 1130514566540247052) (lf 13423403202) (lf 13423403202)) (node (lf 8523817079) (lf 1071957877390688292) (lf 8523817079) (lf 8523817079)) (lf 1008911876090232843)) (node (node (lf 12013887651) (lf 9150485886046581620800) (lf 12013887651) (lf 12013887651)) (node (lf 119311307530437) (lf 134702523793446) (lf 119311307530437) (lf 119311307530437)) (lf 3211535) (lf 109961632350236)) (node (node (lf 8707709976289488437388) (lf 123159530176596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14832853205) (lf 7969687068957837836296) (lf 14832853205) (lf 14832853205)) (lf 3506497) (lf 11543756844))) (node (node (node (lf 253969) (lf 100061329965110) (lf 253969) (lf 253969)) (node (lf 1581121) (lf 1026943868799320160) (lf 1581121) (lf 1581121)) (node (lf 109412288176132714901618730) (lf 7969903243938975268876) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 85765799510027)) (node (node (lf 120407060603027) (lf 105558888153146) (lf 120407060603027) (lf 120407060603027)) (node (lf 13490512069) (lf 1130488178931875862) (lf 13490512069) (lf 13490512069)) (node (lf 136905708437688) (lf 7969885243834116915238) (lf 136905708437688) (lf 136905708437688)) (lf 123151745466379)) (node (node (lf 1368103) (lf 105561572687936) (lf 1368103) (lf 1368103)) (node (lf 53332287348821) (lf 134702523875376) (lf 53332287348821) (lf 53332287348821)) (lf 3375389) (lf 85769021210652)) (node (node (lf 1581233) (lf 14630764634) (lf 1581233) (lf 1581233)) (node (lf 1835231) (lf 8191210127429340741640) (lf 1835231) (lf 1835231)) (lf 3244363) (lf 1116987274044571692)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954873077803057204) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11437512780695877238806) (lf 1117009263874195540) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15504007363) (lf 7969660049559096819724) (lf 15504007363) (lf 15504007363)) (lf 3318163)) (node (node (lf 12013723795) (lf 8265042165009354391606) (lf 12013723795) (lf 12013723795)) (node (lf 15235326147) (lf 1103464381204840456) (lf 15235326147) (lf 15235326147)) (node (lf 974899) (lf 7010456384819777716246) (lf 974899) (lf 974899)) (lf 105557411659787)) (node (node (lf 846763051944411276) (lf 16643981370) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14631395522) (lf 138001058578458) (lf 14631395522) (lf 14631395522)) (node (lf 1941725) (lf 909831590682116158) (lf 1941725) (lf 1941725)) (lf 85767678754844)) (node (node (lf 10994736881380184383498) (lf 123158724870216) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 16711885001) (lf 1130512370872401982) (lf 16711885001) (lf 16711885001)) (lf 3506477) (lf 900814488306352172))) (node (node (node (lf 11074084997) (lf 981901273039798324) (lf 11074084997) (lf 11074084997)) (node (lf 9076653868811560468630) (lf 116556689129556) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6912794663) (lf 738667307118886924) (lf 6912794663) (lf 6912794663)) (lf 3359091)) (node (node (lf 1237015) (lf 954863183674900534) (lf 1237015) (lf 1237015)) (node (lf 125907571875973) (lf 1103500665089097736) (lf 125907571875973) (lf 125907571875973)) (node (lf 2056371) (lf 909828290133966874) (lf 2056371) (lf 2056371)) (lf 105557411708939)) (node (node (lf 53330676293661) (lf 123152416636986) (lf 53330676293661) (lf 53330676293661)) (node (lf 14295916739) (lf 138003205521440) (lf 14295916739) (lf 14295916739)) (lf 3547567) (lf 10469457948)) (node (node (lf 95119232770189) (lf 1117002666804428872) (lf 95119232770189) (lf 95119232770189)) (node (lf 9224371956933029675210) (lf 1130534363252768862) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3440955) (lf 109962706092076))) (node (node (node (lf 106507) (lf 119855223881780) (lf 106507) (lf 106507)) (node (lf 1564735) (lf 136347898544214) (lf 1564735) (lf 1564735)) (node (lf 991333) (lf 7969759128750899150860) (lf 991333) (lf 991333)) (lf 3441021)) (node (node (lf 101165137297544) (lf 8486529194683838267446) (lf 101165137297544) (lf 101165137297544)) (node (lf 15436669122) (lf 1130488178797658132) (lf 15436669122) (lf 15436669122)) (node (lf 8523800679) (lf 7305703377987562766374) (lf 8523800679) (lf 8523800679)) (lf 105561572507659)) (node (node (lf 3557072931) (lf 119859653066816) (lf 3557072931) (lf 3557072931)) (node (lf 9003002018649834406084) (lf 1130512369261789222) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3326223) (lf 116558702215196)) (node (node (lf 1958065) (lf 136353669906516) (lf 1958065) (lf 1958065)) (node (lf 14832803997) (lf 6493992579054663139336) (lf 14832803997) (lf 14832803997)) (lf 3195205) (lf 981879282807259180))) (node (node (node (lf 9961593097067841011718) (lf 1035927976698921014) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 175926222913568) (lf 123153758896224) (lf 175926222913568) (lf 175926222913568)) (node (lf 7315693613) (lf 6051225691885624573972) (lf 7315693613) (lf 7315693613)) (lf 1026906483658555403)) (node (node (lf 119857237680274) (lf 1035933474257109050) (lf 119857237680274) (lf 119857237680274)) (node (lf 13490512009) (lf 1130494776001740822) (lf 13490512009) (lf 13490512009)) (node (lf 2056315) (lf 8781650069469870669862) (lf 2056315) (lf 2056315)) (lf 1008926169741606923)) (node (node (lf 15503646887) (lf 981890280339488832) (lf 15503646887) (lf 15503646887)) (node (lf 66526963769431) (lf 1103490772168654896) (lf 66526963769431) (lf 66526963769431)) (lf 3178785) (lf 8486484144393913319452)) (node (node (lf 3557187603) (lf 136354475212896) (lf 3557187603) (lf 3557187603)) (node (lf 53332690051105) (lf 8781541966586139164680) (lf 53332690051105) (lf 53332690051105)) (lf 3391829) (lf 1026920777309929524)))) (node (node (node (node (lf 1335443) (lf 1117002666804314164) (lf 1335443) (lf 1335443)) (node (lf 101717107957911) (lf 8486484175180238897236) (lf 101717107957911) (lf 101717107957911)) (node (lf 7315693637) (lf 7453160222693544607756) (lf 7315693637) (lf 7315693637)) (lf 3514795)) (node (node (lf 7748434236364146507923) (lf 116560447045686) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 14161633475) (lf 137997836353544) (lf 14161633475) (lf 14161633475)) (node (lf 679987) (lf 7305766419586253045782) (lf 679987) (lf 679987)) (lf 5771788299)) (node (node (lf 8117414155484147122316) (lf 116555346772026) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7449731147) (lf 1130522264061280282) (lf 7449731147) (lf 7449731147)) (node (lf 69826975227967) (lf 7969885257028256448574) (lf 69826975227967) (lf 69826975227967)) (lf 1116978477548339228)) (node (node (lf 26941055131685) (lf 136352864600136) (lf 26941055131685) (lf 26941055131685)) (node (lf 52233044189211) (lf 1130525565012131902) (lf 52233044189211) (lf 52233044189211)) (lf 3375413) (lf 1116987273641361452))) (node (node (node (lf 13221601413) (lf 116556688949300) (lf 13221601413) (lf 13221601413)) (node (lf 16711688377) (lf 1035947767908483158) (lf 16711688377) (lf 16711688377)) (node (lf 131407143297191) (lf 882782497342226444) (lf 131407143297191) (lf 131407143297191)) (lf 3252619)) (node (node (lf 12282159251) (lf 1116992771199778870) (lf 12282159251) (lf 12282159251)) (node (lf 8412670170696942895236) (lf 1130534357481406472) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 991349) (lf 101166210138144) (lf 991349) (lf 991349)) (lf 5771837451)) (node (node (lf 10625756967207516225552) (lf 126450951569466) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 981901281160872082) (lf 1130494776941264932) (lf 981901281160872082) (lf 981901281160872082)) (lf 3227913) (lf 85769020981276)) (node (node (lf 130304007577741) (lf 9150593976835685220424) (lf 130304007577741) (lf 130304007577741)) (node (lf 1810525) (lf 6124949611188743929864) (lf 1810525) (lf 1810525)) (lf 3244351) (lf 116559775957036))) (node (node (node (lf 80999653353768227677749252) (lf 1117018059967332404) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 69823350956063) (lf 1035947768177016922) (lf 69823350956063) (lf 69823350956063)) (node (lf 61030211084331) (lf 972878683977744396) (lf 61030211084331) (lf 61030211084331)) (lf 3359103)) (node (node (lf 118759605059720) (lf 9150620988537844842550) (lf 118759605059720) (lf 118759605059720)) (node (lf 40136939708425) (lf 1130494775867523092) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798647) (lf 891813892429758502) (lf 7986798647) (lf 7986798647)) (lf 15435874315)) (node (node (lf 55528894341157) (lf 12885770304) (lf 55528894341157) (lf 55528894341157)) (node (lf 9003002018649834291348) (lf 1130534359494672422) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3162391) (lf 126454307012636)) (node (node (lf 1564839) (lf 868438) (lf 1564839) (lf 1564839)) (node (lf 69825498701915) (lf 7010510420318724866056) (lf 69825498701915) (lf 69825498701915)) (lf 3162439) (lf 94566456410156))) (node (node (node (lf 2214731785) (lf 7379562420672666271798) (lf 2214731785) (lf 2214731785)) (node (lf 869299194305118384) (lf 126452293779558) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1957999) (lf 7231817312605183361044) (lf 1957999) (lf 1957999)) (lf 819749693805658123)) (node (node (lf 18143888236557) (lf 13422362682) (lf 18143888236557) (lf 18143888236557)) (node (lf 14564270217) (lf 138001058545686) (lf 14564270217) (lf 14564270217)) (node (lf 1007675) (lf 999900283755282474) (lf 1007675) (lf 1007675)) (lf 1117015860944044043)) (node (node (lf 319525) (lf 9150593972437638709312) (lf 319525) (lf 319525)) (node (lf 66526426865737) (lf 1130522265537675312) (lf 66526426865737) (lf 66526426865737)) (lf 3211559) (lf 9150593952646429409308)) (node (node (lf 1387172460461703204) (lf 136354743648356) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12986944728738600517664) (lf 5534689831825006821388) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3359063) (lf 5771837492))))) (node (node (node (node (node (lf 548871) (lf 12885426228) (lf 548871) (lf 548871)) (node (lf 34638307680295) (lf 16643981418) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709958095064) (lf 6272559594774731063308) (lf 123709958095064) (lf 123709958095064)) (lf 3277145)) (node (node (lf 1812111379) (lf 8265006136212335362102) (lf 1812111379) (lf 1812111379)) (node (lf 1597507) (lf 138000118751274) (lf 1597507) (lf 1597507)) (node (lf 1648386740300070990) (lf 855765297221861396) (lf 1648386740300070990) (lf 1648386740300070990)) (lf 94563771711499)) (node (node (lf 10478164982626875768844) (lf 14227767354) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12175256455500754599946) (lf 1130525562327777302) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1711434936395595868) (lf 972878686393663536) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 136347495776267)) (node (node (lf 401445) (lf 1035933475868033088) (lf 401445) (lf 401445)) (node (lf 15101272277) (lf 138001461477438) (lf 15101272277) (lf 15101272277)) (lf 3195179) (lf 1035913683316555804))) (node (node (node (lf 1409359877) (lf 15033172020) (lf 1409359877) (lf 1409359877)) (node (lf 105015642841239) (lf 9150593983432754987092) (lf 105015642841239) (lf 105015642841239)) (node (lf 1099008066820260004) (lf 828747003226963980) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3391851)) (node (node (lf 10182981046450943836164) (lf 12214681654) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11953868501719538221060) (lf 134702523547656) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 2007219) (lf 738675003700281370) (lf 2007219) (lf 2007219)) (lf 864791188308672523)) (node (node (lf 6375612447) (lf 136347495612474) (lf 6375612447) (lf 6375612447)) (node (lf 1835208) (lf 137999849668640) (lf 1835208) (lf 1835208)) (node (lf 3219847) (lf 7969885260326791331908) (lf 3219847) (lf 3219847)) (lf 7822239228152575868956)) (node (node (lf 59926403915789) (lf 8486457146985404858440) (lf 59926403915789) (lf 59926403915789)) (node (lf 104576584825608357357961290) (lf 1130525565549002822) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3522869) (lf 819749698637578284))) (node (node (node (lf 73735) (lf 136347495612468) (lf 73735) (lf 73735)) (node (lf 11585104751532957909018) (lf 1117015860944044118) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1108016365720617126) (lf 7010510422517748121612) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3506553)) (node (node (lf 12416376969) (lf 981884781439172662) (lf 12416376969) (lf 12416376969)) (node (lf 98530627489893313900199942) (lf 1130494775330652172) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007269) (lf 7305658340891777351716) (lf 2007269) (lf 2007269)) (lf 8456192011)) (node (node (lf 11476967587) (lf 109964048269376) (lf 11476967587) (lf 11476967587)) (node (lf 102762974726248130400632852) (lf 1130534359360454692) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3244301) (lf 8265006121918684200988)) (node (node (lf 8707655931444491223180) (lf 1117002667207360584) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6510321693) (lf 6493920521460625080328) (lf 6510321693) (lf 6510321693)) (lf 3408193) (lf 126455380754476))) (node (node (node (lf 11543879812) (lf 900819985864540214) (lf 11543879812) (lf 11543879812)) (node (lf 11732696719070832541726) (lf 1117012562812010586) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 109412288176133265261609002) (lf 7969885229540465754124) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3539327)) (node (node (lf 85232590831888008332066826) (lf 900825483422728250) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 48933166948361) (lf 1103500665894404116) (lf 48933166948361) (lf 48933166948361)) (node (lf 2039929) (lf 7305766428382346068006) (lf 2039929) (lf 2039929)) (lf 116554004594699)) (node (node (lf 1026915284114751620) (lf 954868682575216704) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 103367511432038939215151174) (lf 1130522265135022122) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3244315) (lf 9150539909450900865052)) (node (node (lf 4362477585) (lf 126458467762266) (lf 4362477585) (lf 4362477585)) (node (lf 15034212570) (lf 855785093397463048) (lf 15034212570) (lf 15034212570)) (lf 3342663) (lf 9150611975841031946284)))) (node (node (node (node (lf 286739) (lf 105560230330420) (lf 286739) (lf 286739)) (node (lf 11437260579116744491030) (lf 1008922871206690900) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15504023779) (lf 7231790286609372577804) (lf 15504023779) (lf 15504023779)) (lf 3490139)) (node (node (lf 12013707411) (lf 9150449851752004452406) (lf 12013707411) (lf 12013707411)) (node (lf 13356277955) (lf 1130480481410842632) (lf 13356277955) (lf 13356277955)) (node (lf 958563) (lf 828753600833699860) (lf 958563) (lf 958563)) (lf 94566456066059)) (node (node (lf 121506572230797) (lf 15301640250) (lf 121506572230797) (lf 121506572230797)) (node (lf 14631395522) (lf 1130494776270176282) (lf 14631395522) (lf 14631395522)) (node (lf 2007277) (lf 8781623053369664536624) (lf 2007277) (lf 2007277)) (lf 774704904928591900)) (node (node (lf 58827831877675) (lf 116561655005256) (lf 58827831877675) (lf 58827831877675)) (node (lf 136904298930377) (lf 134704671424600) (lf 136904298930377) (lf 136904298930377)) (lf 3391789) (lf 85770363551772))) (node (node (node (lf 4630683653) (lf 16643981364) (lf 4630683653) (lf 4630683653)) (node (lf 9076653869361651925158) (lf 9150611997831264501844) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7449927779) (lf 7453178237092054122508) (lf 7449927779) (lf 7449927779)) (lf 3309935)) (node (node (lf 14295474325) (lf 8043735279319965663286) (lf 14295474325) (lf 14295474325)) (node (lf 125908377182403) (lf 1103490769484300296) (lf 125908377182403) (lf 125908377182403)) (node (lf 2023603) (lf 882790193923620890) (lf 2023603) (lf 2023603)) (lf 100062672109575)) (node (node (lf 4228112407) (lf 119853881704506) (lf 4228112407) (lf 4228112407)) (node (lf 6107619411) (lf 138001863180320) (lf 6107619411) (lf 6107619411)) (lf 3416479) (lf 9150404801462079504412)) (node (node (lf 11068532857727317475340) (lf 1008916274136924232) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 122610245066907) (lf 1130525565817438282) (lf 122610245066907) (lf 122610245066907)) (lf 3522871) (lf 1116987273641410604))) (node (node (node (lf 1122313) (lf 1035947767908483124) (lf 1122313) (lf 1122313)) (node (lf 12953559197) (lf 1117019159478976598) (lf 12953559197) (lf 12953559197)) (node (lf 8121016393) (lf 7010528436916257636364) (lf 8121016393) (lf 8121016393)) (lf 3375485)) (node (node (lf 14563844233) (lf 1008906379203444790) (lf 14563844233) (lf 14563844233)) (node (lf 126457260597442) (lf 1130525561656688652) (lf 126457260597442) (lf 126457260597442)) (node (lf 8121147495) (lf 828755801064947750) (lf 8121147495) (lf 8121147495)) (lf 1026926274868150283)) (node (node (lf 15235113123) (lf 900825487046672448) (lf 15235113123) (lf 15235113123)) (node (lf 121510599237829) (lf 138001058676774) (lf 121510599237829) (lf 121510599237829)) (lf 3244303) (lf 8486403079600620503068)) (node (node (lf 1450155) (lf 125358553464916) (lf 1450155) (lf 1450155)) (node (lf 14832853149) (lf 747672307484590088) (lf 14832853149) (lf 14832853149)) (lf 3522881) (lf 954857684774584364))) (node (node (node (lf 647185) (lf 981884780365168694) (lf 647185) (lf 647185)) (node (lf 35738356162593) (lf 9150621011627589025888) (lf 35738356162593) (lf 35738356162593)) (node (lf 1941613) (lf 8191264172823892541452) (lf 1941613) (lf 1941613)) (lf 864776894657298443)) (node (node (lf 10470252690) (lf 981890277923356730) (lf 10470252690) (lf 10470252690)) (node (lf 119310502125765) (lf 137998775877654) (lf 119310502125765) (lf 119310502125765)) (node (lf 1121531563521802424) (lf 8191246172719034187814) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 126450683002891)) (node (node (lf 6912663591) (lf 8412697187890150195264) (lf 6912663591) (lf 6912663591)) (node (lf 48934106603593) (lf 138001058758704) (lf 48934106603593) (lf 48934106603593)) (lf 3440925) (lf 1116978477548617756)) (node (node (lf 12953460909) (lf 125359358771296) (lf 12953460909) (lf 12953460909)) (node (lf 1827034) (lf 7305793433487435923464) (lf 1827034) (lf 1827034)) (lf 3260747) (lf 954863182198259764)))) (node (node (node (node (lf 1204357) (lf 109956934729780) (lf 1204357) (lf 1204357)) (node (lf 11437512784544503480342) (lf 116556688965716) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15504007331) (lf 8191020978444014092300) (lf 15504007331) (lf 15504007331)) (lf 3408225)) (node (node (lf 14161207443) (lf 900819988146356278) (lf 14161207443) (lf 14161207443)) (node (lf 13624729795) (lf 1130485978969063432) (lf 13624729795) (lf 13624729795)) (node (lf 1007699) (lf 855766396733489174) (lf 1007699) (lf 1007699)) (lf 109955995041803)) (node (node (lf 990878240020267148) (lf 1032250) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14631395522) (lf 1130507970409906202) (lf 14631395522) (lf 14631395522)) (node (lf 1941693) (lf 972881985465417790) (lf 1941693) (lf 1941693)) (lf 981870486713958428)) (node (node (lf 10994736881380117200906) (lf 125357748158536) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1117015867454554312) (lf 909831586185822270) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3522861) (lf 11543150636))) (node (node (node (lf 13221568645) (lf 1008922871206674484) (lf 13221568645) (lf 13221568645)) (node (lf 12953526455) (lf 1117009264277127252) (lf 12953526455) (lf 12953526455)) (node (lf 61029808136231) (lf 747674506507845644) (lf 61029808136231) (lf 61029808136231)) (lf 3391859)) (node (node (lf 10256632915856606773254) (lf 954863185017077814) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 125908377182341) (lf 1130522262853320712) (lf 125908377182341) (lf 125908377182341)) (node (lf 1859795) (lf 7453340374375221149722) (lf 1859795) (lf 1859795)) (lf 109955995090955)) (node (node (lf 10625612834976808796176) (lf 1117015860944044090) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14295916691) (lf 138003608223776) (lf 14295916691) (lf 14295916691)) (lf 3383707) (lf 954848888547131420)) (node (node (lf 130303739125901) (lf 9150566955237920948296) (lf 130303739125901) (lf 130303739125901)) (node (lf 9224371956933029675162) (lf 5460866824533992112136) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3473723) (lf 8486403088396713525292))) (node (node (node (lf 221195) (lf 1026943867054456884) (lf 221195) (lf 221195)) (node (lf 35738356244535) (lf 8486511200076538052698) (lf 35738356244535) (lf 35738356244535)) (node (lf 827465) (lf 8191120057635816423436) (lf 827465) (lf 827465)) (lf 3473789)) (node (node (lf 118757323341960) (lf 1026920777712959542) (lf 118757323341960) (lf 118757323341960)) (node (lf 1646665) (lf 137998641659924) (lf 1646665) (lf 1646665)) (node (lf 8523800663) (lf 7969786164642314584102) (lf 8523800663) (lf 8523800663)) (lf 109959619084299)) (node (node (lf 3557138469) (lf 123158187999296) (lf 3557138469) (lf 3557138469)) (node (lf 9003002018649834406036) (lf 1130514568285077542) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3195157) (lf 10469687324)) (node (node (lf 1400999) (lf 14228111444) (lf 1400999) (lf 1400999)) (node (lf 1008927827197329564) (lf 828752500516749320) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3227973) (lf 1008900880974135340))) (node (node (node (lf 1140957193) (lf 100062672142390) (lf 1140957193) (lf 1140957193)) (node (lf 106115691421873) (lf 1117015861346893920) (lf 106115691421873) (lf 106115691421873)) (node (lf 1941733) (lf 6125012668180596998164) (lf 1941733) (lf 1941733)) (lf 85769020735499)) (node (node (lf 14631002258) (lf 105560230330426) (lf 14631002258) (lf 14631002258)) (node (lf 119310502125705) (lf 1130496975025029142) (lf 119310502125705) (lf 119310502125705)) (node (lf 1040507) (lf 7453277332776530870314) (lf 1040507) (lf 1040507)) (lf 119855223881739)) (node (node (lf 126456052375714) (lf 8412724209487914467392) (lf 126456052375714) (lf 126456052375714)) (node (lf 66526426882121) (lf 1130512369932877872) (lf 66526426882121) (lf 66526426882121)) (lf 3211553) (lf 981870487788011548)) (node (node (lf 3959873587) (lf 15033417824) (lf 3959873587) (lf 3959873587)) (node (lf 53332690018337) (lf 7969903241739952013320) (lf 53332690018337) (lf 53332690018337)) (lf 3424597) (lf 100062672109620)))) (node (node (node (node (lf 1597587) (lf 109959619084340) (lf 1597587) (lf 1597587)) (node (lf 105015777091751) (lf 9150566961834990714964) (lf 105015777091751) (lf 105015777091751)) (node (lf 6778560549) (lf 8781325796003048243212) (lf 6778560549) (lf 6778560549)) (lf 3424613)) (node (node (lf 1220629) (lf 119858981978166) (lf 1220629) (lf 1220629)) (node (lf 15235375299) (lf 1103472077786349576) (lf 15235375299) (lf 15235375299)) (node (lf 111830139851395718072385586) (lf 7969849206241004863510) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 125351036878859)) (node (node (lf 990895282651824268) (lf 1117009263874179130) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 6375989319) (lf 1130525562596212762) (lf 6375989319) (lf 6375989319)) (node (lf 69826438225983) (lf 8191246185913173721150) (lf 69826438225983) (lf 69826438225983)) (lf 85770363109404)) (node (node (lf 26941055131661) (lf 13422805064) (lf 26941055131661) (lf 26941055131661)) (node (lf 51133398212635) (lf 1130534361105285182) (lf 51133398212635) (lf 51133398212635)) (lf 3391797) (lf 100067101294636))) (node (node (node (lf 11074183301) (lf 119852807929908) (lf 11074183301) (lf 11074183301)) (node (lf 136352328261814) (lf 1117012562409111638) (lf 136352328261814) (lf 136352328261814)) (node (lf 1108016365720846534) (lf 891789696731185164) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3375481)) (node (node (lf 12215050386) (lf 100064014549046) (lf 12215050386) (lf 12215050386)) (node (lf 1026937276696404100) (lf 1130484879725854732) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 958565) (lf 111063023042592) (lf 958565) (lf 958565)) (lf 125351036928011)) (node (node (lf 1335331) (lf 126452293746746) (lf 1335331) (lf 1335331)) (node (lf 1744981) (lf 1130500274499485732) (lf 1744981) (lf 1744981)) (lf 3260681) (lf 1116978477548388380)) (node (node (lf 103915460010125) (lf 9150611991234194735176) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510321755) (lf 6493884492663606050824) (lf 6510321755) (lf 6510321755)) (lf 3277119) (lf 11543429164))) (node (node (node (lf 9887580933094851559428) (lf 125352782102580) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 69823216705591) (lf 9150621008329054142554) (lf 69823216705591) (lf 69823216705591)) (node (lf 61030076801099) (lf 7305766414088694906892) (lf 61030076801099) (lf 61030076801099)) (lf 3383707)) (node (node (lf 118759605043336) (lf 1035927978309894198) (lf 118759605043336) (lf 118759605043336)) (node (lf 5973286983) (lf 1103478675661520916) (lf 5973286983) (lf 5973286983)) (node (lf 7986667575) (lf 909828290939273254) (lf 7986667575) (lf 7986667575)) (lf 868363)) (node (node (lf 125905692565667) (lf 136352327729216) (lf 125905692565667) (lf 125905692565667)) (node (lf 52232775721031) (lf 1130500274902138922) (lf 52232775721031) (lf 52232775721031)) (lf 3227927) (lf 136349911810076)) (node (node (lf 1958055) (lf 16643981398) (lf 1958055) (lf 1958055)) (node (lf 69825498701911) (lf 7305658325498614562824) (lf 69825498701911) (lf 69825498701911)) (lf 3211591) (lf 8486484153190006341676))) (node (node (node (lf 3288473609) (lf 105565330604086) (lf 3288473609) (lf 3288473609)) (node (lf 106115624304824) (lf 136347898544234) (lf 106115624304824) (lf 106115624304824)) (node (lf 69826438324327) (lf 7305604288900155785236) (lf 69826438324327) (lf 69826438324327)) (lf 94561892663307)) (node (node (lf 15944730714125) (lf 1035937872303685690) (lf 15944730714125) (lf 15944730714125)) (node (lf 972888033719779464) (lf 1130507970141470742) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2056411) (lf 7453340383171314171946) (lf 2056411) (lf 2056411)) (lf 123153758814219)) (node (node (lf 3288653833) (lf 1008911878103760960) (lf 3288653833) (lf 3288653833)) (node (lf 66526963769417) (lf 1103503966308384816) (lf 66526963769417) (lf 66526963769417)) (lf 3227943) (lf 1008892086894460956)) (node (node (lf 1387172460461703188) (lf 15301853284) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1585320401323098144) (lf 5682263784414951669772) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3424599) (lf 126450682773556))))))
set_option maxRecDepth 524288 in
private def p20753 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5ec6e64215923a36544008209150221dc4a184d90a5e223470381f1042a382c2d4823d0cbe250431f8a4509d1082643b894309b213fc497852f111a381c12a84f50412171411e88011282130c422891d065a0f0452284e90c82194c30585b1075121164a184ff125e142c25184f509660d5c1b58387124a13a449a832f07c219044228d368b8b143413f42098a5e223470382550a1a08244a0823d04fd08262978877041608244a184d9111a381c12a850d09fe1714522891d015e02ac07a8b0f03a20a02522c3711249171625e84e90c82194c2cf809f03fe2002299c5330bf114be2978ac315fe2c5c27f80b51bda2b8c07b80170a16128c25985c517360d5c48e83411726350406b45c589fe24bc4a185c5126a0f741f48b9c8b8b0e4c1c8894108b224022d8c3e1124914be561852f0fee2a2429784a3096213d428481f3048e16c432f859d03fa054c0ad842711ad14be2e284f503ee14bc0a98a4504d62a246eb880e948b29146d18b86948b291413c81e11b9d29162978b17148a2dc4428c4ff01ee03cc286850b003a005c046885102c5291628681e30501262e1fb836107b2101c52248518376047a422c6530c1514be29781f709ea211426182470b6216ec32f85d10b3a199c0fe815b09ea35c425184b10a12109c27f8a5b07c2292a422c52f09ea21146b8898b0cc1211627f885107c221124c5c6530b6635ea297c1f709ea262c53f84bd09a614bc431498b83ee218c26185c5131613d412385b10cbe167411e8b8703ba074c4318b4f16de05e40fe45c5894612c427a850904da09ac54485c503ee091c2d8865f0b3a380443181fd1c2f054c0ad842714f5380627a81f7048e16d432285ad1c0206046aa4e1583c6384e23e848c8b8b09b41358a8909ea1fdc0f982470b62197c2ce85c503fa061c1384e118c8a190a707c55300e92bfe58b8d9515fd383611b827e9c172bf46ca8b149c13194c2fa4dff898607cc0ff488d84da22346ff89429c0f223447b4e05961e2c5c25a84a915da08d41058877111b223412b825f1315223647182591119380e6b982469c0335ec6b9c2711ae616c26ffc25b10ed149626b83df0a4937f60f981fc9bf72e6418e8b9e9bf306646fbc01d1b0537d627f808d021203d26bdc1f704be091a32ec65f0cba35ea2abc5570c9a14ea6f9cb1108c62c6a6a2cd4515312d5618f831b16a937c61f08b069bdf061459e4ded811a360a561c1e11b152afe5618ded157e03ec5604ded820203f456a4ac395ae2c2c07f8ac29bd3130c6f44deb9666048c5814de983e6375a6f3cdd115da04845774de5816e02240428ad48a4f064c03a85270b0d378e32585849bc313fc5b28d5116c5377e0a1843702e115fe31e857e9bbb15e429ec63d0a792d565ab8d5116a9376e02480750b3602ea6ecc4ff06ca0fbc5ac4dd783fa359c1234dd58cbe16c26e9c08100fe2a726e8c12302522c2a6e7c509091937362cf81fc974b2d5c21b8ba48a8b19342a24d39893e141c69c86348a6f14dc2924dcb897a14dc6bd4dc98076018a6e3c07500be152c32585429b8b14342858dc38182046208ec50d0a1600c4019811c9b830c741908ba49b7f153c03a4dbd8c7a17826ddc4ff062536e627f83ee9b6f13fc18e832116ef2de46a88b769b6b35445d3452b8a5601d26d9c63d0abd166e2af863d0a9d14ae29585508a5b14b42cd4db180ae01645884daf8c9615726c8c0751b2214e26d6c5690ae914ae2958561016d17be01d80648bbb19342b245698c961772293c64d0a99001e07385650ad2149c295854d0bde01d400383069b5715d409c4da9826e01d46d3cd910ae9369627f80f29b4714341358da183a60a126cfc17f16b916062b0862d0b0136762ae864b0a71366e2bb8d998c9a155a2c1c52d0b05365e33086278ca6189a6cac4ff1b2505960b2801902d5364e04980f69b23192c2a54aeb81f203ec07e8aeb15a200e40314d8f89fe0c7c18d8d8d975635445d84d8b8a12074c2464d898036361e01081629b0b00dc6a045378cba14dc327c64f0a0d360e27f80f68b5f0fbc5da45358a6a16ba297c2470b6216cc29b852f0b3a16ac0fe8d8182fa08426b3cd670b6135fe262838909d514ce29986469afb132428d4d7b899a16826afcd5f0b6135e6329859e9aef136c16183669aeb186c29985cd04e505260a480229ae714dc2e24d7189b214926b7c5c51adb197c2d44d6b872a35722d0c4f70a4914c62d082730a6217226b4c65d1acf197c2ce4d6583fe052e283814b0b41358e25e84e88c7318e424f45f78c8a17da304c6090cbe15b2307c60f0c3a16e26b0c65f0c11357e32f863e9abb131427545f386ce17cc2fec65f0bf9356e32285a09ab3093c28d461987f6190c32286189aaf131c212851506a9355626c825b0421354e00b801f0575354614b83169a9f275422a89ce9a9b18b42b0461f8a0e187c0a5c6450ca905260a4814b0975352e27584e105a913c627084f09a93007c05944f3898a13ca6a3c4010a35351655983a31575350e148830e859f0a3c1674d4185f6014a69fc2f5059d34f617a82cc9a77141c13886510ca6171a69cc65f0c9d34de1df83a89a6b18fc699c65f0cb934c604d80f09a5f12dc256844503be10fa696c4bd09a613a219ac335066e008a695c4fd03ee095c12243a7877e13ec1ed832f074d) (ReplayFast.packedGroup 6 0x36324c5c4ff172a2e746a883a3173126266f083a316d125960c2894b9be62c82186c4630619250627f851f07461dea182c4630611004e1218011002603ac1828196926b35445d7491d9b822eac18c8bb09203152c03a48e39aa22e52470cdb5175d231e587817f16250c2e22082d2841b118c1854207841a081c69c46378ca618dc24f472d89fe1cb412b825b1265221627f888512ea097c47748bb87c223b2430c18310c122d614783510575225e0f78280911b090c131486183162d2a0d9cb6b03662d1a428c05900b6206e6dd8b649003118c5d747f7804a009c5638df515b91fae023802905d201423d2c4ff16a91e3e1918d8e8e5b13fc464825910dd1abe03a8da70279190e5b8820b15f5162e30a858a8367051c0d945d78c7a175a2fac1470391179e0e78b488b67170c2f345b18a9a01d22d4cb5f04862dc20d9c1b30331167e07c81368abb011c03b805d00a213a629e8546843f090c0c841cb83062d2a0c2c13b031216c411081cb1bee16cc02785a9046e062c3578169094614242588425099a12f46ca84f508b2087c274836b01ae023401182ad1202252c0c2881a843f190432186530c8a167c2fa85c9043e09c415184ff04b224bc400890103fa080c158849d013e247406b83c106d60d1210fc8f71bfa203a0e5c18904423654579821f02760814023850d096a12a428485b3164a01f4091872d046a075c0e58df515b6009c04280b70aba192c29c845900a11cb6286850903b2074c0e2421f8312088409d804f0e5a16a43c7821f167a074c0bf8b3e8f1f365425a84a9046a07440c58b3e8e7b360c046811e8e5b08843578df702c51c6e0f282748d5f143428584ff002e00fc01d860a8b8b096413845b3844204ec02785b30b5208ec43045b38b6204ec110804f0b5208ec11b84f5131225040c2c259030916c609d8221009e16a44a18863047629fc6ca84b5095216c411a81f3098613fc53284a3096214242e281fd0b4e17442fd845908a211544e28a7d14f605cc21384250546010c15882ad146a008c19683c1011a16cc1a245c590c6128c25885091c2d16ce1b580d6830b07cc6f48247030a35ca2d8c4f504aa087c6f4818502f6074c5a545a99b2a37b406a45998cc20ea632985b28443088456a83a90b322a621d4c3a903162c4a2ccc0cd16290ea61108ad5027612d425483a9019a03040e982308b0b142c4c543a995320ea41108ad501a22c521d4cb1d05d60ea2297c28f05990ea6023822115aa04ec102818903062c545868b0f007e0514111816315da066c0dd81b31ba22c2c5608b111b6201f401280510a72192c2ae8585016e003c0c9422184422c4c286850b013e046458a813b046e0ea455f8215161a14bc0e8813b162a08dc5878e0502f6031c54c452f8442074c58943a989ea1c6c3a4878f0e7a07cc12c8e0284431434285809f02322c2c09d8b15046e13d4110871b0e921cf41378de9162e05e410f8b0e84432c2c286850b013e046409d8b15046e128c2598abf0a5e0d5c1d4826f162e088406b8589806201921d4c3a9101d14be04f8abf1616020409d8b15040a032c0698aed1bce2a640248de5030a05fc2ae8b0d161e192c01d821f028a166458b816304de066c0f443a98142259210ac1bb1b91082670885c882771434285821502760464104852f0752097c3c784ff14ca2b5425184b310c6028451a8357070e29d41f485b107b62c7a1d4c50d0a16085409d811915aa2a0c297888d1c0e095413f84a309661cb43fb80a1116a0d5c06580d315da162454c413b8752360c04184ff01e603e429782090b8a1e943f586af111a049405b855d0c9615d409d83f107d10ea62978209042a1e943f58d950a1a2234703825504fe142c25184b310a22ba45468589075208f406983570b51214627f88c711c60f842d847a58fd61e94286888d1c0e095442882808f4b3654286888d1c0e09541408af30fee055c0f787a48fd736543f5850d111a381c12a828103a22bd4428817d15e51fae12f850d111a381c12a82810416074443188510fd62cf2422c5070c82194c32845c58a5e223470382550a1a17141408b0b1b2a2bbc10581d1164d1fae0ab81ef0fd5171610a852f111a381c12a850d04fe2c2c5428ad71b2a2bbc2c485c515391ac600b80310c17047c07a45c595ae142c25184b3047a034c4708357166a22d41a0837d165e0bec44b4589810a1434297888d1c0e095413f820911c6098435886af042a13d402780b7047a035c2b087f711c20dac31681f3099a13a42c486410ca6167c2d981fd049605540ab8192842b37b410a43a995762234703825511c6147c1d48abc8b6322ec12f8a528b5313fc47188c7116a238445d83e106e22eca10ac52f111a381c12a850d050214bc12a888d1c0e085454c818303a22c3a10ac50d019a09fa104c52f111a381c12a8209042a2bb42d4850d018609fa2d4c21509fe2b542d48b1f07d2142c25184b30b6224741c383568b63143428581190e7a028440045a989fe24bc2d88942875314342458280842b37b41048d95150221dc4a184d90a16128c259821506ae0ea44228940875313fc4978943070a24941f48df0842b36541048ad310ee250c26c852f111a381c48e8215040e382c400823d12820ea41b5837d0682035c48082fb16010ea65408b0509d2034c3208a970ca6)) (q (ReplayFast.packedGroup 6 0x11c5b28b03175e01641b284608c872de45af84631705184e52884ff07de21843d388c71b2a01fc27f80f701060b0448e80470c8601d42a7863d0abe238443087a7118e365427f80f7010601fc160891d02fe184a321c4a9058212c4224805b17622c0c5d78ba506ca1bba309cb790c862bec309805b1bb521860ef87a710c1231e00188c694a3000c27f896587de004a03fc07d00fe2caa470caf51bb202e23d3c003030a13fc24587a7162e099c07b801f11c2118c187c30f173123863d381cf16c11e9e0e8800309fe23843d38d51062e2c6449ac01f01ed1e9e470848b09fe12d425489351b2a08d41f781cf1b2a000c0c28013039622146f0855316ae2c0c28f820b10f6063c0f587a6910b13fc07b80831b2a000c0c2804700b60c742318b4915ee082c05b85610c5a154403a807d1651072e001801309fe03dc0418d95008e2dac5da888500b21e3c2b0862d0aa2072c03a48e189fe0fbc6dd84a9091612c416084490006061425a891d126a365411a81cf036601644b28463174a2ebc581851f11c1259627f80f701063654001801316122a245ae820b0396376a49ac1cf1267000c4b248e380b2376a470c36514a106ce25484b1058211245b483a1036522160238b090b0e2d723d2c12f16122c0c396c46315ed161e10580b687432dac21b8b4883672dac5a48af70a3e082c46f41338ad214e2009c12f02662c1c6ca8b1e8007000c03e807f1656074c001807f00fa2cac0e8801303062d420cbcb5104ce13fc25884a908922e5421b8a5c802706cc0cb800300fa13fc121892f0742354400984631665004e009818316b90e8627f81970366090c00984b109521124496801309fe065c497893308fe000c0e5c07d167106ce001807f00fa2cac001807d074103a627f84b109520b0421b844915b62982009c00300fe122c0ef81ca8007000c2c38d8a8007000c07481970a1a13fc009858704ca06cc121892f126612041408b390bd709bc47741b38006161c27f8dfb1aa206ca2c3c1df1b7217ac56a85868bd7000c2c3817f0f49161e07480030b0e200418d87de8b531cb44424587800603a418c8dbb16f1004e00180e900261e3c13283e506420c746dc85528acb09bc442455389fe23821f2cb6b03ae367a132cdb71705004e00181db0026378418d8db916d1004e6dd82648007062c0018d8b0006095423e8552800703a46e780e916e204ac0cb8057008e01d42a6864d0aca161c2f580031002076c0098b5e800703a45b8812b032e015c0ed8b5f0b52000c07582e1010e02241f2480189fe2dda3efcdb91701000e02b804701d201d42a6864d0aca152c3258539031a065c2d480028c272e041b28afa8bcf16cc16343e595f62df40628ae081d3074407443e389fe090c28f8932861b0a34186430b86ca02e2106c12b025a2e72074c1d3032e13fc074820d091637ec0c888e2841b03a427f820d07de2e72106c0e9032e015c02384ff025a122c13380750a9a19342f58191172a35445cc81cf041906461338b5109fe12c425482c1086e112452e892d039e2d840f5818f0fbd03a60cb84ff01d20fbc0c841b389fe0c4c48e419189fe122c3c78bb506420c7449a8a8a81d336e40cb84ff091603a45ac8b5d0a3e24cc12185e681d304ac02b8047091601d42a8862d0c26065c27f80e9058235440d98191048624bc400893283230644095848b032e12c4254851f07ca0f8c0e78add05ae0c2a56ec19709fe12a44dc82f316ce35741ba8a66948b03f44a041b38256015c02380750a9a19342f585870aca065c0d98013148903a60cb84ff096212a42248a8b01d210dc4968a6104862b6e28f8191839e2da2074c54d0c9a161c2b2812b032e015c0d98243032203a2009c013060d2b4e2ef8a998c9a17aa001c00301d52a2e27f8ba71756147c4998243039e2d8a106c20d16c10f9628f83e48b37007c18a455383c2099a230c0750b3602e20cbcdb9032d117623f89108743073c59443058aca161c2f5812b00ae0c120d9cb6b03ae2d740bd81b284cb0c640ed8b64832f36ec132819700fa2cda1cecb59176a12c42548ba7089210dc49e4197953209945d781971b162e720cbca9904ca2ed418e8057008e04ac03a854d0c9a15942c385eb032e075c1828b68832f2a641328bb5063a015c095804700ea1534326858716b20e745b484630486050c0cb439d84ca2d640e7817f170109966dd826484cf362c5cf4061804a0182132c3a304ca2e640ee81d315a509961d1855316ca2a645d8878f025a015c02382430a3e099c0e88b7900fe01d42a8862d0b7e09941378b3284cf2a641d18bb10aa62d943c7812d00ae011c56d820787462d5c28f82431286118422e8a8b073a0e8409684f50aa218b42df820704cd154e54c878f00ae04b402383a3039e2de403f81d716ae2ec40ec8b990a3e10cc03a85530c2a18bc2434adb80ea01f45994ad7976212c42548449174a24fa56ac17f16b12a6654c848b03162e02569cb79158305fc5ab4a99874636ec245818b16f1000e001805095132ed41b28b08950b2da41d1881a95071544316861316c22d8c5948b6916d6147c1f183f107ee2d9c540c2f3064d200628f880083232ce45cf8aeb0486066c075800f032129f62aa807494eb2c1c1d18b0294b72ed41d18a4494972c2418e8b02860b004c1824a4589fe) (q (ReplayFast.packedGroup 6 0x2acc5ab8b7916662c0c0b580cd041609bc57280d306ae2eb444083411a822e8209dc0e90026365425a84a9046a1434140813b01a6128c12041919b2a2bbc57d8125010209bc03a854b0c9615d409b80f91b4904ee2d480e102760c0c02d8d95041a000c27f8aa1154a374c54b8a9d041604bc13780750a96153c325863d0aea157c0c88a93011a167c07a4191810a02da009c1d1002505460018aa8802703a40098b99039e03846ca84b5095208d409d8b6108c6122c1334013839e03a46ca84b5095208d4245850d002609fc0a8416b806606ca0a8c0e1027636540c88b8c8027081c25184b5096212a428480cd01a605ac0a881b31a821094275823f04da07bc00941b38a1a142c27f86b08027038409d8d9509fe12c425980531a820bd419282a107d2008c009808303660b2c5ab8b0304160882165c1b30e5a118c1f28220836706cc5b1416b840e033425184b10a1200d46a0842502d5064639682cb032105ae286850b09fe05a40b5801d0376182a165c20b1692118c5ae426595fa06441058b4e8323064443f424189d608fa110c4b10952111410680b70abe18f42de8263031e1e8c22687a0841b01240258af4840f038409d80031566122c55e8463039e2a8a08ec2f7087d03a6074811d03be373a0cbc0bd013904760e880e981d2047458781811625047608e80e9032e2d420dac03500a5065e0c08b70832321a412c88aa823b14340748281041a13fc08e8b5716f22ccc025826f010206d45998bb10256015c27f878f0a3e01d44ba88fb0a96038c3258575026d0476074830f1b7214340748281041a04740cb8207032209945ac42078a1a0a0425a84a9073a2cda0c8c0310a1a0a0425a84a9040e0c1409580570102012c18e80750a9e18f42f0850d050209941378221073e0e94546831d009612c425484f508922e9c1468437059623d44c3898509ae09040c84207896a12a45da83a30609065e00184ff157a2a746a28abb04de147c4ba411d8a1a0a04285811b023a081c286850b0236047459c8b37074625040cb80cd157d081e27f84f504de0e841328a8d159e03f43a287330e96081c3a443a189fe2ed456883a301fa1d1208ec003157a2a7408e8aba861f1434140800309fe2a9413283ef1701099625a84a9073908360ed820c84430bd4029420d81d208345b2824316f2143427f8281166609bc1f784ff11de23ec45d8bae841b03a42868281041a2d245a58b27048609bc474420d89fe0fbc025850d01d20a040958057041a0c3c12183e304420e8c59b826f010223dc18180750aa218b42df888d04ca0e82110c50d050212d4254822087c712d42548b81073b0e8c110c197044216a2187c50d050212d42548b5f16522a14182c565032e08860638234841b000c27f8aa3154a2a746a282430bd5065e28684b5095208bc13e85a8823b291454740e9839e03a40ea82211b720832074c4ff01d2122c1108305032e0c3c5cc826708c60fbc0018aab058213fc4c582f500a600cc018811d157e1dda187c4b5095208d427f8243061e2d5c5818bb104160e7443d430f848612d4254823509fe0c3c1f1892f0e5a118c1f2c20b16b90f8e18784ff07de0e861d18a7504162d62187c24309fe21bc43b83a308c616ba0cbc305091608841878b9904ce118c0cb83a31b722e72187c4a9091612c42248305044212d4074823504860c3c5ab8b0317622e941058874861f0c14245830f04410c2e390825b0e650c162458221096a12a4074823509fe2d845b28b4915ee2dac105830505820fbc27f8b691312147c464430596d62a1c27f84b1095213d45b18449074221d446288df11b6081e12083a5073e14740c8c45f08b634e2074c0e9091608840c88db905820c2c27f820717322cb44c5826708c60bd46e281850eee03f456542079b720b041108db107ca0c145ab8b330aa6012c3c783e3040e0bd403a818500f22b32182c2431b7213fc18e84630d8224bc1d18305166e19342a6807500f22b3c17a818487cb090c6dc82c109fe2ce452d82f51b8a061439c80fd15a1064625484b108920c2c286850b07ca2e645a88b9504ce064421b8463127a038c6e1878687cb13fc121830f17622b5c1cec51f03690c3e27f83ef04860c3c23189430a3e0e72187c4a9096211245d58bb507460c3a110c94b04410c3e27f824307c624b421a8b5c8617000c27f8aab15662af41218463125e36e46a24265818e2e42074cb6509162dac18e8b490096000c5518b111b6214342858b2901d201d403c8ac90062370c03241858062014a074c4ff07de2dac18e8b4916c22da41d180e9150501fe316855a80072b0c00184ff00fe2c5c07b801f061e000c03f818503062d440eb8b6108c6077c133407f9b7601fa0e5c59b01ed06d61f78bae80ff218403f81d70f4e000c0c2818b0c8501fe00184ff12ca1e9c185807f1582200203fc8610f4e231c0e5818d00fe099418e83e480ff37e40cd805b09fe03dc0418da501f201fc6ca804700ea152c2a7864b0c7a150c2af858702fe1fdc02e8ac7036a37ba2c3c04715f6161c5a541cb910a36e40e5430b90c21e9c00181850c26075c4998d9500fe1e946dc830a8ddf09bc09b430b926613fc07b80831b2a0b0448e8003030a011c377805b00ea153c31e855f0e5a0c2c2318a8901710c2e023830b16d11cb63968b088ddf) (ReplayFast.packedGroup 6 0x69e07d80fd1819053e2618d790856069c101414d829a053c25d48bb80b2383a45ac06704a20192455c05b0636156a446c4d50a45197632e863e8843102c2104217994610cc64d420f841e125410b488587460c1a437c463061116be01785ae8aaf0b9c1a080510aae029a430c47900cd026604c80f688c301242304845882a200627284ba828305040ce81928fef0c8421882c88fbf024c05f47d59ab617223d3c25f1a5a34d42d047a584aa09fa3d1c32b06da0d1a3c7c5290cc91e1e1c983d3080d0c3e1e8830e8eef138c1814749811a03ba3a2c333061d1ce61c2865e8e67126c210472d88ee146a390c4c5057f094423c851a85730ae400d82be8da30a4415d46c19aba12ac1da46b18a3a116a32fc3cd06660d5a32dc4710c65196612c82488caf07c412d8212885310a4283846a852712dc1da839d00860a4c15d458d89e2163232ac5b51ab637fa329c3710c960d1a328c3df0c2e0fea326c2b11aad0eae1ee83aa8c9714743238d628c8b13346b1464388261044011462f878e18ba314c3c10c51082610482728c7b02bc1ab463b8142041231cc54d035d124622f84911ac5092e32781f31baa092a31ac1f3049518ce02d80590c5918c64228d628c5f015c02a8135020518b6205846a8c530cb41d64625802e058a310c03d00c9187e1e9811e8c3b024c077461b875e34c205bc12f041602da30ac03d00cd184e1cc83e68c170f5428d460785360a6425d46058b0202da300c295057506f60de80668bff05ac0d5427b84f6146a2fcc5d100a117c601c80648bd700ec0dd80668bd30a2416345e7811602fa2f0c0430575176e09c805f0a8a15da2eac5590a8d174629d854500bd173e0f982448b870f8c6b382448b83010445a41c183fa35e42e38270802b02e46a680148223044428d41bf838206fc28d4113822601922dfc4c50a3502962c780a48b7b0d9405d45bb8ab636aa2d7c341014d071e1f2859c8387071c28b81c28a4b187c21044258a4a109215ec28f057916b622f85a98aa609ca14ac295052612ea2d3cd6d0b39001e02d80068a6f13dc29b459f8082352210fc059043d0c3602d830c8b3701346ef459789ee372a2aec0550ab9164e2628d4a80c30154030458f89fa37a22c3c4fd1af5000e0018d448b0b00fc0b1457b89ee35c2028c04700a111b627c846c88d313e4234446b89f211aa233c4f908cd119627c8464875713ec1d54421897e10820c9c0590325039e02b80e681d7015c07542c9809a0b2202ec05500b90c2602d8308858f01341634171809605c205dc049017502e602480b8816f012405b430780b60c1a02fc05500bd0806261820083ff130c0ff42038986080a1a5c4c106950d262608348868f13041a341fd898607f2290c4f70a41091627e8244875b13ec1d6424b89fa092a124c4fd0491091e27e8246868b13041a2452389ee148a0cac059032915ce32286388ae319142ff45658c8a16b2215c65308551586329858e8abf18f430245598c7a15622adc64b1201155632585e88aa717442e745518ba216ea2a7c5d10b4d15362e885968a9717442b945298c3a186a292c61d0c01147630e85f88a1318742b845078c6618a227ac6330c410f9632f83e489e3197c31244ef8b8618c2276c5c30bb513ae30a862e896b18b430344a38c5a15ea24fc64d0ba9117e32d850688b71964283442b8ca2141a214c6570a0d109e32a8506884b18ec24f43e58c6a127a00ac5290029098e121812b04c5039609080e487c7130c6fe43bb89ee14921dcc4e11afd0ede26284f0876b131c213435789920d5a1d2c4ff076d0e8627f83b8873f13fc1da439d898e10921aec4c708550d6e263842886b313241ae435589920d62187c4c906a90c16264835a8607131427642f7898a13ba165c4ff07750a862708d5c84cf0a5c166426580062aea120c003156d08860018ab0841b000c550420780062a720f4c003152d06ce0018aaa81cb015c04380fb01c906460d7816b8b4604ee3198592822f09340e24115822e146408a413784de07a208ec6150b8103a61ef87d480eb170c2f8401380ea2e1c074801300ea054425a84a91b2a08c4286827d04ca360c0b58d95096212a400e808d02ee03640ef811d00a501d6001813b026e2aac0698b9b01d2038457f8b2d00262dc40408b9900b6000c555816b024601240298d4105ea0b5c1068b93172a01d414583630bce155209bc01301d2000c0c88ab316f22ccc066808104de034c5d68d9516062b940428049166637ac6d280f9026e15e431e855f01720d846dc8bae8323004c09d80e90366034c074801303660644097804902d613fc07b808300a60b5c1068207044202e42b0862d0bc6350417a8b2f16620a2c1634221966a0d846dc8b36841b077c17a891c840f03a46d280f9032204bc024805b040e02041378da8840f004c0eb8b7d03be190c2c287de8323016c009850d050203a46ca8aef15f609bc103819103be292a103c1d70da2077c39641b39b2a000c5528dd3152e2a74097826f0006365454b804900b613fc6d280f9026e15ec316855100ea0c6c1f78aba827703a4070800302762bfc555816b019a034c251850b09660d5c5cd8ae316a2000c55584b10952014c6a082f517262e542228341086a0d8c509413b81d2365425a84a9046a143400982810006142c25184b30276)))) (q (q (ReplayFast.packedGroup 6 0x27a25e1c38d178308f42794783898615bc2a58d5b08be12640ff470f8f0611d43874bbb83a21232425c3e107ba291a38ccbbb0e320f0c4254bbb877e0f1c38b4bb9897a18c257ec47715f92ed626684cf14091c3623884730e192ece3af83c713e92ec61c58356974f27bc1e3875a911b04d44c5446588fe11946cb888c93972e9c4e54baf88e2273a5d6c25b03812eae1978a14974f0efc4e64ba5865628fa4ecc37b13b12e8627585e4973f0f044124b9d88fe13542904b9b87820f144f14b998942129421f4965898625925cac4e1047a0c0a5c9c3df0a412d1e1b7832b168d2e461e2872a970f14a41ef83fa8bf717ec334477784761dda4d7c37106fa26ba402c4591009232626088c896bf2d7c696480d901a204257ecafd0621296e0f881fc853b0a7452d4ae395c6117a5c1c15315a12e060ae820296fb11c45be4afd8042006c57e4465881a11fc23249fb88e61e5a3e4c9fb08ea1f225bec4730f892c960e78b2495fb0a7c1488afc96f30dec050849296ef2ddc3aa83c713992dde1e283c90eb11d8e1ba87628b5b04d42d64b1b86ea2722249c493163527661b889d896e30dc44204b6f838a2dae2f781c8901b11fc4064b6786da277a5b2c47113f92d460508493088d16965a88310892f16942a7851d08be125c1a44b6386f627ba30bc3df0c2e19a2358c6b10695288614b83108b5316a433348af915e096c5104b6186e21daa5afc1f115812d76214869e888f111c6b14b59897a12fc42e420984ae0822588c4d1162118b6238862c96af136412d85228ccb19942904b559ace173a274c4fd098613a2307c60f0c512d4614f82910739071e0f881c7125d2d2e6b485229693024c0784b1b9ac619046bc8e0916352d1e4778346967f103c59b4b3d826a041a593cb27068d2ce63588348966f138421f4a0d87ba0f7c50649a19a1a343c28f8d0886ff0dd41bf89a0888f111c320478d826a1e3259ac3e11485194e1958652966711c44bb4b31803605a2597c4a10a35179e2f380dc8c6b18d46b383e28cbb19746b1446d881a11fc2364b2d814219a2329c0a109a2194a2fdc5fb0a9e24ba104c2091a590d6e0b0835a965712f4260883a965302841a58b2791de080a214c4bf08512c960ed848c96430bcc2214b1f811a02ca4dac37906f60db44da4b1d8b32148a214c4f908e210a258dc347093a07fa125c4fd049510a62058428963313dc2668630962f0dec1b6884690c713dc27c886296230dd431847a789b21e9a2edc0790bb52c3e03e813886d313441b44adb85c62b6a1d5c3bf07550c3618c830c8abb00942ae4af380562bca210c47108411e8e12d857a8cd30f143d1444980ae13fc02d8b1b1aa22c6402c8b1103ae2c3c0ed8b21096212a422441138072044a0dbc1b70dbd18ce02a80590cee19a431986748dbf019c36dc01b06211a6602b80590c691a0e01083108b1b163434c4449886e112436e463982ba06ba2c6c4770b1a1b6a319c63302ba18e4315458d88f211bc02a80590d06057436f81af0b1a18ca58ac14502ed179e2f380de9627050c0b84b0d807e02ca1b4c37106560da2585c3d106ad0ebe272840f087d026e04d83ae82cf051c0b34b0986660e92583c41700450fae1d883ea857f0f4c15f422d888610fc11680be84ff093c13f4b0587820cb41a24b038a4234d46b145db8056176a309c4030c252c061d880f095ff101428d4afd82c60d6a57dc4c9098a0e5a57bce0906892bd6098836501712bb65768d4295e70404577c07900bd2bb632f82ba95d715642b345db8202176a574c0790bb5175601580790ba92b9623b8a4a95c7153c1014ae189a2358a56ec2df05ca2fba56dc2e905d6349a56bc40307d92b562f18dbd1a9a36fc00480b895a3103c1da4acf953215f2223cd790405110e22384ab0885175608085d4959b2b3465880ff187d2b3608080fb18591cb6263872c959713342904ac7851a0c1a560c6411af207f255fc15b07c52af655e8bc3176e03f45e04abd957a2eec07f8bca957b040407d8bb88bab017c2ea80a68c2f382430b83c507f92aee23b839c855300a402882a9093e14ea55bc32b1aed2ace12681ef050908e6271823906052ac623d851a95570cac1a241c183e2070227ac4f503f92aa60b8858101752a965528cef086233d2552c435086634a2551c25b03e213642bd86610cc635e42b28d8103f92a861388a9d8aa6199a54bc51b07aa0aea549c18117a92a3e5e7818117a12a360c1818b19752a2e1e7851a95132f1c0c18c8c950f103c222442589b610946bb4a85879e047a541c28905b20b1a53ac01b00420cd41aa43af875e03da530c129011202ea52ec0490262383a52dc29f097529461d88d5089e313c42ce46098c12040a47dc2d505fd124e249849511f5292e207839c8da30ed41ce80430da1291615682b50045262e12d827293130e1c32f491d898624724c2cbdb19b60b7466e4975999e337c2318ce492cb109c6ad81fc92970e3417b494189c20c0a49ec39305ed24ce6428c7901fa302a27ac4f50b4524be0f881fe925b320407e8c02923b052c1f149018c8235e41f148fb868e07fc477c54f0bf5238628385b6918f13f421541a7918e069c64380ff1875236e1d485aa918f231c65644e983e63592030c02500a213a403045738ae6198a464c6b10689231e63d81011851) (ReplayFast.packedGroup 6 0x6ee472898c8237046c12881bb08ee131c6dc873c88bb104c6db41f5815e0e1c203811501360d5a08dc11b15ca1174157847715a2010c20781f51b72058c0a2836b1aca2f4222ecdbb02350cde12c8b4b07c5046e08d8a0b1b6a23fc08dc32703ea0dac6dc81bb08ee131c22e811b15fa0cdc199865f02160e8219bc1f508ba06ec193836b015e2c2c19b8d0a8357063c0d5411b8236359a22ec1f5134e0dc41be845113650e6e02980d683eb11dc0fa8ad115ca0c9c65d8dc91b6a07d42078ae508ee2b4465d82af0086058c0a281bb1b720c9c5e884e509962bf40a38153190a11f4245839b141211744018d628737125411f826b09e230ec3e5895f18ba1f8443c8d7b0806198468a8b851a320e6c21544f191f20f64227c387080d07d60fa8a091b6a113c22ec98d0fda21944a287e903ca055c2ff8a7e889f2814227899e83eb36d40fa88fe8687063c53f825d89e2119a0facdb5064e0d0c19f847707e203e43d386450c92154c40388050c8a19242a986411af21584266891303ca0dfc38d825d0ff6055c22381fd036207d403c802b18f10d0e6da845d1b8a2c0c32286490aa61e9c4038d950c8a19242a98641075235e41a1825907c636341384343899a244c58c8157088e0d0c483445d9b6a117447fcdc31b1d201612c8a191c2a09c222ec4cd1ac618fc69986411af211dc6da8afd0f4e0a4c47f8d7307b223e42d0845d04b229fc40248ff899a358c3208e09134e2c146bc84bd136a2c6447f8a7f173d37060f98dc09b9302bc4c44dc58f96370e4af882f122a362e12c81571b15250e27e84f91285244e23989129b1b06742e7495d88e62572403c6450c8223a46bc8a7f100d341e0c685ce99f727541e289f498bb33ec683819f18b91ede6c689f68f4f1e9c3db4dc184b2091a4a8c3c512a10e9607683a49b7711dc5728cbb15a136e61e983269b6f11dc1da4db5837611dc19383d3098e093c39e4147828e0662685c0f7022933ce0c786348c4b00743124bf799e62fdc0bf8d0a9b371334322863f1a66384c2914bab80860e7239ec51b02371cf408d4b55810a02e2595c1ef03992b0e27f83131586004a531c1e10919296618980128327118c0c949319b36245a429c03b00cd212e4258a3f07be29623f0c8530fc224c45aa8a628a6314c40fe4b0389862caa0ddcb03037611dc5d5803b02c6104c1ce47e98fd21fb232bc4d90cad23964a2825711c936a612c82729b170dfc3ea83e2960711dc26382511b520c9c1e98d6709fe0c545818d8b002536c616d8bf2975706ec5c14ba5879e0cec07683110741287e5d58ba5143d36ae52d85a70cad36a623b841103760e7242ac855104d1ede22887b69b4f12242464b55831e2d526d1c4ad17a1223e272880f097521ee6bd888e900719046cf8d7910f6200a6cfc6411af2366e1f1883090cf096443348ff88b2114447f4d9782ae18d26cac37f04b21fea53fc15707c51fa653f818f12891e9e22c87e8837706ec30a40e981d21e9a6c7c7b90fd3114c3f44631897a133c318480f83f2203a581cb030a35349e05e80d6837730fc0dd480f83f6008a0ddc80f0376094423b84c7064e359c2468b0383c2004a50cc4cd1a4d23e62668b02911f23e412f888e941b283450c4a97857610441da459984b216842cc8248901f00f454b480d901a203a22ec45d122536361e289d6952f094423b84c7076a12c42088a96963b096458e82488497130c125486d84b2096c4364d8786f621aa43ccb5710f2148a6c0c2590489286650783e1143123ae475825f110135ee12d887984b221e26bbc5650cc535a61e985be811f023c04884ba97c335a4668818317c135ce1e7839e96ab0f8c12c8b5490f7296c43d4d359a6a2d5a6b8c16f1aa929be0b78a6e874b0cec1d241c184ae07026b4c18103162f6a6b3c3d30a353596256863c946b13dc27c8a349aaf096c1384d4b87260a826a4c9eb078227526a2c2a513392eae1968baa939f0f144e74b11897a2c42583c37510851f3e20a8b068cbb133432e44f586ea0dec3e7442189ea10826a0c5550a850d2647783489a73038408c4cb189c232c22d4c5a9077503a61ee80e89a6f1e8c69acd6914b534c6057838d06ad34a6205846696fb0a9440947c996fa1f22693cd631a6a148a687c4bd1631343621586509a130e545e04cf5948a0e72677c3b5073a32ee0218d87057532c611d830299470f144104521885619842904c9b89ee13e453f4c8785462aea5b3cb6713e92e6e23b8ad093972e6c4e54b8388ee0d72532c4771705186630c8d62948f274c23987bc93f727ec4164a278032008415d4801898e103c400449589f22992248c4910a9e07f424c84950c6126d64f484730f8126be4f984730f85269e2288459134d268e0f884d304210dfe0f2827086e7268c4da837f06e5268e4d189af148d268e5078a2706ee268a642c2cd0885291e4de836f148d0dce50a83731355133e26684d3099e237a42acc8510aa0f6c4244c8587be0f7441f4c7b89f613e453144918c92124263cc0a71b3604e261fc2910621282650484730f9930ee50384730f9530b61ea80af07160d625f7c4770b7d0d36256834d1ab92f560ab81fc97a30b342224aa196ae096c5504a6589ee13ec5324bcf82ae296a3c1c5c704e9041e09a8783020d185e1b68616979706841014bc7877e)) (q (ReplayFast.packedGroup 6 0x2aa45fe808303aa07440e981cf183230146068c0708662c4c2c18563016d098e2c08b12843f08140bb411d8ad604742c581430416087c0f28262988706046044aa9988630240e88aa91809310e46f8bc49553060c554443b81d60c641cc8317182510e621c843a986f048c6004a6186ca10dc5304c0b80fa01423c1c783058d05f60be81b518052e862c18b129553237c5db48bb85e6099a19ec18b1811025e11484bb052a025c19a833c86130a2c184448785ea2e8469f413d885a075c603805903a230240ef8c19009222ec2ad84eb0aea121c28f8c1707da0fc4600826f027915fe097804904162aa46df8ddb0afe003c0b84aa98012002c5544bd983a2074c6028c0d0286082c530c1710b022982115c123024a2ff41158c0c97af0fc409e4bc583162eda5dec0591b7d05fe0bf8c08927f0a5c69e49339806061c60448f38102300246fc0c71815222e1bf87d517a91f363e689329113222c49f825711bd21ee46c898304ae24ea439c8731112097c479487384b6096443948759116096c12c8874837721ec0dd4b4390f62bc6578825910e2096c6c34af191d60dec478c88704be23c2535cb4515e229ac5a14ba985121fda535c36306f9290601c80b2808301040594a11898a13245208a1106da0dd441d4a11948213145de8a109483131c2628a4114220dc40ad8a6a9483131c26284c906da0dd45204b5b819a02725a9cb53086610d45d44b5396b610c45a94bbf81a22a9a5dec37110b111862308783002300441634a939526060c0be8bd6952733140c48bda951f2a3c5df818117792a3e0c1818b18852a365468a8e90e3096412d887095132a246408181178926965ec8a9292db107c4d2486784b6219a490c8b71242095c4b34929925222fc12b896c97b3061c0c4817d17b12a4e61b8a92994f00dc0294c9585da0e72646c4bd1a75320e6968d5f1a55262e4c587a29903060c0c58c8c98ff13846b54c75895e12e421f45ad878e16b2496c92d18e930d661a8ca701fe320261bc18303160624661406180ee01825c3c0ff186d2b365668b8697a70f2c1d04a9395262f4a63cc0fd02711cee23c85be8e6f31e439d83c50e6d31e61e383c912351d0e4b183c70e852f1e5e389f286b711ec15b835a98ef0f1c2154c3d83a21102520c15b145d1e6e42b81590f35288e0ad81570fc5126e24d81fc942b15a43014a11898e1324511815b106d04ce099828c9363151457942bd806e0af21beca1106fa13144ef437d898e0df41bd845514820c944d84a11898a132450a84c7099211545084a9995320c1a5ddc1df17752c060468b008c171324128860a987311ec1da4b5982de2d625e4c047009201345e44c23899213fc1e6851a90bb0e1c1ac4085810a048c63c45f395560cac2f9424584be07dc12247cd98461f3442e4c2b87aa0c12611c10110b9261e08080fb184523d6689843519b1222e4c388f504be222a613c4dd02de2a5a54eca9d030e05f46684a9d99920604662498b953a262a1c2c3851ab9309661280ff01f630f2612cc2b020232ba5c3cb8718212b865708c049743006c0294b87991603f463f4ae198ee03f4641485d987203ec61347cd81fe32aa3d0c15702b221723c9c7930fea055c3d0479382b605643c9405d804a017205cc08901711f160928c948f7f0094028424783ee091a3d8c05900ae30923d4c03502d2058c3cfc47b07391e5e14b82d48b4f2e84242411788f2045a299c0a10792124a212c53315c10dde1bb84250f961e5c22884550f8e1f145cd81530f9a19143208d7907c61ea21bbc7bf084a1f2c1bb83710f6a1ef422884550f8e26343e24425884a169c11d879e8b4f1f342d38b870f621f1c6b587b51b76115c3e247b188a635ac3da45a78f2e07c421284ab09c21f1c226816f0f8a11dc1da8153047a1ec46aa85a714b52e1e5c38389054235fc3e384ad0956113432687c4970f1ed41c6845305421f1a332c04317a210be0b98162884b13cc212838d0f791096279842507261f0a212c3030f7e0cac3cb84e30f3e07c427087c709e60dac26587cd09ee130c1ef83c5072a1ed42128b87085e19922b9c5730b41321627f8c84912f093444b49b386e226cc3224d8d89b236aa2ffc027010e03ec03e80e70bfe0142541c31f15050a3618c828d058d35ee176852e9aef021c09080e69acb0b9c2fc4d3187ee049c587409381262c022abc0270aad16f609885bc9a530bf4685c403064d32ee032801b062d2c261e68b08990b0f3c2df4c5d9bfe23bc3344bf1953a36a231ec3d50c792f2e3e48bb8976302844974b9f87aa02bc5d84b8583e6091a5acc1f704212d2e1c58ce096330ac455d4b0b87920d2a582cb571aee355256ac36519c52a5e0fb8257042126d623c81ef091926ce32089a79c122aaa4c6c47712870ac4525493d87aa34c247fc4711a510e961e783a482bf11ec0af48e589ee250a3a2c3cd0e8921e62618b58900f138c11d893c8a570124295478380922b52280c12316a90696403814f8a0206940a78782900f10ac21385c71ab62f2c13a478f87f61e3c2d046b189821ac2402c0a11bfd200e02082ba8fd30e1c58543fd826a0f1c1fe47e195b636c45f847a784ae09c239ec4ad095e0272157c411055e0e7230fca9706b917fe2ee853a887710ec25d4561849e187a0afc41302be0ed2278c1fb01ed) (q (ReplayFast.packedGroup 6 0xaaa4a5c1d703910cee27f84bb06730cec19c80228123024440081688f8b08ec271894a8e8300ec0b4412f85862b32094c7410252048c0978cac8e831d04090812b192d1d063e28c928e47130c1e480a115c50c2e18587230e812ea64ea83c90ebd2e86424837110792e4e1b1828c96a32d4408a4b59822a047c1e780f696a32a146c94b33892e07fa595c05900aa3142569ca2d15a60a32563c47b158e057c5224b2986be0d8464e4b15895e12e42204b1384a21d7a0fdc1fb032d2aa626a83dd0b41162e2c5827291b72aa446d8c269617219c482478588aa1e12567c23f01b1070e31081c2958f2b1c1ce40b3803e006c0594ac78c8605841ae474b82be33d2398c7310af10c2e391830a8e6336cc05c47238e621c8c3a540419aa60102391c25f0e452ac648683c70e692aa612b82468e63096412b87309507145c4eb4747826a36a23a1c74307920f143a349f7897207ec67a49d783d612324bdc9f70ec224044eb48ef966625ea43dc0fb1b510806477820090e721cc43d4095812a02fa536c0ef07410d9e19783e106cd299e12f83ba94c3134c26688be8163212c53340ab815602c401148e38242238a2ffc1210bfd28f626b8b92835711cc0d5494f896e253a31dc3c90c7528b618c8ac686ff12941bf42c984760b22200c401064d1efe03b87be822f07bc08b4a1586be2a0a4f4c0fb1aed24ce23c89328f6301543d844918986124224bc4c1092d25861e48b50929f0ce46d141f587a607d231cc4750c7124ce1268b2a92030f245bc48f385da0c9a0a4c03f0291238e03c8c78817304a405c405d833e017216dc2db17510dfe25584b909620dfa46fc455145922ae19484b7190e0d123c7c3df0f1d182e23c860a84231594108463d87be18f2442c4dd16b1220e24681d11af6110a437c47903de15ac59547a989c22cfc0ef8a868e7b093c706463d826a262a309c807017d09fe1278da104fd181e1c3863c8c07027c69c45f5898e2ac2227c3d1089d17960508b0a8387076c0e1452780b2149a2dec6251619166e1358d168487333c1218cd88b1735bc1084583920219122c0c0bd0469047608e84408aff09641dd457d83da02ea2b5c16502d211e42fa4563824604e22afc4b903f607e42abca45157502de18e80b68703181c16642c787922ca2037c3810c06157c2b48579058e01cc03781388a570c7c1fb835f058e28541c0443f84ae097c4a7443b810e155a1f3c31b110903c604680f086ff181c168433d90da220a18bc84b14ed0a7e14f8314861b11c44f442f7898634ea164c39509c60bda14dc251023109f628b827c84c728f41ef8a56845b2fe45fd851f17d508ae0d4816b03f9087e1588355096e2aea0a5c14b179d05fe0c7824482fb096c1bf414388aa29b208ec4b9095608ba075c0811b7d02ee1278280816f0a2c437408386ea0dec4b0401d810600745e24083981200745db818303a2301200ec083003a306408e81811809020e21f801d803a10b42188487182100760418c110642361460782db05120b242f28583003a301405b81811812237c5fe820b03a6303205bcb130302301c0e78c08803b007436e808318220c846c28c0f05b60a2416485b3009a300405b822b043e29f205bc1d1162a24ca00ec08318220c846c28c0f05b60a241648dbd009a11f4600801d088602dc01a8145004610541168bfd03a2075c0918c09180e23cc5de40b788fa020c22181d11265020e00e8083181206040c38c05180600d40a28023051e0a6c3d4408383a2301417a817c80eb049c455401d803e02dc60880eb17fe007418f83190286305a00ec01d00ea301405b8c1115522ff4041817f183210dc2bf830c8107007403a8c05016e30445548bfd010601b44798c090ad607540e780bb1832301c2b18437174105fe00e8075180a2aa45fe808303c2076c6068c07025e082c471401d80ea301400e8c17016e30445548bfd06c630540bf88f31812100c2b581d5039e0f9c60c8c07086e2c4c567826282ff2aa45fe8c3700ea30140bf830d981a074c621417f95522ff403a8c050106082c0bf852a80eb007460b81d7180e077c60c805903a230244798aa917fa01240ee8c0d025e29f403a82630ab615d4600826f025e2f5c1f3426381d62ffc05b8c1107320ec41868c1282ff007460b80eb17fe007c02d8143982604f61d88316803b050c60281dd0286301410f8c0d016e30440418aa917fa00742de8db3028630140988049177a075c603401d828630140e88c0911e608145548bfd0262007409e81768287060460480b71822050c60c8437016e30445548bfd0106073c0e98c07181a082c13185bc8287060408ec1d5181103ae08e80eb03aa306208ecc0911e603ac60c817f180a2aa45fe8129016e3044041801f03c2076c6068c070416090c08e843b067903ae0bf8c05188602dc608817f180a10dc5548bfd0252020c0e781d3180e30340a18bd90486082c53083630b36305c60a857d0bba184c075417f82fe087e47981d1181105fe0bf8581003a087c19e4581816e3044190843f83be306219ecaa917fa015c09480830a5505fe07080b71552077c39e8c75087e12dc04e40b7867a30145548bfd016e082c6068581176e074c0bf433d8b022edc0e8833c8b03007c69e456b95522ff40e98c0d03a2082c60240b7803e0b3417a8bb7067a) (ReplayFast.packedGroup 6 0x25c0228477013a081e158838b07f90276047809d032f065c117837504c9065e1bd837108a2290a05ecd630c92154c3208e091af208cc555849d083a07f438a884910161d1c3fe409d808a025c04782ad013a054c5638197176a0a8c5bb82b5013e0bec17c8d26813b011404b855f011e0ab45638197054602f400f8b77040e11dc1da84ab06220cec11a8477076a12dc5638329045a027219dc1d703be074426681c486532ed46b186470a521904704809f069608bc132861907fe1d541ef813512cd0ad66b186411c120d2c2238820832f025c02282ad158e02f400f8017011e157c23b839d096e12ac0cb8311056a0274194822d04690ca60328328845b078407983ed04590ca60eb81df03a22a0c0e442b581a2033447d42ad96ee023c15682a3176a358c3208e0911ca2ee44fd8a470bca11443ae42ad808a2ddc0478b8311ca054c5da8d63177219044fd8a471af225841f189130e1509962288a24845f11445094207812e011411b8207056208dc5598045012e081c15a822f1b6e16f417d82f901bd09062288a328467192c1a2422f832e02f432142078abe11dc1ce84ab04d208ba047c097008a11dc52584e5173608cc2cf808f01b61e6c522417592320dd448d40db8152349a048c4e5091205d4220408f808a025c2cf8477149613945cd8233056a103c2af84c71002023c3a5815f0676036c1f48d430122081a119c2f117b22a1a103c045081e11dc693874a83d328a41ba8a168107020c4b4837112c5024605e8091019a02340f48265040e000c1b083f71471036e05e84e504662f6406d81510121023e022809708ee292c2af84e5098e103c15a880102be0cec4c6874b017a167c5cd82ad011e0904194842508fa0bb41d74241911e36945ad8240811f02f41198bd90482023c06d4801808a025c5cd847714960ad427281630f371e6c1768a868ecb26bc1bd8a468e3f2d843b245e18c8a343c3208af7148d167e04b804508ee0be4525442593960a8c2cf897b107a1c7c21288488b3f191447c864115ee283228bc477157617841da427984aa09e46cd43fd855e0e7425b8413176d065e25c8196812f025c13ec45908a22662118c35d076a0adc321422f845e077c0f6827c832f12ac11981dd046105ce1ef83fc812f139c022811b08ee2b945cd8043081e139404b82af17a2203c0b9851700460cd40558da5032d025e021840f09ca131c51382bb05260e5c1b9828f150e2f6412088010b3e025c10d80da93270f144e849838796146a437c45510dd237e22a88df0f9e2e9c5884045808a210622a884091bf1144524486f88a229e2420c45113f11f3e2288a6884fb09f424643cd86660f343b5ca6d011a0e822fec1ed1b4d14ce1278a8483130d5c28f8be9031233321abcbe70312332a08ec24d10dd01164808045023a12241c584e502ea074c220881906ad0476244811c86ab11545d3411d9202011427281750882110c58a811d096e08d40618b2105da0d5228bc4c9066a223a08ec4e5023901164808045064a0fb224ac9a70cc110763b58a0f0a662102022c1750089105e20e89fe816b1154518404589121394480804511ca095419284170882110c25b8a21045a272c05a81d317960da623c848c816b145c03488df016908b61cf81d3103102d64e58a0d0b2d01160228489088501160228489162901a628b841506ea28a2022c90109ca288417682f305ea0b041928417045e08d405a80bd0186122422084b70f9e25ac11681eb02ca1f2402280691ae623944e58bb8845b105c6b1863f0bfa20641cf8495139608b420a836911be2ee24b5c4e71a9e145e22a8b62899b145c246422d845a062c4d04417899a105a4a7c45512d5134622a8982882f134420ac45514990d5e20b84b7082a02ac1ab4741838a1d040e4490188aa11644cb48df975e237a1f0cc09132d0c1626683bf07ba18620a4c14906090d9e1f084d11a6617f4565843106cd239e1e5894f14d9194e1e486528fab0f8c3ea85c4868f13dc27c8a7a84030cac0508201068d226e515885b12021e0243ec9930e99219e603898e86930f0419683491bfd206628a848c8af7097c6998dd50af60f6412380e1161110fe40c887d103210fc47348199616095c433889a829b05340cc481791fa206458888168c1318241d649938786264a316c18f0c5919363a683c71329181e0ed81c883eb0f540fa8607015e0e1c3268407007a026c08a4c0f88ea05743914c0d81423172604c4711335301e1e4874c937f26ac6a289be980b0e346ae48fd89fa23f2601cd7507fd17ee05085fa98030afc0334bff951a04045474bfd99d610d46904115823222d408a4bfb84a2071259ccbc5194101b60368050925b367405c442586e210941e4892c9447049c09c492d86e22aaa3ebc365194912be5e28c9e888b12e4257844503be31d20ffc49703fe126424e8b388c9b0f541ac4389895612b41c4864c8fa311dc1c686c08f37104c0a283b48c6f07cc6bc83e30c6e054c2048db689eb13d43eb83710fa11e0e511879a845308a449644618ee21dac1f0877e845330d408080fb1841025e114833b012d0036230800d0f052fae02a805b185d2f660a281df006a05a40e8816308f61232530c4d114c12f5e02c805500b6314a5e2cbc506ca0d8468e4bc59a3e0d8c6924bb781560d52155c341005e))))) (q (q (q (ReplayFast.packedGroup 6 0x1141ff859a81b72b844c38b871951025e1f987430f4e1cda034c0ab064a02ac071835b01b6025c50487b711ca01a402282410c6102b61ea8b190562052425b80ad0c85025e0558325012d05fe13183dd1669025e04b833506b6038c0228069099e09a46b18d0f060a18fc15a817f1a6635b41a5409786b6038c034804504d2025c0cb824f099e0c146878a4713f60fec2498153013e2e0c30a8d8516a2035a182cafd1ac619047048d0f148e26bc4558619060a0f646b9889e812f01a4134836b1a1e291c4d789fb0926027c1b5835b01c601a4055809705f22e0a1adc06910810d1e4e789ee843f139c24840e381560c941a380ab06b6087c1b580e286b70d6c034886e86b70d1c03480ab01c60dac1ad821f96320ac410f84130b0a2e0a1adc4f70f92237a071c35b01560d1c1588b831632104c0228069099e0ff41de80e287fb11dc0a4816286b701a41aa8045099e038a1a5c25b16ae11fc21989a310590d1e19a804500d2133c5bb80e388a2038a19ac069032d0906132837b0481091625881511b0a2aea071c0e3140106266c28b8281d311543e7406981560c94055806901d226340c4804504d61f24273816507fe08fc665878306ea10541ba83ff11ca09141ad834b129d09161ba84bd08be165c2a983f704e6253a0c4c0ab00d206241a340e9815601a44c687c911ca0cd41fe80e908aa27fa074c35b09a6358c32083a90c7e15ec1228bc7031e03a21fec455121d062612783d5185a02bc30a811e80d302ac19281891736054c1a38069077a011427387b713960abc27f836716be07c427a83711686222c041437188ee131c6ac43679946209a0c4c0ab064a25ac055832503110abe45083c51139062603480ab008a0abc13583ff06ce01142738165047e286432e8d1708fa0bf40c4436782860f1405a42af868e01a44e583bd06ce0fb42448a21073e12b425b82af08810d9e2448443055f07742be406981560c94034409d808a0aba034c36711ca02743b28045097a01a45cd8153010613d40f2845f191a153c578842b14b62e82034c41d00d10276022809d11ca1f2419a4367892e11dc2fe409d97362b945308153054623941fe809c81d30dc40748366892f1f24472896b06690fce1f988b1078e1c9a248c4550921082610487848923353c1e4875a88b311dc2078c95088510ae578892106f6234a20ec96b1a1d0ffe022845510e5082602284d1028602d409a837b075e082415743af88aa24ea1bbc70d0e1d0dc622a87e286cf11543d5434781560d1c4c68ae517360a8c0a98367064a2dda1b3c377075e01145308367105a038c410837110450d9e25e81f1179e2d7c2a78d5b083a0dc41ff83670ed910765238a3508bd0ffe0508371166611cc4ee43af808a0ebc3f787130fe227ec431837108390ebe392889d0142080c24b8473114d0d9e27c8473084d0d1e1a380ab08aa0c945d343478f920d1c1bb43359772134c19a434781560d9c1ad84bd08aa0d1c2138d5b179e0c94583885686cf0d6c2698455068e2ee21adc04508aa228a19ac04508aa1e4c24887f4855f115446c42ad88aa0d1a0bfca01114a1f1c4ad83671221038e25e8d63055a1902055c45108b226641d780e3120211ec0af840f055e0d6c19a80ab064d038e2738901023611641d7842b1736054c02284bd15fa2244071836b02fe21f415bc3cd0cbd05fe47e864f08be37542a78a5b105a1e5440f817f0ff1038e22c8901075e2b945cd815309ce046c1ff8afd08560adc0b18625028a239c43e8d0f120a1d4c3dd89c5103e26e40c780e30c690ffe2738901023611642158b9b02a6011432683ff112110ae3da847313350ffe47e84bd08be153c52d8816875f24040228b9b02a60ebc2158459129226b4449881507fe07c422ecbad0302111e2ce8d6d1aa910ae4808ae50546139c08d845910ce26444d9899e884b20f45af88b682e72204458872702e622b21fec3fd093a178220ec8c90d620cac05087f0846708cc1e483c50efd08ce5308d630c8238245558233117d0ff66878645158227ea119c23316be0cac42443af87fa0eba1ffc89314b620521fec48913690fee5af89fa87f30f2c53643f387922e421d7cdbb12010d9e0c78c8286970fcc1fc898a868b11e455981ef04f20a0219dc2510be908b60eb822c8653103c543828f17a10ad64ae837684fb35cc30e423189561602116c1d10389023e228878a808b023c192808f008a11dc11683d1055e052413e815f066a02ae05587e88293005c15b8149046109f6022822d056a09f20a4c2af098e0e7425b84b10956052215ac477055e13945728b9b081e1992156c4f9085611cc1bb41c383860d72116c27d008a2b942078517051e12241d740ad815a30aa04eca091771025e5da8d630c8e14a40a988530a660ad2047c09d012e011404780db856230b2047c22d01b6054c04e808f008a025c1568ac7003e2e945da81971ac619046bc8931032e0cec5da832886772ed46b1863f1a6620b442a88f90cba2e7440682590ffd0ca66b1863f0b06242c484836712210ad61fd830510aa0f7c2c18922855b065c5da826911ca2ee44fd8a090b06244c22887ac84d309a4228899284d311444f8426588a229c2116c09d04d21cf206dc045012e027423b835d045a0be417d80da845f07ac40c422d88ee0d7422e8a44813b) (ReplayFast.packedGroup 6 0x14361b78ab6838f0cb405081c689f30f4442e418d898613f422f85510156054c17b85cf03c6063427c41ff898207fa257c4c3118d124624884ae87cf0a2c1f38d4100bd13e623c8bfa888312fc220443f887e1e7227ac4f50f42056c3ce44f58f421f9a272c40f09c22f440ef82cd167d136e5f8857e868711cc1a1425d88e6063c12e8dfe89a707940ab816b835605ac53f434b871a0a8210fc5530a9e154410f4097812e0d2a268c4770b49133e5b389d4899b13340c5818117bd13365f2818319a912f625e818b0306334a25ecbe303022f7225bc0db0e5e1c4438e876f0ea21e240ab82c302de331a259c9c1138e11fc4e1449d809a016c18c8dbe892f09ac009449589862b8a249c15d03e61082008cdaf0ad20d9418f801115e912465948b38891333a40c18bec88eb03bc1f682ca88b3337418f8ce287ff0f741ff420182ae080222ac477040d09a623f847304d110be2728ae517360ca4021842e888b0dfc167839c8883130426188388777199c1dd443f8fa60284388443987be135c3d28536862b056c0ac8798853b0a7418a4433854a0de2215c4f71a19109624a8a3c86f30de426a82c307be17ca20ec859162e20ea1bbc3770f8510566bc83a90829105e2548b2e8043008459844159bfe180c5c2420984120f1c1df872887ff0f7c3b44213810a084a1fec419062d0e261c48d7e838f130c0e341c388f6070a1fdc3c30c11053e282814e84030f2410043f389ae1e3a0fcc1f913ed0f365be8820875f11d43e0422784a2089a041c38701050ade27b84f914a505d64ec817481070adc32f87450522020a1bdc18319ad0dde1e287bc86eb1d7c1e189ea86b71f4c3ed836d0fc90d5e1ab88bd09b623721abc4dd09be293a1aac6430aad08a6069822886971df43b3836d0edd0d1626b84d514910cf613289be866b12fc29242b1856221c4478431796ca281a185c36f0ecd0c16182825f04b623a2182c86904b221fa097c30b087e0ab40978148856b10cc2188ce6856713fc54542b1927225fc12b88d2855b0ab4494421189b2148c1088662855b0cf412f886d11d909a627b852084cb09941348a2e84f32484475825904b621aa134c2a513f9099615289d484c713fc4c140b190960c5c05883db14a9036e06d8abc848b1f8456d8adc84532ffc544417b959a2af416e8c25003a05ec07e8c7c82f7322416e8c8a81b708a40bd80da8483090421984351a35090666e843119c908ce03c86ae844f13fc1e785f4843f370443d8dfe84131cac1e188c083d311c445141cd93a60f144f941a5830a07320cbc18517b505fe563811a82eb2c6c4e64173864a046a034c06910660dd441b414582b6296a05ec0770179017603b805c8287007c5d2411d80ae2faa04ac2270129045e286850b006200cc08f40e989860692071c4f70ae502f60168d64816b0ddc31940ab89fa247204bc71f06f61d8a041c311079901a61bd8b70803301a4055808308f2081c00c8840806b0ac45c14019815601a4041801904a20f5401a84b3173d00d623c8d7c803302ac041806908f2250c01a824d03de26d405e801900ca047201ac06903d60114034826b010611e4055894307fe139c11f832506aa340c05a80350a32133423e809706d6038c0b4814503023362071c2b3007e0d6201ac5ef08f22dbc2b581d7006a2f8205ac04500d209ac04184790156250c1ff84e7047e340c0c38cca810701a4041809d936a078444b408381560c940348083008a139c11f809d016a065c022806902be05dc24580ab09ce011411f81e108a22f840a482fd1a2d02d603481eb0169027612284c708f2103c5728c951b0a1114697809d091610e45f0409d88f2220a041c0ab064a01a423c80831566225c071811702a625ac13c809d075e134c6cf8d6281c701a4559889704aa26d423e8479031a25ac13c809d075e134c6b186410752189c2e7882d11fe217a041c083108102d61b480688107139c022823f01560c94041848b12d6074459080e2810701a40558083091202d205ec1db0e81025e022826b07fe0ab4273823f0156038c50c82f9013a34442698096816b11e4128804509ce08fc05e80b507fe09ac681818b17cd02f60e281d7153902d617a8bd90885025e20b8bb8811f2dac08b408380d202ac04b80b5010602ac1928197008a29846b186490aa603a40478265028604d405e827282870f1c4088b7912cd03a60228a61015601a41928d630c7e34cc273823f04d62b1c00f82d502be05dc00b80e91432168447a847d07b205fc19c81eb10320c441cf40e9808a02f62288148810702ac1928097015601a4563801700ca011405a8b9b02a62b9415180bd03c6020c07489d903d103a61198424817b11e42448459099a252a041cb77017a020c4ec81750faa208205eca610c8a02f432386490a52154c0b98b5f1aae202205acac7002e11e412681ef136a019430340978156025c19280e8812f02ac19280b5015601a4120896b09ce011411f806908f202ac1ff80e30412286423e809703c62c840eb81c5028a1d0204bc3ff12d6082432e804514c2358c3248553012e09c420e894f07be23ba05ac0ab00d20904192896b043e0d143c280b502862de44184241808a139c1268325047e0ffc135820912d6286468b847d099a06e417e8356829321d444440e988a203a422a889a81c7)) (q (ReplayFast.packedGroup 6 0x34647802719ba0b8c028402d99ba00346478cb3010e03ec090802d17b6009c03e80a90af215dc29e85dd00a2039c0348984815333740168bdb00fa003464780271966048407d813907e20c9c16b80510a7a025a016ccb3001a0bf4694832719c610140168c45006204540324073801a323c07d808719c201cc2d78bdb0112336a04bc00d191e159c072809719a2073c0e98242812f003464780870242159c07383990126339404b8d5119b9025e0908057009a0c84075409383aa0784668805f19b10226148803705f62bb2039c00d191e01f421d8cdb1af6350c66e839905c217fa034c3991a85018649f8cdc80bf0204377403987e232f402a831f009a0034647812700f204042dd402d801a323c02a831f009a0fc409680ff197a01e42dd402586be0d941b88ce0801b017c66e8061059a017c66e8039004a00b40068299061e02ca030c325001900a60148c0a80bf0094670803919b60b6401685f1188a017c66f8061193203045ed80bd0f7e14e42aa8a2d0a2e32f2030c05f19be0c64016803919b6009467082d906c617a456985e30732353405c837680bf00b42f88c4505820094670800d07e2017c64c836300c2116465e8069160232ca034c73111c5017e0128ce10072336c16c802d01822f6c3df85390ad22854671809300bd01860128ce10072336c16c800d07e20d8c2f485e3096a00641c14039805a00341f88621188a00e40348bdb0f7e14fc2518cbd11c61d2465940399af633740128ce105c20172012c061007200942e08cda804b00340678bdb00e631140128077080632f4671808919be0c6c1458097196602a429985ec8153023466f802d060e0e6407a409781fa0f9a044c0610072099a039c02d0be1018601c802d00c2336c1a8804080c3003465e840319c6033c5ed807d19ba0b740148051055e14e201cc391001900b65a78b4d001a00b46228039180101766c28bda805b0224659810b197a01cc5ed802d19b600341e98b4f00ba33841a882f900c1017603b80f907e235ec66e82e10f7e14ec29f8545094604e40928cd903b2074c667805d19a1022665e807317b600b466d800d07e2238c2bc853d1b661efc16b808905d63382044c00d06a2100c4018ce3018a0a3c64c8cdd01122bd2045c2f10a5d01ce0168cdb00d3033c17d80c10625018639682b8805b00b403c8cbc805b00340168ce100c2326406780f907e22f6c65e85630a6615e2030c08b005b018464c802d0482017e659800d07e20b9c3df853f0946238c65e402d80c2326407c805f19ba0b6401680150481017e65e802d01f200341f8805f0a8615242aa84a3027201cc093812519c6336452881d903c2337c4ba830880c3003401680f907e2017c2a484a30ac632f2019c32504cd00563df80770ba1003665e80b7188a037407c809719b60c9c16b80f119ba0a240068ce1019e2f6c3df855d0a72066c2b487f719ca122c0a38cd0801b025c66d832701ba02dc078836b05fe13cc05780c11932048c66e83630066025c66d8289009a02dc6228079005a015406e8061064e0b5c0548069022200540448cb307d60032088c13f02aa0d540b48cc481e3311403c802d01f20b5c17a85f917b501a6034841c816f02dc06e400d824633741b1845900190376057806101660c42045c0c519c101860308c45015e03740458061188a02de01c886102262d345a781108117022c520406181ba030404b832717b6336c66f828b05ae1efc03b853900c20aa42aa819b0832107c662803f02ce333c0cf80b719a2075467240dd9932337c0788ce101ba00cc01f8a9281e30c9c16b80cf05e62f6c66e80f102660a3462285e317c22a4c6a682c9042903c619382f319ba0d941a340dd99320c9c1b580f106c6337417a80dc81e3326466f809719b60c9c16b838b05ea337414685df0bc615146a680b9196603c407c8109197a31140168aee81e30c9c16b82f519ba0a342f18d4d017232cc19382d715a60e64078438b99320c9c16b80af17b60e2c29285391b5e02e4276452597b61efc5f08a93042a31121c5c09719b600a419382d701f202f46228109197a32cc4968c0a812f0c9c16b82f905f60bb46708bdb19ba025c64c8363187e337c099828d188a178c3108d4d059304242924097987e0c9c65e82ed19ba0bec5ed82f919c20b5c66f80970716187204bc0af064e32f417d82f919c232cc2ab8621188a03f404b82c90bcd155e1938cbd05da337466f82fb17b60be467082d7071703e41c583ed19c50e2e1af838b1a6114ce29e87ea888f07c4223892e89db2c7c659438b9b5a0a32189cca701b909060608bda815f0c9c1208cdb0626337c145833f05ae0e2c67080af0be2311401682a70ba613b42b485410f7e2f6c17a80c119ba2e4c64c4313864e2d2c120836b0e8a0c4a120c8f3064e0bec1a8824109162f82120c4f308860904294c0191405149605c8cb2826704cc3df452389163342290cd7b19b9051e0cf81a1199e051c662451781fa0e641bbc0f119650dc60648c9886cf049c1a3cad719c50abe00880c5193107361bb82af0a42073428b84d306cd0abe00c8367077a2ddc4e584ff06e20d1c67d8239055e07c428b852304be1eda291c1cd06ee05740c785c286ef0ddc00c8cfa882b1054330452192a2255a28bc90d078a241a1bbc37716ee0ef439084ff1395) (q (ReplayFast.packedGroup 6 0x101c1e883251aa60f4c0208613073500c615d8a2702c6010406b80df013a08fc112821d052900ae192802d07de101c1e983d108ee187c25584111aba103c1688423048a00aa016c32507de11dc263802d076a2e0c25884b9095600dc2278600805b0c940da402b93222674409874d0ca6263a014c01912be20bc50387cb09a62452013c90313861ee440e840d068500961b684c10855007e261814a802b25f453987e5126e134c42c4011940606ec47a400f83aa30f2002c0051979003601785e90bc616cc6a6854100da2d52002c005024e00b466f800d191e003c66d802f002a004416b82fd05e62f6c66e807d00a214f424e4011802a0014093802d19be003464780250022311403c8af30bb6151c2a183db1b6601d42808060802300540078005024e00b466f800d191e009c66e8073093a00446d9801f130900460068c8f001e336c0178005024e00b466f8073093a36f429e8010804b00b466f800f19b60a2c0068c8f000a0c6c0148c45004e337454c802480230144146801117b5009e5a68b4f004d00a61458af31a820c1a013c2cd003621841938065116a359a012c02d19be001418d812700b6013403985b0803f03240128038802b33840078cdb005a337c0068c8f000a007c65980150052009c1728990802b00b466f805b001e336c002831b024e00545ed800d191e0d0414582d705ea14ac66e402787b200b45a68b4f06be1f7c66e82cd05a60a64422827d09e1007e04380fb074616bc57589e880230094002400f801e36145ed82e30a41003e0078ce1002200cc0168cdf000a00346478047004e01f402880750a710046002800d191e326400f8bdb004e01f402885390022148200fc00f19c20be40348990801f003c0028127001a323c1fb805d004e302c6ee8b0e801f003464780f9020218846224005805a337c002831919ba003c6bd8cda801f01bc0168cdf000a0c6466e800f19c20034647801f17b6009c605853b093e0d0414582a6803f01bc0168cdf000a0c6466e800f19c2003464782f50a5e336c1a0802905a60b341db801f14ea26ac02280be8053003406c400f99c20b5c29782e519b500160378ce1000a0bac5ed800f1b0a336a007c06f19c20b94002c00f19b204940168cdf00b60034647809300523394018802b00de33840068c8f009200140268c9919ba022c66d834100fd00c60408522805700a4672800f19b204940168cdf00b6383c2ad852d0aea017c6228031005603e4031819b03aa04dc668402b824a00b466f805b0ab615d4015405f824a003464781010057017c2914029801e3364092802d19be016c0068c8f0052336c03b8c45005601e4042805d008e0222042c02919b601bc6708d7b05be337203bc02919b6338c5a68b4f010a0b5c30a80770c4102160078cd9024a00b466f805b001a323c042809397b6011c013807d0113364460540858052336c6718b4d169e185431082fb00ef094423c8d47064d00a60078cd9024a01bc670802d19be016c0068c8f068200545ed80290092001464c85d5188a01dc03fc02d19be0a2c0068c8f005e0a9c2e985d90aaa01fc18380a7073203e407d8b49196500a60168cdf00b601bc670800f19b2049400a8bdb001a323c0148077188a01e44d885b080ef0b5c0c24029805a337c02d806f19c2003c66c8125002a2f6c0068c8f06820a8c671802900f202046228cd1006206f403b85d30ad20b6c66e82f5036a1004662835d06b225b203bc02d19be0a2c0068c8f0556107c2f58cc4805300b466f805b024a0a2c0068c8f068200bc6df85d7054d005602382e700fa3644014400f80de003406f800f03c23392007c00f03b201bc0e98ccf005a337c231847d001a323c6708cdb06820b9400a8cdd05ea20641ac89a8802b0b6c21885a6801f01740378ce1001e0b84290400f801a323c0138c0b001e31140808014801f14ec6cc85391bc614f403e800d191e009c02381d9199e09540168cdf0c2a18840f081d3033603e4672897519a2064c5de81950282003c09080a480df338c0378d0a80e701e403e8197188901be17c802d19be01bc66e8319009a016c66d82fd17b601f43f5853906ce156a037c403150101860238c99006703245ed402d997a00cc45d802c80671b6c61f8cdb0066311403280f9197a00346478ce100de32cc04385af0ab20182037c033188a01bc07c86db00c901be0398ce319c232f418883f7001a323c1438291052e336c66e834105b20d7c0374073876224d409e403399c20034647802b197a01e4080803319c601cc65983b11a86336c1a08077193202141f883ea80ef0ec46c94073997a0034647810100c2156403940618af2025a019c301006600346478ce100f2049c08083f7027202242bc8cdb1b7a2854030403397b601dc66f800d191e2f6c0138033064e0b5c02885390ad230fc6708cdb142a288466e403397b630fc670800d191e009c66d82e700a214e42b48a150066337200ac05d001a323c015801480d332640068d7b01b233746948ad48073140464c402d99ba2d345a7802d17b60bf4694832719c600e4622804f8062019c15f8588805b00b466e800d191e013c03e80690a7214fc2b484a3012603e40808c45197618841d8898519c6004430e8c98812702a466d82db19ca0d9c04940a985220be409e832719c60fc4511406980fa) (ReplayFast.packedGroup 6 0x1b72030c39300c216346b44061900e07d43c383d900fa01dc35d86b70d7a0dbc150806080fb015c02c86810d0e19fc33e84df0b321a3a030c6b70d7a015c02a86dd05a60b0c633810d197100b6016806100eb0e4c5e04061805a01d4383865b0c56154403086c480eb000c38140618d321a82016c02d00c201d437140798caa1a6203ac6d917820e341ca823d00f208f45e08395071a01d430885510d3201f203cc0750c1a15c434e869700f21a6a03ec0750c1a15c435d86bd0d6e01e61ed850d12821b7203ac05700b618a41d386e680c300b402b805b0dfa1bd45e086ed065e209c1c681cd075a18442a88699121900b6371807500ae016c02a805900c2209c37f890d0df619cc34c85b70b72141c284846d0cb618ec36e86f9139a0ee4016406180b60164030866d0d261b1c36183c7098610a435f82390d4a136411e8d09005a1af455986dd07be09a433f406189fe01e403e807f077a0f1c03080b50cd501fe02d805900fe2d74416407f80ae0164125407d80f22f0402b805500fe1a8c33c86990b7214241c6807c80ff01fc11c805700b60164125882d0d22097c6848465005a1b7203fc3c70ce101f631d86ea80f301f403c86e480fb11bc3e489b503b607bc126808e80f311bc03c81ef136a16940e181db0bde2f5a03cc50517820dac03c8473105a1a641d486510de101e62828bc106d619ec34c83a90ca21a1a03bc69903e616d46ad8bd480eb1314127858d056501ce1e784ff0e4101be317866a80db33b40c18bf280a311841ef805080d30ccc1f7406585a20b3c53a40638fba11fc3ec4053822e014a030c24d0e75017e0f0828080bb000c0b2405187b61dea026c45f066a153c24d404789860bdc055845f03c6054c2a88d07038901160018326808713f431b4041847a09fa01ec3c70342068c083403b89ae0cac12c857f0a6e038c330841b134d001604e803b000a00b6572802d0f5100ee48688271ad612ac26584e11b6e0ac40a989f100760104443403b87c616746b68884800b00ec04e8827000a08fc16983ed007a2334521897900860e343e8815304d629c45e28d8c8087233452184df013a25e448684fd08f6209c26189cd065618dc2e38661008611f45ab8a70808712340f185c514e100f604e8827000a08fc01d890d08a600f2020c8cf11a600fe23f8336807b13f42618895132226ec26e88850b5635e431b83e30656054c3e889cc80770274158400582be05dc23d8005003200ec2798303095636dc1ce8153007a09ac158800511ea2334538897903022eb201ec2ef088900ee53788d0806711dc056811a805f0574205847303e6063c1f186350842168c2ce802f0276141c6ea86390356119c23585cf00f603fc18e812b1b8d00c61508ae50f520bbc016c28f09c900ae10f845e80070c9400184d1079611dc013839f005a100c0198bd30fbe00ac23b8027006100ce0da818880631dac06b402d80060f2c23b8027005616941cf83f90ed6100c00b80531a4d00ae26384770006098c0a18227064a046c57e80271ae62f4c201861302161b040da80d6804f0ccc149401b814207fa001c019098e000c254847709560ed400d8387064a0e74513803102c60afc1c982a302a60dac417875f058e2752011c477002712ac6774003864a11dc00d838700460e740188a2700062b0c019400380360c9423b8023073a009c00981dd06520e1c01882bb051e1b441498393005a0fbc0b9802b04423694001820d003210d452f402b898e12ec10c823e8027006c1c3832508ee008c01386d100260a4c26384bb080a006c1c9823f043611dc1da8387064a0e74513803102c60344263872d037e06e400c82291625009e23b8023073a006c1c383250062354c51386d1076a0e4c01684c7004e004c08d8b0d01aa2d240b1802b0e5a06fc3e6803780322c4a015c4050035009e23b8023073a006c1c38325076a0a4c1c983251aa600b42638173161a054406a80950975008e00d8387064a11dc2588413004e187c01183d30676058a011c02b01e6008a019c38708ee187c2638163049a2bfa015c0270032006c04f838708ee0c9430f815307260dac50f8d4900562c9c4ea402b80360e4c417402380360e1c23b8325004e187c25884c709721804207837f082610442048293072600b401181fb003231ec1ab803300562072019c02b135626dc3a881c7113100ae2f7817b0ebd009e015801b0726005c013847706ba00fc01d817301ea00cc2028477081e0c9400d837f09620e4c01684c707e200dc13d803d0f9a1d44228874e806f09b414f8477164a2f5c2078bbb06fe0a0c0658129006e00f60bd803980321d7a01bc40f06fe032c5e4899104522a3454784cd0e9e0b14119403388ee00cc13b8a62806711dc00d84b1098e2bfa015c01b0726009c23b835d02c212c40b984c704a62bfa013c01b07260c9408d801b0726010c01e8411064a0e1c4018017005a03bc00c8477177600da00dc477005600c42558d5d08ee00ac01883ef064a006c20782d1080e0f441e9802d004e00645c186211006035c06f8b49006608fc5a48223006f036c3af4033926608dc5dd84b6804f11dc0158031064a006c20782d1005a058402182450032280c259802680632eac1da402b864a11dc1f7840707a20f4c285802d098e187c015839d006211dc015839d07de)))) (q (q (ReplayFast.packedGroup 6 0xb4000800b0d1218bc2b785f70dc6015433e87c50d0a2cb43434055805a0004037800b0d1218bc2b78d5b0dc6296c5d8814502a61a143e8868c8017000401686e300061a341c982a1089a1b72000c06f00ae015402c81e5000201c40d68505020614242e6871a800300040ab806f026a209c000815702b2000c34f400183ca01cc037800100ae015402c81a90b2216546ad85090c5e01ac31d805b04061ab4354809f1312002a038c13b0b961c6a035c1e500aa01640d4813b0b9601cc348817d0d45016e0f8805500b207940ab822a805b01c4000805700b6015403586f70cf200b437586290c22152c03b402d805a01ac37f80010cf201c437b83c300ae016c02a86f3065e0eb4308854b020a027c005402d80de00b4038805700b6015403c86f70daa04d41fd832f0de501e602b805b00c218bc2b68d6107561b64038c07100d61b1a038c06b000201c433c40738eee1b8a038c06b0dc601c403986ff0e72027c03c407380d6015c02a86eb00e616e428480778c761a8a039c06b010d01c603580710c5e15b46ea808680e300b436a406f800219c2035c02d00ae0164035806f0d861b4c32c85b50b72356c284862f0df6000c3808abf105901be016806f00e2015c02c86930cb21a52038c08500df01ac371805b00b216dc2dc85070a12196c23686dd00de01c401886be80df0004016869500de1a7c001882680e31b8c270802d00ae015431d80710d9e1ba431783850df101c602b805908f62b440a9863480d7000402b805b00b219b433b806b08f216dc283865b08da19d436e8ad102a618d4335406b800200b402b80590cda19643374061805a1b22005c3d1070e13e43f486211a86101c30d811c8013050c0bf40018dc600b403080710002002c004806b0476015c02d805500b22e3462d8cb519f2043c0ec8d1504b201f2035c0010016002402d80590cfe01ac11d8cf9197e09bc0e78d0480d7016c02c806b03a607640f28cf680d7016c11d8d1480031ae4005807304d6125c02b805b00aa00043598257048e32dc63085b7021a043c283872d0e0a196c38440018012002c039826b092e131402b805b00aa016432c82590aa232dc67f8c61172e199c086810f0212324466080011a46168404d84cb0299000602b80590cb2154433380010d5a15fc355400180ae016432c85510b6a159412c80f909b207dc035800100ee07341fa833f042501de27e845f08de16fa039c0570d6a1b5436686a70b0e15443338a670d9501c600486810d6a015c02c808a80170fb402c8077001601cc02a8c57021e2da4004807d00b201dc00580710d6a022413586a504b63402044c23b19f901c6004800b00b201c402b808909ae1664045cd970d29022636580090016016403880570cb216642db855109aa141c04586dc80e3015c02c86810cfe1a3c2cc84d70d0d002e00480710112002c34483df0d0d002e00480710112002c48683df0d79002e038800b0dba015c02a8059049216dc09d8507011e1bec239865b035e299437c408f8012002c36e807101120f7c02b8059049216dc2838551011713dc270805b00b21bc4239846b011611a420481cd08fa2cdc6bf82668117016c02c847308d6123c22f408980ae016c02c86ff0daa1a3c36384fd049216dc2a883a90a0e171c384847308d609cc24783f508bd01c6004808900e2022a03ec10d00f901c61ef851f00e1022e34786c700ae01646cb86a2801710b403b80730012015402c8797001601c404586f3011e2cac1af82c318aa0e5436b408f821a043c428807c8117015c02c83df09aa1af458e86ca80fb015c02c868f0d8e1a8c31a815d17de1c12005c07700e610b43cb807d10a2002a03ec05500b22cac21b8c4100fa0774627407d8116024a03bc0730012131402a8df903ae076c0ec81cb01da0ecc0a684e309c202fc3cb86dd00ee01f40478093188e10dc62f40938a3e1b5436382570d65023e6318c6b183e0d9415640778012072c1e78df9036e04342df4073801201cc341819880e7002436f87b080e3015c02d80590d9a1bfc48686890df6196423988e108d1002e262810d021e163428d400980ee025402a805b00b2314c00481d918c1002602d809500aa01dc0048c7100e6023c0498c6e801301dc02a805b012a04740f08c6100e6364c60e808f18de02241b2836118ca31b4004839505a5002602a805b00160024038842d087a3124105860502e10256047807300ee025404b805500b20784627805900aa1ec46c98c1b18ae354459583650111025e03b87b100aa01645648073098a025c135809909c60a7204bc05500ee016462c808f18ae01cc0498c4e812b01cc0ed81d90396023c039807700ae01546188c331852024e28f80890dfe0f6c37b408f80e60fa2045c05500b208ec626407980f21a8a044c6cb0de6096435e40858d321ae203bc25108f2321403b84490c16015c02d80850d8e1bdc37586290c221544043c6990d4502161288479190a01dc224860b010a1b6402b805b075618442a880870d6a1a6434a408780ae016c1d586110aa2016432c86b8810b015c02d80590d9a1bd448689cd0c1e196203fc551077501de087807680c30f4c030807780ee1c8203ecc4b18e610dc634407789fe21440ec8a5880c3016c02c8061089237e440d4061805a0c941c980610d2e000c34f82a10896) (q (ReplayFast.packedGroup 6 0x4d426d8a3e801f003c00ec01913d5003e11c801913d62f041c98d090036003c00284571099003e002800f003a008451d88c30bf61dca010cbc3000a286a00ecbc3047a342400d801d1282112c50e401d801e27b45e181cd047a342400d8bc106d60a9400e815b058d00763b4837912821dd2007cbc3039a342400d88270ee223044e6805b1471003627784eb00e201cc025820e80130164004800d001e03340638bd90942129c0f082350041003e00e800905fa003c0138b7b030e2d12013c37d004e00740068009018e29ac1928a10804f007417a8008803b002400785130a1e009c0d2801c804f06d4004401d80120614004800d019a034c00d80190a22144c26284c9023e009c00e803f16462b145a2810106160df201fc019098e131427a401d801e2b6456f81a10039009e00d84c509921f4c21f8ae706de1f6a010c009001a031c069800f0a26131402f8ace801b0024006802105fa0152010c00d098a006c264802117160b7c0134021801a131400d84c900422e241728027872e2e3a010c009098e132415e400d898e1314264832500360ae45c4801904c90026006832507da0022006c00d004e0112006c00d156a00242018afa801b002456b84c709920ae400d82eb0041002600484c709920ae4004803f001a0ba400d400d801e062c5b9400980a200fc007800900ae0be417982d7019603440c5800f16e62dd457c8adf063e0d940064059801e143c2464009864a003c26284c900b200245bd4059831600fa02bc18b16fd01562648b8f098a0022028c03f001e062c5b6403f8a221314264803f156a0144203837280a313142648325001100fe55c803f152a04c402282d705e60be45578aad06ca0c7c2f485e31a9a2d545df8a90808b132426284c705722ab400c833c807f2a9c55c8511098a132406580c3156a2a6c2038a9107ee0df44e6835f06820dcc55782ed1559009e175801a80430ba45d1400f8032003c26281d503a22e645a98a02801f006425284a103a2003c26382d5004213140f584f5090e2cec0c18a9e804700640dd401b8046006c6a58026806b1f5470a8336804f006c013823b0036250401140278036008c5ca8947133e008c00d88fd004e00fc01a8827098600c41a581cc807f225401ac027003600144cb84bf00460a841b58991071a07342154027804e0f82018c08508bd008e0118998804f001400d4023803611340028996803700644ce40138792006a004c175099d0016049800917860014684823d00460c0a004c77700060c9c23b80311776002400281d300060e241ca8d6b0d8212ac6c48625073a07542c980bf05f6004c1568149154a009c218835f0fad009e10b80270a3e282428f81cd00da0d8415b8063117e007c424402797ea060c67840138922276c15a8bfc8013001423b8009047a2f0c684801306050026002877704d611dc24681df08fa000c0138045072a35ac22a84d10d8212b425581cd0c4a0e7c00440278a32009c022800508ee0e546b5803f09a21b0425682cb0c4a03ba013c3bd0a3200143bb826b08ee12340ef847d000632141ea84d1064e0e546b586c109561894004c39d01ee0a8c17d84bd056201541564005800600142558d5d072a0c9a002c04508f60ed400481b9091a11f43cf8d8504a2146404e82a3000a000c1c482f9039a35745dd84ad09c62b1c135805909a20e841f68056801311ec3cf8035001201440138d6b158e134425682f91b0a016404982ca80b3187404680d6804f000c01386d11aa611d2028c009006a000c1eb847b158616fa01fcd6b011e105a004c47b0012105c602400988f61e7c1a782a1006a0e246c2835300ca2eec6ae84e3013a188461180f3025e0274135800307d2069c244885500a2002201ac0030f3e00d40e6877708f6321404e800507d2134424b872d007e2eec02c822f08fa09ac64282a31b0a122c0e4810f00af015c15684bc80af09ac25e805584f20db4212805717ee27b45fc83a3179900fe1ca8044806b0d3449e400580060012004c003006a0024002c777000900d604e8952801300240f98757026a00d413985310b8e054c6bc88050fa2272201ac25913c100263fd8003121a00d4004809d08f6245c01f836b0542357436084e302a6021c02a847f11d234d4434405591ee249443b83df154500fe0018ab1121a02744748735026a300c3bb8304806b139c008c01900130274001895f122a282c417825900220024501803f02a600d403e8088807f09640f9803f13ea1e34298401180060152004c009081e0242004c01102c2027411f80190126057c001847b04d606ec68c80b100120ce4268839f0a3207ac02c8b6e8023027411f801902be2e6c61c8177082209ac16a80108127000c1f6408f80060e241eb408b8eb20ffc3b0403f89aa00fa044c94d137a1d444e38991026a16a2043c8a512b6276c26f815314b616746b689110382060454b408584b607c42a9854f0a6a09c452d81791aa901fe0f8888a80fb00642298a0280f317ac30a835c80ef141413a8271036204945744001800216ea039c00114b901c60008a7c80df281c3e5818f122901ae0ab8cf280c301fc2e7405b976202845a3405988ee076c4eb405783160dea02ac9f50ebe277c4ea8c0d122900be0018316805b0004017400b813e1252000c01900c200b4000867b00de) (ReplayFast.packedGroup 6 0x8e040800d00b1008600980010042019200bc013000202c400b8021810a00bc48640178002029400981cd017e11e40f9801704a20084068804702a6095401180e5023636dc0fc822d04622b1a010c2590319005e05880370149004e05880a9002a2c0c00080130a9e01c4001801909fa117c04183c1016e00b405684930095004e0018019157e02940018019002a00040428013004201b40ae801703fa188c3994021800613dc00c802d009602dc20583c102b60cd200bc54d0aa6000c07c84f700320fc40ae8b81009a028c0f2807680270054000801300bd005605280b10152005c000801508f2094401081cd017e021c01f80708043000c00c8325004d00560008021002a006401383250002073406a401580060052010c0bf078a0a8c015896501560084017c025016900ae0a98b830189005e1518b030002020c01580b1008a00bc024804f002e00ec0ab8494807713dc24c803b00b60db410040178002005c27b803c809f022406380950c2e016201ec083007a014c012805a8093018c02a805709ee31dc09a80bc808b00ac0548003018a020c021c0c1000202fc24a403b89ee0202017c82700fa13dc04b808d0002303c391801902a62e0a015c0831606000405480bf005e01cc032802b00a100be05f8b030152020c000802f084e17dc01b80350cd202d201bc001010602a427480bf015211e40418001006d00be05f8b03015211e40418001005e011401bc0170142096401b8046805f02fc0418001006a243421380031ab600640ad8202802305bc1084001817200040278093002201240bf4001813a01c404380b1000200bc04d400181520f74282850303e6000400c80a50076029a000c00104b20292000c32d0a06010c2948b9b15ca00440a982a30002163c1a480e1013e0a6a01ec0a10079033653f81570321030606680b0802f005c03940bb83e213642c5401b803617ca01ac05f01420192000c0c1014a021c05480bb0a2a01c412c800107aa02c419683d30136140c021852915a2054c01a84d7014d03061de800109f60f54581845f0aa6193c6ea80a900e2029404383bd015607cc28c85151b02171401f819d015902ee00c80c1077a01a6054807101ca02aa033c0a901a607f2022c08309d1005e03180a100b5002600b804500d202c400b8009008a028405440098012005c0228038802f01d400180e28013027c1e9824f023202742b081ed0176005c004885303ba269200bcd83002e019a034c09f089e01a43f4404d897e0132072c01902b602a2071c0db0031037e06e80db11a9030e1df809a817b171c38d401b8586006a000c3cf000102de27f800080770db401d4025878a0092041c0bd0186020c05b4095812a04d404540dd88a6006a06dc4570035036605480051051035e052800512b10356413890d0f0602aa008c0050021034e054815d015903464b28062819f113429440cd814200e2065c0a9010e027412880a7014a0f5404d807104b210542bf403380660042021c4d51552010c330403d826a00f200cc01913f9008600c8020819300641ad402f803200ba037c01900dd005600c8014818f006421f40c5803213d2061c01906e9030600c83fc817f006464d40bd80322ea205cc019187502de00c8bb2816b006449340b38032211a058c01913a902be00c88a8815b00643e540a9803220ba053c01913bd029600c895e813700644fa409980321b8204bc0190ef9025600c87108123006441d408f80321f4a046c0190fc9022e00c87b2811300643f640878032282a042c0191289020600c8a5480fb006453b4073803228da038c019122901b600c87ae80cb006448f40638032219202fc0190e7d016e00c879080b300643ed405780321e7202ac0190e39014e00c876e80a300643b3404f80320c5a025c019140d01261d28000808b0e3c5e0403d807a03a4083403d8a0a053c59e856f0a12356c2e68203007a09d2004c009009d01060048380805b002415f402190ca07cc4a2401d805a0972006c5c5033a3602000c00d00022552006c01d00820032000c825004227b4025805100020ebc029400180a2012c01089ed001a03e418a80451a6a2eb469b8d8d01020fd4093832300920002028c055077a014202ac9ed0096014c186802080a713dc261803080a300744f6804b04b60814136800d04a211e4390841704d635ac02981b2809700743bb889e808b07c412d8530807f0964023402193ca001400e400f88ae0c9400d400d8032003c01f89730042003c006801912e60e4c150844d12e100fe00e8005001a0e4c01f884d05421134427403f801a0e4c01f82a113cd00fe4f68045007e11343b94045889a24aa01fc00d100e227c26a825903e6236c0b7844701f6162a013c2a500350086002896e801b003401087f313da009c41387170c7a20fa010c021000a003442689ed0e32209c27187c5196235ac41a884f107e10cc00d400d8042003400289e4801b00843bb802113da13dc2618027008a16742a78d791a6635b42e3800d08be08240e681f10f46355419f838d011605bc01f82a114ad00360228d790b8e16746b68d3313da009c238889f04b61e8c5ab865704e609c41918131010200342268484808b051444f403f93da13dc26185ad111a22bc1c682a1089a2312010c021004f003c4aa402193c6242c00c877913da))) (q (ReplayFast.packedGroup 5 0x5a016c00706d6096c016882707e6210a016c25b003e13dc0f8803108de12340f182710b9215946aa816d08862c54020402b805600744fc402b803a006c013801d105600a60f8814502b61172013c01d004e2354012c8d70016232c003800f117222cc0f48024804f00744528023803e000406d401d8012007423f8003089a235a00ec01d08fe20b200ec44d08fe007412d807f03e211fc241847d02de007412d8aa31ae202ec2d58565024e35e41d485c914b609c40aa81e303ce000c1b4868b0a4e173c3d5401d80060072002c00501ad00860028872800335ac000401f89c2000200ec0051301006e002895a803300144ac4017800a25da00acc7f0001004e0028952801f0e34000400d87260002005cd4b000100263bb8000800b000411e8001000a000403a8d09001609fc0068009001e08e406e80df13b61e0451585fb14d1003e0008d0901b500360008d09000200140048821000208f44a0800f001201d441381cd17820dac06d800c801f00241e68828801b210c42d885f068a0f7c00d400b92820002004cbc30001001e150800080070014000c003000e00cc0004003800600a2003c009000e002c0658000801701c404380a90016000c6c580a48017000c00380a900320004045806d00b2022400581f50119002e0f9857f0cc235e403340078006029401c80a900e2021c000821f04b2199c05384d70afe168404d83d9089d000e00380030013003c00c40078012001c009808300d1001e04e8009018a0064025840b017e03e443c8013001a02a40438099014e026c038806f00d2007426b8a7f03e605ac03580cd00c2030c24085a30b3a0f9403d82610a0e0cc4003862c80130024000809d131a10bc08d8083017e002c009c09d0171003604e80ac8017004c0544009801214a40008477040e0372004c0cf0031000600a8009017e00340e6800b013a000411b8013815a007c057400b8016005c054801302a6010a005c0170152004c0a9800d013a000412781650c4a11dc05f828500f2002c5ac40178026003404e805d0399004e009801580c6002441380910002009405940138012004c0ab800d013a023404481cd1606000402c80c90855004e00a8b410012073400080130929005600481cd16060034000824f0156021448684390169004e0e68001015600d2004c0b10152012c00180e5001a0024101859d0032102c04380a7002607cc038401389ee130419584d707c9003605480a50026008400b8015160600040e684fd0c9e375425785c703e602ac0118073001a023a011c1cd000202ac58184fd08b614743278dd5095e171c0f9802315560db4064800d00f9) (q (ReplayFast.packedGroup 3 0x2814004800c8003001c00a8005140a00140018011000e003c00480130052000400f88a48027002400b80030025005e0018011000e005400289db07be2a8c007400d800629a401488cc8017000c00840078006002c003800d064d002e0028a050012003c008800b002e004c0f88aa11a6a05e458240178012003c0088029000a2292009c00511aa009446c40118022001400a801a8023036c00c400580221134002401180060024007844d0026007400888a2802711344ff401183e2096c008400f81b2008c226882a801700ac00f800101b600ac0058007001e0734220836b003e0004561802708fa00b4009802107e6) (ReplayFast.packedGroup 0 0x2c0038015000a001c1928001001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20753 : (runProg 6 (evenMask 217) (s20753,get4 s20753 0) p20753).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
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
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h52 h64 h76 h80 h84 h87 h90 h93 h102 h104 h107 h116 h117 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u40 := (R u104 Z2030 104)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s20753 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1312 u28 28),(R (R (R Z5743 u38 38) u102 102) u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u104 Z2482 104),(R Z6886 u80 80),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3722⟩,⟨⟨(R u7 Z342 7),Z5433,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5886,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2839,(R Z7068 u80 80),Z2839,Z2839⟩,Z4203⟩,⟨⟨Z663,(R (R Z5528 u93 93) u117 117),Z663,Z663⟩,⟨Z1871,Z6204,Z1871,Z1871⟩,⟨(R u62 Z3181 62),Z7657,(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R Z4679 u117 117)⟩,⟨⟨(R u52 (R u20 Z977 20) 52),(R Z5639 u117 117),(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨(R Z2264 u12 12),Z6524,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3503,Z5042⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5363 u38 38) u90 90) u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1373,(R Z5767 u127 127),Z1373,Z1373⟩,⟨Z2585,Z6918,Z2585,Z2585⟩,Z3780⟩,⟨⟨Z459,(R (R Z5457 u38 38) u102 102),Z459,Z459⟩,⟨Z1706,Z5980,Z1706,Z1706⟩,⟨(R u121 Z2949 121),Z7262,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4307 u90 90)⟩,⟨⟨(R u7 Z707 7),(R (R Z5550 u93 93) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u7 Z1996 7),Z6292,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3232 u64 64),Z7781,(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R Z4952 u93 93)⟩,⟨⟨Z1088,(R Z5663 u107 107),Z1088,Z1088⟩,⟨Z2308,Z6608,Z2308,Z2308⟩,Z3566,Z5216⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5383 u90 90) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1459,(R Z5796 u107 107),Z1459,Z1459⟩,⟨(R Z2661 u116 116),Z6959,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3859⟩,⟨⟨(R u76 Z574 76),Z5481,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1765,Z6040,Z1765,Z1765⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7455 u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4405 u93 93) u117 117)⟩,⟨⟨(R u1 Z817 1),(R (R Z5582 u93 93) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2151,(R Z6363 u28 28),Z2151,Z2151⟩,Z3359,(R (R Z4978 u93 93) u127 127)⟩,⟨⟨Z1121,Z5700,Z1121,Z1121⟩,⟨(R u62 Z2354 62),Z6732,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3611,(R (R Z5260 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R Z5413 u90 90) u117 117),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1569,(R Z5831 u127 127),Z1569,Z1569⟩,⟨Z2732,Z7003,Z2732,Z2732⟩,Z3882⟩,⟨⟨Z599,(R Z5504 u117 117),Z599,Z599⟩,⟨Z1827,Z6128,Z1827,Z1827⟩,⟨(R u121 Z3046 121),(R Z7593 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4545 u38 38) u102 102)⟩,⟨⟨Z909,(R Z5608 u107 107),Z909,Z909⟩,⟨Z2196,Z6460,Z2196,Z2196⟩,Z3427,(R (R (R Z5011 u38 38) u102 102) u127 127)⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),(R (R (R (R Z5724 u38 38) u102 102) u107 107) u127 127),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2413,(R Z6829 u28 28),Z2413,Z2413⟩,Z3645,Z5290⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5342 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1353,(R (R (R (R Z5749 u38 38) u102 102) u117 117) u127 127),Z1353,Z1353⟩,⟨Z2507,Z6890,Z2507,Z2507⟩,Z3733⟩,⟨⟨(R u1 Z398 1),Z5437,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1663 1),Z5918,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 (R u87 Z2858 87) 120),(R Z7074 u80 80),(R u120 (R u87 Z2858 87) 120),(R u120 (R u87 Z2858 87) 120)⟩,Z4227⟩,⟨⟨Z683,(R (R (R (R Z5533 u38 38) u93 93) u102 102) u107 107),Z683,Z683⟩,⟨(R Z1894 u38 38),Z6232,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u126 Z3197 126),Z7701,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z4719 u117 117) u127 127)⟩,⟨⟨(R u52 (R u20 Z986 20) 52),(R Z5648 u117 117),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨Z2282,(R Z6538 u28 28),Z2282,Z2282⟩,Z3522,Z5049⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5367 u38 38) u90 90) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1381,(R Z5773 u127 127),Z1381,Z1381⟩,⟨Z2611,Z6923,Z2611,Z2611⟩,Z3806⟩,⟨⟨(R u76 Z467 76),(R (R Z5462 u38 38) u102 102),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1735 u38 38),(R Z5992 u28 28),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2954 121),(R Z7294 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4331⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5558 u93 93) u107 107) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z2083,(R Z6304 u80 80),Z2083,Z2083⟩,⟨Z3323,Z7831,Z3323,Z3323⟩,Z4958⟩,⟨⟨(R Z1097 u30 30),(R Z5668 u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2318,Z6650,Z2318,Z2318⟩,Z3572,(R (R (R Z5224 u38 38) u93 93) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5389 u90 90) u107 107) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1471 u30 30),(R Z5802 u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2665,Z6965,Z2665,Z2665⟩,Z3864⟩,⟨⟨(R u76 Z581 76),(R Z5487 u127 127),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1788,Z6056,Z1788,Z1788⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7512 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4427 u38 38) u102 102)⟩,⟨⟨(R u65 Z845 65),Z5588,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2161,Z6404,Z2161,Z2161⟩,Z3376,(R Z4987 u117 117)⟩,⟨⟨Z1126,(R (R (R Z5708 u38 38) u102 102) u107 107),Z1126,Z1126⟩,⟨(R u62 Z2367 62),Z6757,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3616,(R (R (R Z5264 u38 38) u102 102) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z5420 u38 38) u93 93) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u87 Z1584 87),Z5838,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2743,Z7019,Z2743,Z2743⟩,Z4055⟩,⟨⟨Z623,(R (R (R Z5510 u38 38) u93 93) u102 102),Z623,Z623⟩,⟨(R u52 Z1834 52),Z6160,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7602,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,Z4567⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5618 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2213,Z6484,Z2213,Z2213⟩,Z3446,(R Z5021 u107 107)⟩,⟨⟨(R (R Z1206 u23 23) u56 56),(R (R (R Z5728 u38 38) u102 102) u117 117),(R (R Z1206 u23 23) u56 56),(R (R Z1206 u23 23) u56 56)⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),(R Z6847 u28 28),(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,Z3661,Z5305⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5351 u90 90) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1363 u28 28),(R Z5755 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2541 121),Z6894,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3741⟩,⟨⟨(R u65 Z422 65),(R (R Z5443 u38 38) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1692 65),Z5958,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2938 57),Z7139,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4255 u90 90)⟩,⟨⟨Z695,(R (R (R Z5537 u38 38) u93 93) u102 102),Z695,Z695⟩,⟨(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),Z6248,(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117)⟩,⟨(R u126 Z3205 126),(R Z7733 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4935⟩,⟨⟨(R Z1044 u23 23),(R (R (R Z5654 u38 38) u102 102) u107 107),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u76 Z2286 76),(R Z6560 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3530,(R Z5056 u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z5372 u38 38) u90 90) u102 102) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1390,(R Z5778 u127 127),Z1390,Z1390⟩,⟨(R u52 Z2619 52),Z6929,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3825⟩,⟨⟨(R u76 Z481 76),Z5466,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1752,Z6004,Z1752,Z1752⟩,⟨(R u121 Z2958 121),(R Z7300 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4355 u117 117)⟩,⟨⟨(R u7 Z723 7),(R Z5564 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u57 Z2099 57),(R Z6324 u80 80),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3333,(R Z4965 u127 127)⟩,⟨⟨(R Z1102 u30 30),(R Z5674 u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2336,Z6672,Z2336,Z2336⟩,Z3589,(R (R Z5236 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5393 u90 90) u117 117),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u126 Z1546 126),(R (R Z5810 u107 107) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u52 (R u20 Z2675 20) 52),Z6975,(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩,Z3874⟩,⟨⟨(R u76 Z588 76),Z5492,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1815 u67 67) u107 107),Z6100,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u57 Z3021 57),(R Z7578 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4453 u117 117)⟩,⟨⟨Z859,(R (R Z5598 u38 38) u102 102),Z859,Z859⟩,⟨Z2177,Z6416,Z2177,Z2177⟩,Z3386,Z5000⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),(R (R Z5712 u38 38) u102 102),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u126 Z2386 126),(R Z6782 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3620,Z5270⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z5424 u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5846 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2777 62),Z7026,(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R (R Z4079 u38 38) u102 102)⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5514 u93 93),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1848,Z6178,Z1848,Z1848⟩,⟨(R Z3121 u116 116),Z7617,(R Z3121 u116 116),(R Z3121 u116 116)⟩,(R (R Z4607 u107 107) u117 117)⟩,⟨⟨(R Z943 u23 23),Z5627,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z2245,Z6500,Z2245,Z2245⟩,Z3456,Z5029⟩,⟨⟨(R u57 Z1239 57),(R (R Z5733 u38 38) u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2454,Z6859,Z2454,Z2454⟩,Z3670,(R (R Z5318 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5356 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1368,Z5761,Z1368,Z1368⟩,⟨Z2560,Z6900,Z2560,Z2560⟩,Z3760⟩,⟨⟨(R u65 Z430 65),Z5452,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1700 65),Z5968,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2944 57),(R Z7217 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R (R Z4271 u38 38) u90 90) u102 102)⟩,⟨⟨(R Z701 u80 80),(R (R Z5542 u93 93) u107 107),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u7 Z1990 7),Z6268,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3209 126),(R Z7738 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4945 u90 90)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R Z5658 u38 38) u102 102),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2295,Z6580,Z2295,Z2295⟩,Z3545,(R Z5200 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5376 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1427,(R Z5789 u107 107),Z1427,Z1427⟩,⟨Z2652,(R (R Z6936 u28 28) u80 80),Z2652,Z2652⟩,Z3837⟩,⟨⟨(R Z515 u12 12),(R Z5475 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1759 u102 102),Z6018,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u121 Z2962 121),Z7379,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4379 u38 38) u93 93) u102 102)⟩,⟨⟨(R Z780 u12 12),(R (R Z5571 u93 93) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u121 Z2126 121),(R Z6348 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3351,(R Z4971 u93 93)⟩,⟨⟨Z1113,(R Z5686 u127 127),Z1113,Z1113⟩,⟨Z2346,Z6715,Z2346,Z2346⟩,Z3595,Z5256⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5401 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1557,Z5821,Z1557,Z1557⟩,⟨(R u52 (R u20 Z2686 20) 52),Z6981,(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩,Z3878⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5498 u127 127),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1820,Z6114,Z1820,Z1820⟩,⟨(R u57 Z3031 57),(R Z7588 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4523 u38 38) u102 102)⟩,⟨⟨(R u20 Z877 20),(R (R Z5602 u38 38) u102 102),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z2186,Z6440,Z2186,Z2186⟩,Z3415,(R (R Z5005 u38 38) u102 102)⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),(R (R (R Z5718 u38 38) u102 102) u107 107),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2401,Z6807,Z2401,Z2401⟩,Z3637,(R (R Z5281 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z5429 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1637,(R Z5856 u127 127),Z1637,Z1637⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7058 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R Z4119 u127 127)⟩,⟨⟨Z652,(R Z5519 u93 93),Z652,Z652⟩,⟨(R u104 Z1855 104),Z6190,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7646 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4651⟩,⟨⟨(R u20 Z971 20),Z5633,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2253,Z6512,Z2253,Z2253⟩,Z3471,Z5034⟩,⟨⟨(R u121 Z1276 121),(R (R Z5738 u38 38) u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2467,Z6878,Z2467,Z2467⟩,Z3713,(R (R Z5328 u90 90) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5339 u90 90) u93 93) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5745 u38 38) u102 102),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u104 Z2485 104),Z6887,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3725⟩,⟨⟨Z387,(R Z5434 u107 107),Z387,Z387⟩,⟨(R (R Z1657 u80 80) u128 128),Z5890,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2842,(R Z7069 u80 80),Z2842,Z2842⟩,(R (R Z4211 u38 38) u102 102)⟩,⟨⟨(R Z676 u30 30),(R Z5530 u93 93),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1885,Z6212,Z1885,Z1885⟩,⟨(R u62 Z3188 62),(R Z7688 u28 28),(R u62 Z3188 62),(R u62 Z3188 62)⟩,Z4687⟩,⟨⟨(R u52 (R u20 Z980 20) 52),(R Z5642 u127 127),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R Z2267 u12 12),Z6532,(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3505,(R Z5043 u117 117)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R (R Z5364 u38 38) u90 90) u102 102) u107 107),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1375,Z5768,Z1375,Z1375⟩,⟨Z2596,Z6919,Z2596,Z2596⟩,Z3783⟩,⟨⟨Z460,(R (R Z5458 u38 38) u102 102),Z460,Z460⟩,⟨Z1712,Z5984,Z1712,Z1712⟩,⟨(R u121 Z2950 121),Z7277,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4311 u90 90) u127 127)⟩,⟨⟨(R u7 Z710 7),(R (R Z5551 u93 93) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u7 Z1997 7),(R Z6294 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3233 u64 64),Z7784,(R Z3233 u64 64),(R Z3233 u64 64)⟩,Z4953⟩,⟨⟨Z1089,Z5665,Z1089,Z1089⟩,⟨Z2310,Z6614,Z2310,Z2310⟩,Z3568,Z5217⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5384 u90 90) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1461,(R Z5797 u107 107),Z1461,Z1461⟩,⟨(R Z2662 u116 116),Z6960,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3860⟩,⟨⟨(R u76 Z575 76),Z5482,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1773,(R Z6044 u80 80),Z1773,Z1773⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7490,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2154,Z6374,Z2154,Z2154⟩,Z3372,Z4981⟩,⟨⟨Z1123,(R Z5703 u117 117),Z1123,Z1123⟩,⟨(R u62 Z2358 62),(R Z6733 u80 80),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3613,(R (R Z5261 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R (R Z5414 u90 90) u117 117) u127 127),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1574 u23 23),(R Z5833 u117 117),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2735,Z7008,Z2735,Z2735⟩,Z3883⟩,⟨⟨Z609,(R (R Z5505 u117 117) u127 127),Z609,Z609⟩,⟨(R u52 Z1828 52),Z6136,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u121 Z3048 121),(R Z7594 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4547 u38 38) u102 102)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5610,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2198,Z6468,Z2198,Z2198⟩,Z3428,(R Z5012 u107 107)⟩,⟨⟨Z1182,(R (R Z5725 u38 38) u102 102),Z1182,Z1182⟩,⟨Z2425,Z6830,Z2425,Z2425⟩,Z3647,Z5292⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5343 u90 90) u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1358,(R (R (R Z5752 u38 38) u102 102) u127 127),Z1358,Z1358⟩,⟨(R u57 Z2512 57),(R Z6891 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3735⟩,⟨⟨(R u65 Z415 65),Z5438,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u1 Z1666 1),Z5930,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z7075 u80 80),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,Z4229⟩,⟨⟨Z684,(R (R (R Z5534 u38 38) u93 93) u102 102),Z684,Z684⟩,⟨(R Z1895 u38 38),(R Z6236 u80 80),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u126 Z3198 126),Z7719,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4923 u93 93)⟩,⟨⟨(R u52 (R u20 Z989 20) 52),(R (R Z5649 u117 117) u127 127),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨(R u76 Z2283 76),(R Z6542 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3524,(R Z5050 u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5368 u38 38) u90 90) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1384,Z5774,Z1384,Z1384⟩,⟨(R Z2612 u116 116),Z6924,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3809⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5463 u38 38) u102 102) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1736,Z5996,Z1736,Z1736⟩,⟨(R u121 Z2955 121),(R (R Z7297 u28 28) u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4335 u107 107)⟩,⟨⟨(R u7 Z719 7),(R Z5560 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u57 Z2086 57),(R Z6308 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3324,Z4959⟩,⟨⟨(R Z1098 u30 30),Z5670,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2319,Z6652,Z2319,Z2319⟩,Z3574,(R Z5229 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5390 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1472 u30 30),(R (R Z5803 u107 107) u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u52 Z2669 52),Z6968,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3866⟩,⟨⟨(R u76 Z582 76),Z5488,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1791,Z6068,Z1791,Z1791⟩,⟨Z3018,(R Z7522 u28 28),Z3018,Z3018⟩,(R Z4435 u107 107)⟩,⟨⟨(R u65 Z847 65),(R Z5594 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2162,Z6408,Z2162,Z2162⟩,Z3382,(R Z4990 u127 127)⟩,⟨⟨Z1127,(R (R Z5709 u38 38) u102 102),Z1127,Z1127⟩,⟨(R u126 Z2377 126),(R Z6764 u80 80),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3617,(R (R Z5266 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z5421 u93 93),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5841,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2744,Z7021,Z2744,Z2744⟩,(R Z4059 u90 90)⟩,⟨⟨Z625,(R Z5511 u93 93),Z625,Z625⟩,⟨(R u52 Z1838 52),Z6168,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7604,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R Z4587 u127 127)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5619 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2242,Z6492,Z2242,Z2242⟩,Z3447,(R Z5022 u107 107)⟩,⟨⟨(R u120 (R u87 Z1212 87) 120),(R (R Z5730 u38 38) u102 102),(R u120 (R u87 Z1212 87) 120),(R u120 (R u87 Z1212 87) 120)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z6852,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,Z3663,(R (R Z5309 u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5352 u38 38) u90 90) u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1364 u28 28),(R Z5756 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2542 121),Z6895,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3754⟩,⟨⟨(R u65 Z424 65),Z5444,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1694 65),Z5960,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2940 57),(R Z7173 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4259 u90 90) u93 93)⟩,⟨⟨Z696,(R (R (R (R Z5538 u38 38) u93 93) u102 102) u117 117),Z696,Z696⟩,⟨(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),Z6252,(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117)⟩,⟨(R u126 Z3206 126),(R Z7734 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4937 u90 90)⟩,⟨⟨(R Z1046 u23 23),(R (R Z5655 u38 38) u102 102),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u76 Z2287 76),Z6572,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3531,(R Z5193 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5373 u90 90) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1391,(R Z5782 u127 127),Z1391,Z1391⟩,⟨(R u52 Z2620 52),Z6931,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3830⟩,⟨⟨(R Z491 u90 90),Z5467,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1753,Z6008,Z1753,Z1753⟩,⟨(R u121 Z2959 121),(R Z7322 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4367 u127 127)⟩,⟨⟨(R u7 Z725 7),(R (R Z5565 u93 93) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u121 Z2115 121),(R Z6328 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3337,(R Z4966 u93 93)⟩,⟨⟨Z1103,(R Z5675 u107 107),Z1103,Z1103⟩,⟨Z2339,Z6692,Z2339,Z2339⟩,Z3591,Z5245⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z5395 u90 90),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R (R Z5813 u107 107) u117 117) u127 127),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u52 (R u20 Z2676 20) 52),Z6976,(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩,Z3875⟩,⟨⟨(R u76 Z592 76),(R Z5493 u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),Z6104,(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,⟨(R u57 Z3022 57),Z7579,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4455 u117 117)⟩,⟨⟨Z864,(R (R (R Z5599 u38 38) u102 102) u107 107),Z864,Z864⟩,⟨Z2180,Z6422,Z2180,Z2180⟩,Z3388,(R Z5001 u127 127)⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),(R (R (R Z5713 u38 38) u102 102) u117 117),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u126 Z2390 126),Z6793,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3632,Z5275⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z5425 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5848 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2781 62),Z7035,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z4095⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),(R Z5515 u93 93),(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨(R u104 Z1849 104),Z6180,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7619,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,(R (R Z4619 u107 107) u127 127)⟩,⟨⟨Z958,Z5630,Z958,Z958⟩,⟨Z2247,Z6502,Z2247,Z2247⟩,Z3458,Z5030⟩,⟨⟨(R u57 Z1242 57),(R (R (R Z5734 u38 38) u102 102) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2455,Z6865,Z2455,Z2455⟩,Z3707,(R Z5319 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5359 u90 90) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1369,Z5762,Z1369,Z1369⟩,⟨Z2566,Z6905,Z2566,Z2566⟩,Z3762⟩,⟨⟨(R u65 Z431 65),(R Z5453 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1701 65),(R Z5970 u80 80),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2946 57),Z7220,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4275 u90 90)⟩,⟨⟨(R Z702 u80 80),(R Z5544 u93 93),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u7 Z1992 7),Z6272,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7753 u28 28),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩,(R (R Z4948 u90 90) u117 117)⟩,⟨⟨Z1076,(R (R (R Z5659 u38 38) u102 102) u117 117),Z1076,Z1076⟩,⟨Z2297,Z6588,Z2297,Z2297⟩,Z3550,(R Z5201 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5380 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u76 Z1430 76),(R Z5790 u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2657,(R Z6937 u80 80),Z2657,Z2657⟩,Z3840⟩,⟨⟨Z519,(R (R Z5477 u107 107) u117 117),Z519,Z519⟩,⟨(R Z1760 u102 102),Z6020,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u121 Z2964 121),(R Z7412 u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4383 u93 93)⟩,⟨⟨(R Z781 u12 12),(R (R Z5576 u93 93) u127 127),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u121 Z2128 121),Z6350,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3352,(R Z4972 u93 93)⟩,⟨⟨Z1114,Z5688,Z1114,Z1114⟩,⟨Z2347,(R Z6716 u80 80),Z2347,Z2347⟩,Z3596,(R Z5257 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5403 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1560,(R Z5824 u117 117),Z1560,Z1560⟩,⟨Z2722,(R Z6995 u28 28),Z2722,Z2722⟩,Z3879⟩,⟨⟨(R u76 Z596 76),(R Z5499 u117 117),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u52 Z1821 52),Z6116,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u57 Z3032 57),(R Z7589 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4531 u38 38) u102 102)⟩,⟨⟨(R u20 Z879 20),(R (R Z5603 u38 38) u102 102),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z2187,Z6446,Z2187,Z2187⟩,Z3417,(R (R Z5006 u38 38) u102 102)⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),(R (R (R Z5720 u38 38) u102 102) u107 107),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2402,(R Z6808 u28 28),Z2402,Z2402⟩,Z3641,(R Z5283 u107 107)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z5430 u93 93) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1643,(R (R Z5859 u117 117) u127 127),Z1643,Z1643⟩,⟨(R u126 Z2816 126),Z7059,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4191 u90 90)⟩,⟨⟨Z653,(R (R Z5520 u93 93) u127 127),Z653,Z653⟩,⟨(R u104 Z1857 104),Z6192,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7648 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4659 u117 117)⟩,⟨⟨(R u20 Z973 20),(R Z5634 u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2254,Z6518,Z2254,Z2254⟩,Z3472,(R Z5035 u127 127)⟩,⟨⟨(R u121 Z1277 121),(R (R (R Z5739 u38 38) u102 102) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2475 u40 40) u64 64),Z6880,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3715,(R (R (R (R Z5329 u38 38) u90 90) u93 93) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5340 u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1341,(R (R (R Z5746 u38 38) u102 102) u127 127),Z1341,Z1341⟩,⟨(R u104 Z2491 104),Z6888,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3727⟩,⟨⟨(R u1 Z389 1),Z5435,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5894 u80 80),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R (R Z2848 u23 23) u56 56),(R (R Z7072 u28 28) u80 80),(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩,Z4215⟩,⟨⟨(R Z677 u30 30),(R (R Z5531 u93 93) u127 127),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1888,Z6220,Z1888,Z1888⟩,⟨(R u62 Z3191 62),(R Z7691 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R Z4691 u127 127)⟩,⟨⟨(R u20 Z982 20),(R Z5643 u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2280,(R Z6533 u28 28),Z2280,Z2280⟩,Z3517,(R Z5046 u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5365 u38 38) u90 90) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1377,Z5769,Z1377,Z1377⟩,⟨(R Z2607 u116 116),Z6920,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3801⟩,⟨⟨(R Z461 u12 12),(R (R Z5459 u38 38) u102 102),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1726,Z5988,Z1726,Z1726⟩,⟨(R u121 Z2951 121),Z7289,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4315 u93 93)⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5555 u93 93) u107 107) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z6296 u80 80),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R Z3234 u64 64),Z7791,(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R (R Z4955 u38 38) u102 102)⟩,⟨⟨Z1092,Z5666,Z1092,Z1092⟩,⟨Z2313,Z6632,Z2313,Z2313⟩,Z3569,(R Z5218 u117 117)⟩⟩,⟨⟨⟨Z87,(R (R (R Z5386 u90 90) u107 107) u117 117),Z87,Z87⟩,⟨(R Z1469 u30 30),(R (R Z5798 u107 107) u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2663 u116 116),(R Z6961 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3861⟩,⟨⟨(R u76 Z576 76),Z5483,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1782,Z6046,Z1782,Z1782⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7491 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4415 u93 93)⟩,⟨⟨(R u65 Z840 65),(R (R Z5586 u93 93) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2157,Z6386,Z2157,Z2157⟩,Z3373,Z4983⟩,⟨⟨Z1124,(R (R Z5704 u117 117) u127 127),Z1124,Z1124⟩,⟨(R u62 Z2360 62),Z6735,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3614,(R (R Z5262 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z5417 u90 90) u127 127),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R Z1577 u23 23),(R (R Z5834 u117 117) u127 127),(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨Z2740,Z7016,Z2740,Z2740⟩,Z3885⟩,⟨⟨Z620,(R Z5508 u127 127),Z620,Z620⟩,⟨(R u52 Z1832 52),Z6148,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u121 Z3059 121),(R Z7596 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R (R Z4551 u38 38) u102 102) u127 127)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5613 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2207,Z6472,Z2207,Z2207⟩,Z3443,Z5014⟩,⟨⟨(R u20 Z1193 20),(R (R Z5726 u38 38) u102 102),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2427,Z6832,Z2427,Z2427⟩,Z3649,Z5296⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5347 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1359,(R Z5753 u107 107),Z1359,Z1359⟩,⟨(R u57 Z2518 57),Z6892,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3737⟩,⟨⟨(R u65 Z418 65),(R Z5439 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u1 Z1672 1),Z5942,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z7096,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,Z4231⟩,⟨⟨Z686,(R (R (R Z5535 u38 38) u93 93) u102 102),Z686,Z686⟩,⟨Z1897,Z6240,Z1897,Z1897⟩,⟨(R u126 Z3199 126),Z7727,(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4931⟩,⟨⟨Z1023,(R Z5652 u127 127),Z1023,Z1023⟩,⟨(R u76 Z2284 76),(R Z6548 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3527,(R Z5052 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z5369 u38 38) u90 90) u102 102) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1387,(R Z5775 u117 117),Z1387,Z1387⟩,⟨Z2613,Z6925,Z2613,Z2613⟩,Z3823⟩,⟨⟨Z473,(R Z5464 u107 107),Z473,Z473⟩,⟨Z1741,Z5998,Z1741,Z1741⟩,⟨(R u121 Z2956 121),(R Z7298 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4343⟩,⟨⟨(R u7 Z720 7),(R Z5561 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u57 Z2089 57),(R Z6316 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3326,(R Z4962 u117 117)⟩,⟨⟨(R Z1100 u30 30),(R Z5671 u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2320,Z6660,Z2320,Z2320⟩,Z3575,(R Z5230 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5391 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u126 Z1541 126),(R (R Z5806 u107 107) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u52 (R u20 Z2670 20) 52),(R Z6972 u28 28),(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩,Z3868⟩,⟨⟨(R u76 Z586 76),Z5489,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),Z6080,(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨(R u57 Z3019 57),(R Z7530 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4443⟩,⟨⟨(R u65 Z854 65),Z5596,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2164,(R Z6410 u28 28),Z2164,Z2164⟩,Z3384,(R (R Z4991 u38 38) u102 102)⟩,⟨⟨Z1128,(R (R Z5710 u38 38) u102 102),Z1128,Z1128⟩,⟨(R u126 Z2380 126),Z6775,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3618,(R (R (R Z5267 u38 38) u102 102) u127 127)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5422 u93 93) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1606,(R Z5842 u127 127),Z1606,Z1606⟩,⟨Z2745,Z7023,Z2745,Z2745⟩,(R Z4067 u93 93)⟩,⟨⟨Z632,(R (R Z5512 u93 93) u107 107),Z632,Z632⟩,⟨(R u104 Z1845 104),Z6172,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7614,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R Z4595 u107 107)⟩,⟨⟨Z917,(R (R Z5624 u107 107) u127 127),Z917,Z917⟩,⟨Z2243,(R Z6494 u28 28),Z2243,Z2243⟩,Z3451,(R (R Z5025 u107 107) u117 117)⟩,⟨⟨(R u120 (R u87 Z1217 87) 120),(R (R (R Z5731 u38 38) u102 102) u127 127),(R u120 (R u87 Z1217 87) 120),(R u120 (R u87 Z1217 87) 120)⟩,⟨(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),Z6853,(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127)⟩,Z3665,(R Z5312 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5353 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1365 u28 28),(R Z5759 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2547 121),Z6897,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3756⟩,⟨⟨(R u65 Z427 65),Z5447,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1695 65),Z5962,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2941 57),Z7179,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4263 u90 90)⟩,⟨⟨(R Z699 u80 80),(R (R (R Z5540 u38 38) u93 93) u102 102),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),(R Z6256 u28 28),(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,⟨(R u126 Z3207 126),(R Z7735 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R (R Z4943 u90 90) u107 107)⟩,⟨⟨(R Z1047 u23 23),(R (R Z5656 u38 38) u102 102),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u76 Z2288 76),Z6576,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3533,(R Z5196 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5374 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1393,(R (R Z5785 u117 117) u127 127),Z1393,Z1393⟩,⟨(R u52 Z2623 52),(R Z6932 u80 80),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3833⟩,⟨⟨Z493,(R Z5469 u117 117),Z493,Z493⟩,⟨Z1754,Z6014,Z1754,Z1754⟩,⟨(R u121 Z2960 121),(R Z7356 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4371 u93 93)⟩,⟨⟨Z774,(R (R Z5568 u93 93) u117 117),Z774,Z774⟩,⟨(R u121 Z2117 121),(R Z6336 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3339,(R (R (R Z4968 u38 38) u93 93) u102 102)⟩,⟨⟨Z1108,(R Z5678 u107 107),Z1108,Z1108⟩,⟨Z2342,Z6708,Z2342,Z2342⟩,Z3593,(R (R Z5247 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5396 u90 90) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1553,(R (R Z5816 u107 107) u127 127),Z1553,Z1553⟩,⟨(R u52 (R u20 Z2681 20) 52),Z6978,(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩,Z3876⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z5494,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),Z6108,(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R u57 Z3029 57),Z7581,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4467 u127 127)⟩,⟨⟨(R u20 Z866 20),(R (R Z5600 u38 38) u102 102),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z2183,Z6424,Z2183,Z2183⟩,Z3390,(R (R Z5002 u38 38) u102 102)⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),(R (R Z5715 u38 38) u102 102),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u126 Z2393 126),Z6795,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3633,(R Z5277 u107 107)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u23 23),(R Z5426 u93 93),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5849 u117 117) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2790 62),Z7054,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z4099⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z5516 u93 93),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R u104 Z1851 104),Z6184,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z3124,Z7631,Z3124,Z3124⟩,Z4623⟩,⟨⟨(R u87 Z961 87),(R Z5631 u127 127),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2248,Z6506,Z2248,Z2248⟩,Z3469,Z5031⟩,⟨⟨(R u57 Z1245 57),(R (R Z5736 u38 38) u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2458,Z6868,Z2458,Z2458⟩,Z3708,(R Z5321 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5361 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1370,Z5763,Z1370,Z1370⟩,⟨(R u52 Z2572 52),Z6911,(R u52 Z2572 52),(R u52 Z2572 52)⟩,Z3763⟩,⟨⟨Z436,(R (R Z5454 u38 38) u102 102),Z436,Z436⟩,⟨(R u65 Z1703 65),(R Z5972 u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2947 57),Z7258,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4279 u90 90) u107 107)⟩,⟨⟨Z703,(R (R Z5547 u93 93) u117 117),Z703,Z703⟩,⟨(R u7 Z1993 7),Z6280,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3229,Z7778,Z3229,Z3229⟩,(R Z4950 u90 90)⟩,⟨⟨Z1077,(R (R Z5661 u38 38) u102 102),Z1077,Z1077⟩,⟨Z2299,Z6592,Z2299,Z2299⟩,Z3563,(R Z5206 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5381 u90 90) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u76 Z1439 76),(R Z5791 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2658,(R Z6938 u80 80),Z2658,Z2658⟩,Z3854⟩,⟨⟨(R u76 Z522 76),(R Z5479 u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1762,Z6028,Z1762,Z1762⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7413 u28 28) u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4387 u93 93) u107 107)⟩,⟨⟨(R Z783 u12 12),(R (R Z5577 u93 93) u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z2131 u107 107),Z6352,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3353,(R (R Z4975 u93 93) u117 117)⟩,⟨⟨Z1118,Z5691,Z1118,Z1118⟩,⟨Z2348,Z6718,Z2348,Z2348⟩,Z3609,(R (R Z5258 u38 38) u102 102)⟩⟩,⟨⟨⟨Z268,(R Z5406 u90 90),Z268,Z268⟩,⟨Z1563,(R Z5828 u117 117),Z1563,Z1563⟩,⟨Z2723,(R Z6997 u28 28),Z2723,Z2723⟩,Z3880⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z5501,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1822,Z6120,Z1822,Z1822⟩,⟨(R u57 Z3033 57),(R Z7590 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4535 u38 38) u102 102)⟩,⟨⟨Z882,(R (R (R Z5604 u38 38) u102 102) u117 117),Z882,Z882⟩,⟨Z2188,Z6448,Z2188,Z2188⟩,Z3422,(R (R Z5007 u38 38) u102 102)⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),(R (R (R (R Z5721 u38 38) u102 102) u107 107) u117 117),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2404,Z6809,Z2404,Z2404⟩,Z3642,(R (R Z5284 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5431,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1654 u128 128),(R (R Z5865 u117 117) u127 127),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2825,Z7060,Z2825,Z2825⟩,Z4195⟩,⟨⟨Z654,(R (R (R Z5521 u38 38) u93 93) u102 102),Z654,Z654⟩,⟨(R u104 Z1862 104),(R Z6196 u28 28),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7649 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,Z4667⟩,⟨⟨(R u52 (R u20 Z974 20) 52),Z5636,(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z2256,Z6520,Z2256,Z2256⟩,Z3500,Z5040⟩,⟨⟨(R (R Z1310 u28 28) u30 30),(R (R Z5741 u38 38) u102 102),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2477 u64 64),Z6884,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3716,(R (R (R Z5331 u90 90) u93 93) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z5341 u38 38) u90 90) u102 102),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1352,(R (R (R Z5748 u38 38) u102 102) u117 117),Z1352,Z1352⟩,⟨(R (R Z2503 u80 80) u128 128),Z6889,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3729⟩,⟨⟨(R u1 Z392 1),Z5436,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1659,Z5906,Z1659,Z1659⟩,⟨(R (R Z2850 u23 23) u56 56),(R Z7073 u80 80),(R (R Z2850 u23 23) u56 56),(R (R Z2850 u23 23) u56 56)⟩,(R Z4219 u107 107)⟩,⟨⟨(R Z678 u30 30),(R (R (R Z5532 u38 38) u93 93) u102 102),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R Z1893 u38 38),Z6224,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7693 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,(R Z4715 u117 117)⟩,⟨⟨(R u52 (R u20 Z983 20) 52),(R Z5646 u127 127),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨(R u76 Z2281 76),(R Z6536 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3519,(R Z5047 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5366 u38 38) u90 90) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1379,Z5772,Z1379,Z1379⟩,⟨(R Z2608 u116 116),(R Z6922 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3803⟩,⟨⟨(R Z462 u12 12),(R (R (R Z5460 u38 38) u102 102) u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1734 u38 38),(R Z5990 u28 28),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2953 121),(R Z7293 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4319⟩,⟨⟨(R u7 Z714 7),(R (R Z5557 u93 93) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u104 (R (R (R Z2078 u72 72) u102 102) u103 103) 104),(R Z6300 u80 80),(R u104 (R (R (R Z2078 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2078 u72 72) u102 102) u103 103) 104)⟩,⟨Z3320,Z7799,Z3320,Z3320⟩,Z4956⟩,⟨⟨Z1095,Z5667,Z1095,Z1095⟩,⟨Z2316,Z6644,Z2316,Z2316⟩,Z3570,(R Z5221 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5388 u90 90) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1470 u30 30),(R Z5800 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2664 u116 116),Z6962,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3863⟩,⟨⟨(R u76 Z580 76),(R Z5484 u117 117),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1787,Z6052,Z1787,Z1787⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7494,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4419 u93 93) u127 127)⟩,⟨⟨(R u65 Z843 65),(R (R Z5587 u38 38) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2159,Z6400,Z2159,Z2159⟩,Z3375,Z4984⟩,⟨⟨Z1125,(R Z5707 u127 127),Z1125,Z1125⟩,⟨(R u62 Z2364 62),Z6737,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3615,(R (R Z5263 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R Z5419 u93 93),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R Z1579 u23 23),(R Z5837 u127 127),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2741,Z7018,Z2741,Z2741⟩,Z3886⟩,⟨⟨Z621,(R Z5509 u93 93),Z621,Z621⟩,⟨Z1833,Z6154,Z1833,Z1833⟩,⟨Z3071,Z7598,Z3071,Z3071⟩,(R Z4555 u107 107)⟩,⟨⟨(R Z913 u84 84),(R Z5616 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2210,Z6480,Z2210,Z2210⟩,Z3445,Z5019⟩,⟨⟨(R u20 Z1199 20),(R (R Z5727 u38 38) u102 102),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u107 107),(R Z6839 u28 28),(R (R (R Z2449 u79 79) u103 103) u107 107),(R (R (R Z2449 u79 79) u103 103) u107 107)⟩,Z3651,Z5301⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5348 u90 90) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1362 u28 28),(R Z5754 u107 107),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 Z2535 121),Z6893,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3739⟩,⟨⟨(R u65 Z421 65),Z5441,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1689 65),Z5956,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2935 57),(R Z7097 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4251 u127 127)⟩,⟨⟨Z687,(R (R (R Z5536 u38 38) u93 93) u102 102),Z687,Z687⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),Z6244,(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,⟨(R u126 Z3204 126),Z7729,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4933 u117 117)⟩,⟨⟨Z1032,(R (R Z5653 u38 38) u102 102),Z1032,Z1032⟩,⟨Z2285,(R Z6554 u28 28),Z2285,Z2285⟩,Z3528,(R (R Z5053 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5371 u38 38) u90 90) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1389,Z5777,Z1389,Z1389⟩,⟨(R u52 Z2614 52),Z6926,(R u52 Z2614 52),(R u52 Z2614 52)⟩,Z3824⟩,⟨⟨(R u76 Z479 76),Z5465,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1746,Z6002,Z1746,Z1746⟩,⟨(R u121 Z2957 121),(R Z7299 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4353 u117 117)⟩,⟨⟨(R u7 Z722 7),(R (R Z5562 u93 93) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u57 Z2095 57),(R Z6320 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3331,Z4964⟩,⟨⟨(R Z1101 u30 30),(R Z5673 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2334,Z6664,Z2334,Z2334⟩,Z3579,(R Z5233 u93 93)⟩⟩,⟨⟨⟨Z141,(R Z5392 u90 90),Z141,Z141⟩,⟨(R u126 Z1542 126),(R Z5809 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u52 Z2674 52),Z6973,(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3873⟩,⟨⟨(R u76 Z587 76),(R Z5490 u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1814 u67 67) u103 103),Z6092,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u57 Z3020 57),(R Z7568 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4447⟩,⟨⟨(R u65 Z856 65),(R Z5597 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2173,(R Z6412 u28 28),Z2173,Z2173⟩,Z3385,Z4997⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),(R (R Z5711 u38 38) u102 102),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R u126 Z2384 126),(R Z6780 u80 80),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3619,(R Z5268 u107 107)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z5423 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1614,Z5845,Z1614,Z1614⟩,⟨Z2772,Z7024,Z2772,Z2772⟩,Z4071⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R Z5513 u93 93),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨Z1846,(R Z6176 u80 80),Z1846,Z1846⟩,⟨(R Z3120 u128 128),Z7615,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4603 u107 107)⟩,⟨⟨(R u20 Z926 20),Z5626,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2244,(R Z6496 u28 28),Z2244,Z2244⟩,Z3454,(R Z5027 u107 107)⟩,⟨⟨(R u120 Z1223 120),(R (R Z5732 u38 38) u102 102),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),Z6856,(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127)⟩,Z3666,(R Z5317 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5354 u90 90) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1366 u28 28),(R (R Z5760 u107 107) u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 Z2548 121),Z6898,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3759⟩,⟨⟨(R u65 Z428 65),(R Z5450 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1698 65),Z5964,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2943 57),(R Z7193 u80 80),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4267 u90 90)⟩,⟨⟨(R Z700 u80 80),(R (R (R (R Z5541 u38 38) u93 93) u102 102) u127 127),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z6260,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u126 Z3208 126),(R Z7737 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4944 u90 90)⟩,⟨⟨(R Z1049 u23 23),(R (R Z5657 u38 38) u102 102),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R Z2289 u107 107),Z6577,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3534,(R (R (R Z5197 u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5375 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u76 Z1426 76),(R Z5788 u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2632,(R Z6933 u80 80),Z2632,Z2632⟩,Z3835⟩,⟨⟨(R Z514 u12 12),(R Z5472 u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1758,Z6016,Z1758,Z1758⟩,⟨(R u121 Z2961 121),Z7364,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4375 u93 93)⟩,⟨⟨(R Z779 u12 12),(R Z5570 u93 93),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u121 Z2119 121),(R Z6340 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3341,(R Z4969 u93 93)⟩,⟨⟨Z1112,Z5685,Z1112,Z1112⟩,⟨Z2344,Z6713,Z2344,Z2344⟩,Z3594,Z5253⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5397 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1554,Z5818,Z1554,Z1554⟩,⟨(R u52 (R u20 Z2682 20) 52),Z6979,(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩,Z3877⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5495 u117 117),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1818,(R Z6112 u80 80),Z1818,Z1818⟩,⟨(R u57 Z3030 57),Z7584,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4511 u127 127)⟩,⟨⟨(R u20 Z875 20),(R (R Z5601 u38 38) u102 102),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z2185,Z6428,Z2185,Z2185⟩,Z3413,(R (R (R Z5003 u38 38) u102 102) u107 107)⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),(R (R (R Z5716 u38 38) u102 102) u127 127),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R Z2396 u102 102),(R Z6796 u28 28),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3635,(R Z5278 u107 107)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5427 u93 93) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1634,(R Z5852 u127 127),Z1634,Z1634⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7055,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R Z4107 u117 117)⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R (R Z5517 u93 93) u117 117),(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨Z1853,Z6188,Z1853,Z1853⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7637,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4647 u127 127)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5632,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2250,Z6508,Z2250,Z2250⟩,Z3470,(R Z5032 u117 117)⟩,⟨⟨(R u57 Z1248 57),(R (R (R Z5737 u38 38) u102 102) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2461,Z6870,Z2461,Z2461⟩,Z3710,(R (R Z5323 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5362 u90 90) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1372,Z5766,Z1372,Z1372⟩,⟨(R u52 Z2576 52),Z6916,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3778⟩,⟨⟨Z440,(R (R Z5456 u38 38) u102 102),Z440,Z440⟩,⟨(R u65 Z1704 65),Z5974,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2948 57),Z7261,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4291 u90 90)⟩,⟨⟨(R Z704 u80 80),(R Z5549 u93 93),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u7 Z1995 7),Z6284,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3231,Z7779,Z3231,Z3231⟩,(R (R Z4951 u90 90) u127 127)⟩,⟨⟨Z1079,(R (R (R Z5662 u38 38) u102 102) u127 127),Z1079,Z1079⟩,⟨Z2304,Z6600,Z2304,Z2304⟩,Z3564,(R (R Z5211 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5382 u90 90) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5794 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2660 u116 116),(R Z6939 u80 80),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3858⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),(R (R Z5480 u107 107) u127 127),(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨(R Z1764 u102 102),Z6032,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7447 u28 28) u80 80),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4399 u93 93)⟩,⟨⟨Z811,(R (R Z5580 u93 93) u127 127),Z811,Z811⟩,⟨Z2136,Z6360,Z2136,Z2136⟩,Z3355,(R Z4977 u93 93)⟩,⟨⟨Z1119,Z5696,Z1119,Z1119⟩,⟨(R u62 Z2351 62),Z6720,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3610,(R (R (R Z5259 u38 38) u102 102) u107 107)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z5407 u90 90) u127 127),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1566,Z5830,Z1566,Z1566⟩,⟨Z2731,Z7002,Z2731,Z2731⟩,Z3881⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z5502 u127 127),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u52 Z1826 52),Z6126,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u57 Z3034 57),(R Z7591 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R (R Z4539 u38 38) u102 102) u117 117)⟩,⟨⟨Z897,(R (R Z5606 u38 38) u102 102),Z897,Z897⟩,⟨Z2194,Z6452,Z2194,Z2194⟩,Z3425,(R (R Z5010 u38 38) u102 102)⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),(R (R (R Z5723 u38 38) u102 102) u107 107),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2407,Z6811,Z2407,Z2407⟩,Z3644,Z5287⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z5432 u38 38) u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5871 u117 117) u127 127),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2836,Z7061,Z2836,Z2836⟩,(R Z4199 u93 93)⟩,⟨⟨Z657,(R Z5527 u93 93),Z657,Z657⟩,⟨(R Z1868 u116 116),Z6200,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7654,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4671 u127 127)⟩,⟨⟨(R u20 Z976 20),(R Z5637 u127 127),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2259,Z6522,Z2259,Z2259⟩,Z3501,(R Z5041 u127 127)⟩,⟨⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5742 u38 38) u102 102) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2480 u40 40) u64 64),Z6885,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3719,(R (R Z5335 u90 90) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20753 ok20753)
