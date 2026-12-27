import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s37640 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85770966990876) (lf 828752502127362080) (lf 90117)) (node (lf 6644097059) (lf 900825483422728232) (lf 6644097059) (lf 6644097059)) (node (lf 58829979607107) (lf 134700106678280) (lf 58829979607107) (lf 58829979607107)) (node (lf 974947) (lf 138004682096720) (lf 974947) (lf 974947))) (node (node (lf 1400971) (lf 12214919222) (lf 882806693175001126) (lf 1400971)) (node (lf 10994736874783047434250) (lf 8486403088396713525292) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 119311307415701) (lf 1130488178797658132) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007229) (lf 999890383049900040) (lf 2007229) (lf 2007229))) (node (node (lf 14161240211) (lf 125353386082390) (lf 122058139484240) (lf 14161240211)) (node (lf 12953460911) (lf 109963377180726) (lf 12953460911) (lf 12953460911)) (node (lf 14966964382) (lf 138003206062106) (lf 14966964382) (lf 14966964382)) (node (lf 3326247) (lf 8191048000041778364428) (lf 3326247) (lf 3326247))) (node (node (lf 18143888236557) (lf 8412580074508629049372) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115221553312) (lf 136354072559706) (lf 106115221553312) (lf 106115221553312)) (node (lf 1071984270166999206) (lf 1130534359494672422) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3375457) (lf 882786896194338836) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1204359) (lf 100064886702120) (lf 999900283084193824) (lf 1204359)) (node (lf 24741763391493) (lf 1117009263874179112) (lf 24741763391493) (lf 24741763391493)) (node (lf 14765605004) (lf 16443179016) (lf 14765605004) (lf 14765605004)) (node (lf 2056419) (lf 76971182751752) (lf 2056419) (lf 2056419))) (node (node (lf 385055) (lf 13422878792) (lf 118758396526630) (lf 385055)) (node (lf 26941055082509) (lf 9150620983040286703660) (lf 26941055082509) (lf 26941055082509)) (node (lf 136354006204616) (lf 1103492969312894996) (lf 136354006204616) (lf 136354006204616)) (node (lf 3178761) (lf 127555697704968) (lf 3178761) (lf 3178761))) (node (node (lf 117108525670533) (lf 981870486713860124) (lf 999917877686157380) (lf 117108525670533)) (node (lf 1387172460461703188) (lf 8486403093894271664182) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15369789635) (lf 1130514567882424352) (lf 15369789635) (lf 15369789635)) (node (lf 3391797) (lf 101164465651724) (lf 3391797) (lf 3391797))) (node (node (lf 88521223348365) (lf 1035913683047989276) (lf 88521223348365) (lf 88521223348365)) (node (lf 11953868501719538221060) (lf 981890277923536960) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 136904835916005) (lf 138000521019440) (lf 136904835916005) (lf 136904835916005)) (node (lf 3391851) (lf 720658409120333846) (lf 3391851) (lf 3391851)))) (node (node (node (lf 2483134469) (lf 819749693805658123) (lf 972868789983297572) (lf 2483134469)) (node (lf 30239724216359) (lf 864785690750517292) (lf 30239724216359) (lf 30239724216359)) (node (lf 16040845519) (lf 134706147213320) (lf 16040845519) (lf 16040845519)) (node (lf 991351) (lf 118757322309640) (lf 991351) (lf 991351))) (node (node (lf 1695903) (lf 15436144742) (lf 1071975469979385898) (lf 1695903)) (node (lf 846773498580123812) (lf 15301640244) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 9224371956933029675210) (lf 1103473178237517846) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293455) (lf 130849266335752) (lf 3293455) (lf 3293455))) (node (node (lf 14563860629) (lf 9150359765465805717532) (lf 1044957166320730192) (lf 14563860629)) (node (lf 828762948696850582) (lf 8634103147273783115830) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 107598382910851810972958756) (lf 134702523777060) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3162439) (lf 1071975467966119948) (lf 3162439) (lf 3162439))) (node (node (lf 2080595991) (lf 981879282806915112) (lf 2080595991) (lf 2080595991)) (node (lf 56629748359235) (lf 9150611991234194735176) (lf 56629748359235) (lf 56629748359235)) (node (lf 13355929156955920744490) (lf 138003608961118) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3252619) (lf 999881586957139990) (lf 3252619) (lf 3252619)))) (node (node (node (lf 581639) (lf 1105972) (lf 90165322760228) (lf 581639)) (node (lf 57727112241189) (lf 8633895976193365557292) (lf 57727112241189) (lf 57727112241189)) (node (lf 14295916739) (lf 1130496974353940492) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988264583272) (lf 118757993480200) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 11879587985) (lf 1053947874981527616) (lf 1071975470382039088) (lf 11879587985)) (node (lf 11879702699) (lf 1117002666804314164) (lf 11879702699) (lf 11879702699)) (node (lf 14832803997) (lf 1103512760656707606) (lf 14832803997) (lf 14832803997)) (node (lf 3293467) (lf 7453151215494289850380) (lf 3293467) (lf 3293467))) (node (node (lf 50029725442067) (lf 8486322014807327686684) (lf 50029725442067) (lf 50029725442067)) (node (lf 4362526751) (lf 128656283091016) (lf 4362526751) (lf 4362526751)) (node (lf 57731273252903) (lf 1130496976098770982) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342673) (lf 828753600833699860) (lf 3342673) (lf 3342673))) (node (node (lf 2214830097) (lf 900819985864507432) (lf 2214830097) (lf 2214830097)) (node (lf 44535120453641) (lf 1117012562409111638) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927759) (lf 134705744511046) (lf 7449927759) (lf 7449927759)) (node (lf 3539325) (lf 8191120065332397817882) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 155659) (lf 85765396856843) (lf 828753601639006240) (lf 155659)) (node (lf 15235063971) (lf 1035933474257109032) (lf 15235063971) (lf 15235063971)) (node (lf 14698537163) (lf 134700509380616) (lf 14698537163) (lf 14698537163)) (node (lf 811059) (lf 138004280311912) (lf 811059) (lf 811059))) (node (node (lf 9887580933094851559428) (lf 864791188308672523) (lf 118759605190694) (lf 9887580933094851559428)) (node (lf 783720904639398026) (lf 8412670155297269645356) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 9003002017000365523092) (lf 1130493676355878932) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 210014640652382) (lf 101166881308680) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 46731190509587) (lf 1035953267681312868) (lf 127557845844072) (lf 46731190509587)) (node (lf 12953460881) (lf 125356540198966) (lf 12953460881) (lf 12953460881)) (node (lf 193520355475536) (lf 1103472079396962336) (lf 193520355475536) (lf 193520355475536)) (node (lf 3195179) (lf 720652911562194956) (lf 3195179) (lf 3195179))) (node (node (lf 10478164982626875818004) (lf 8412616103305648078876) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 5033730115) (lf 128658296356966) (lf 5033730115) (lf 5033730115)) (node (lf 1908841) (lf 134701583482922) (lf 1908841) (lf 1908841)) (node (lf 3514795) (lf 118757188485140) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335435) (lf 109960223064104) (lf 87966299504672) (lf 1335435)) (node (lf 55528894275589) (lf 128649974693928) (lf 55528894275589) (lf 55528894275589)) (node (lf 5436465227) (lf 16442245128) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 101165002031112) (lf 1859763) (lf 1859763))) (node (node (lf 1187979) (lf 14227767307) (lf 1044953871946678310) (lf 1187979)) (node (lf 11068532857727317475340) (lf 900819985864507444) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 52232909905995) (lf 134704671129620) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293449) (lf 118760409694216) (lf 3293449) (lf 3293449))) (node (node (lf 47832447049751) (lf 1116978477548240924) (lf 122052099571782) (lf 47832447049751)) (node (lf 3691405351) (lf 8043735279319965663286) (lf 3691405351) (lf 3691405351)) (node (lf 15504007331) (lf 1103503965234642976) (lf 15504007331) (lf 15504007331)) (node (lf 3522869) (lf 882782498147827724) (lf 3522869) (lf 3522869))) (node (node (lf 121506572181645) (lf 8486484144393913319452) (lf 121506572181645) (lf 121506572181645)) (node (lf 15369543875) (lf 8412697187890150195264) (lf 15369543875) (lf 15369543875)) (node (lf 16712016101) (lf 134704671359024) (lf 16712016101) (lf 16712016101)) (node (lf 3195245) (lf 747680006884605974) (lf 3195245) (lf 3195245)))) (node (node (node (lf 4630814725) (lf 900814492534374444) (lf 828759099465662500) (lf 4630814725)) (node (lf 56628540203047) (lf 981879282806980652) (lf 56628540203047) (lf 56628540203047)) (node (lf 1513254010252492816) (lf 1130484879725854732) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 974951) (lf 84667764260872) (lf 974951) (lf 974951))) (node (node (lf 1140957193) (lf 15704342539) (lf 999900284157935664) (lf 1140957193)) (node (lf 846773498580074636) (lf 900825483422728244) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 9224371956382669815962) (lf 1130500273559961622) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227925) (lf 1044957166320730120) (lf 3227925) (lf 3227925))) (node (node (lf 12416458901) (lf 900805692213329948) (lf 8781695136252470034526) (lf 12416458901)) (node (lf 1107986675685179542) (lf 116561118134336) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 128108474425541) (lf 137999715713060) (lf 128108474425541) (lf 128108474425541)) (node (lf 3293511) (lf 828747003763834900) (lf 3293511) (lf 3293511))) (node (node (lf 6375596055) (lf 1116987273641295912) (lf 6375596055) (lf 6375596055)) (node (lf 56630687883331) (lf 1026937269984608340) (lf 56630687883331) (lf 56630687883331)) (node (lf 1126030764498763978) (lf 134703328395332) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3449251) (lf 999917874599149590) (lf 3449251) (lf 3449251)))) (node (node (node (lf 40134926016521) (lf 109960223064116) (lf 118758262308900) (lf 40134926016521)) (node (lf 26940786647049) (lf 11543429164) (lf 26940786647049) (lf 26940786647049)) (node (lf 981901281160872082) (lf 1130511268005314572) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 136904835801273) (lf 792723697592205320) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1812111379) (lf 981894678989979720) (lf 1044942878038360132) (lf 1812111379)) (node (lf 16040452267) (lf 1035944469373550644) (lf 16040452267) (lf 16040452267)) (node (lf 778331) (lf 1130493676758532122) (lf 778331) (lf 778331)) (node (lf 3178785) (lf 8559955859918876213260) (lf 3178785) (lf 3178785))) (node (node (lf 10404368998033136959498) (lf 109961632350236) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 450607) (lf 125358553464916) (lf 450607) (lf 450607)) (node (lf 65428391780391) (lf 134702523793446) (lf 65428391780391) (lf 65428391780391)) (node (lf 3473749) (lf 8191102047635353419796) (lf 3473749) (lf 3473749))) (node (node (lf 10805829789) (lf 1026920777309929512) (lf 10805829789) (lf 10805829789)) (node (lf 57729259970569) (lf 8634103167064992415834) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943823) (lf 134703731048522) (lf 16040943823) (lf 16040943823)) (node (lf 3441023) (lf 101165405175834) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 548883) (lf 900805696441352220) (lf 8560036935707285307424) (lf 548883)) (node (lf 12013887651) (lf 1026930672914726952) (lf 12013887651) (lf 12013887651)) (node (lf 15772377291) (lf 134701180551176) (lf 15772377291) (lf 15772377291)) (node (lf 2056437) (lf 1130534363252768862) (lf 2056437) (lf 2056437))) (node (node (lf 11611021453) (lf 100064618528822) (lf 882796791798988838) (lf 11611021453)) (node (lf 1053937981793255562) (lf 981879282807259180) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 65426780905495) (lf 1130496974890811412) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227907) (lf 999895880608120840) (lf 3227907) (lf 3227907))) (node (node (lf 46732801122309) (lf 1117021359509012586) (lf 1071984267011932264) (lf 46732801122309)) (node (lf 3557187619) (lf 7379562420672666271798) (lf 3557187619) (lf 3557187619)) (node (lf 1859683) (lf 1103475377931894816) (lf 1859683) (lf 1859683)) (node (lf 3326251) (lf 972867688861040652) (lf 3326251) (lf 3326251))) (node (node (lf 88521223397525) (lf 954848888681562140) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235326147) (lf 8486403099391829803072) (lf 15235326147) (lf 15235326147)) (node (lf 66527500755017) (lf 138000118448170) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424613) (lf 118757188567060) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1597603) (lf 116553870016523) (lf 909815091028377632) (lf 1597603)) (node (lf 94569074278532) (lf 1117012562409111592) (lf 94569074278532) (lf 94569074278532)) (node (lf 5302214727) (lf 16442327048) (lf 5302214727) (lf 5302214727)) (node (lf 991349) (lf 118757188075528) (lf 991349) (lf 991349))) (node (node (lf 1695889) (lf 704523) (lf 972874287944171562) (lf 1695889)) (node (lf 97318390292621) (lf 1026920777309929524) (lf 97318390292621) (lf 97318390292621)) (node (lf 12765570287955625000986) (lf 1130531059751780372) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3244301) (lf 5369282568) (lf 3244301) (lf 3244301))) (node (node (lf 84023517546408279781031942) (lf 7084324429206577840156) (lf 130856380121158) (lf 84023517546408279781031942)) (node (lf 11437512780695877238806) (lf 9150539923744552026166) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 57731139264581) (lf 1103512761327796256) (lf 57731139264581) (lf 57731139264581)) (node (lf 3309887) (lf 999876089399001100) (lf 3309887) (lf 3309887))) (node (node (lf 8117414157133615939724) (lf 9150638988642703196188) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13490495621) (lf 9150620994035402981440) (lf 13490495621) (lf 13490495621)) (node (lf 1117020816129425608) (lf 16443179078) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3285391) (lf 101165136658454) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074183301) (lf 1035922481355735084) (lf 882806693040783396) (lf 11074183301)) (node (lf 127005875298467) (lf 100067101294636) (lf 127005875298467) (lf 127005875298467)) (node (lf 5704933443) (lf 1130488178260787212) (lf 5704933443) (lf 5704933443)) (node (lf 7986798647) (lf 747685501624123400) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214731785) (lf 16644137080) (lf 96762392526896) (lf 2214731785)) (node (lf 401455) (lf 1026926274868150324) (lf 401455) (lf 401455)) (node (lf 6241869853) (lf 137998776188950) (lf 6241869853) (lf 6241869853)) (node (lf 3227927) (lf 5903624713299868942348) (lf 3227927) (lf 3227927))) (node (node (lf 101165808402580) (lf 1035913683047710748) (lf 101165808402580) (lf 101165808402580)) (node (lf 16711622839) (lf 126456722931776) (lf 16711622839) (lf 16711622839)) (node (lf 1099005867797004484) (lf 137999715794980) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3162443) (lf 828750302298767380) (lf 3162443) (lf 3162443))) (node (node (lf 14966595743) (lf 109955995041832) (lf 14966595743) (lf 14966595743)) (node (lf 98531217821732469624815622) (lf 8486484175180238897236) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315742821) (lf 1130534361507938372) (lf 7315742821) (lf 7315742821)) (node (lf 3187075) (lf 720660607472500762) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740205152082650513412) (lf 9060401204) (lf 1071975469576732708) (lf 9740205152082650513412)) (node (lf 10920688686960707141640) (lf 128654404042796) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 12544308438262509879316) (lf 137998105182220) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1121530463204868280) (lf 118758261948424) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 5570256915) (lf 1053952273028038728) (lf 14497022022) (lf 5570256915)) (node (lf 35737416605737) (lf 126450683002932) (lf 35737416605737) (lf 35737416605737)) (node (lf 778319) (lf 134702523695130) (lf 778319) (lf 778319)) (node (lf 3178789) (lf 8781325796003048243212) (lf 3178789) (lf 3178789))) (node (node (lf 120407194820755) (lf 125354795368476) (lf 120407194820755) (lf 120407194820755)) (node (lf 4362477601) (lf 14630469718) (lf 4362477601) (lf 4362477601)) (node (lf 108203214755541699262988326) (lf 137999849930790) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3408215) (lf 792714903646765076) (lf 3408215) (lf 3408215))) (node (node (lf 12953329821) (lf 13422362664) (lf 12953329821) (lf 12953329821)) (node (lf 128107668906181) (lf 8634112179761805312100) (lf 128107668906181) (lf 128107668906181)) (node (lf 131407411994831) (lf 1130534361910591562) (lf 131407411994831) (lf 131407411994831)) (node (lf 9060024331) (lf 882790194058133530) (lf 9060024331) (lf 9060024331))))) (node (node (node (node (lf 1138821) (lf 94567328481320) (lf 792721500716531744) (lf 1138821)) (node (lf 24741763391523) (lf 981901273039798312) (lf 24741763391523) (lf 24741763391523)) (node (lf 14832722061) (lf 134701583253512) (lf 14832722061) (lf 14832722061)) (node (lf 2056439) (lf 765688905285599240) (lf 2056439) (lf 2056439))) (node (node (lf 11611119757) (lf 12886007872) (lf 118758396444710) (lf 11611119757)) (node (lf 59926672416811) (lf 8634058105779951190060) (lf 59926672416811) (lf 59926672416811)) (node (lf 12618104422856248573974) (lf 1103489670777962516) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3318163) (lf 111063023042568) (lf 3318163) (lf 3318163))) (node (node (lf 117108525670547) (lf 10469310492) (lf 1044942872669372484) (lf 117108525670547)) (node (lf 12282388627) (lf 7822320307239519846454) (lf 12282388627) (lf 12282388627)) (node (lf 7181492323) (lf 1103489671583268896) (lf 7181492323) (lf 7181492323)) (node (lf 3244337) (lf 972870987395973132) (lf 3244337) (lf 3244337))) (node (node (lf 103914386186389) (lf 8634031075386093895708) (lf 103914386186389) (lf 103914386186389)) (node (lf 55530236715075) (lf 8412670166292385923136) (lf 55530236715075) (lf 55530236715075)) (node (lf 66527500738601) (lf 1103509463463952426) (lf 66527500738601) (lf 66527500738601)) (node (lf 3359079) (lf 8560289130689348747284) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1409359877) (lf 136348502523944) (lf 1071975469308297248) (lf 1409359877)) (node (lf 125355869642884) (lf 1117019159478976552) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449731143) (lf 134705073340424) (lf 7449731143) (lf 7449731143)) (node (lf 2040053) (lf 101165136265224) (lf 2040053) (lf 2040053))) (node (node (lf 1302663) (lf 14630871130) (lf 1071957877793341482) (lf 1302663)) (node (lf 103915728511141) (lf 13422362676) (lf 103915728511141) (lf 103915728511141)) (node (lf 122610245066955) (lf 1103469879702585366) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162383) (lf 111056043720712) (lf 3162383) (lf 3162383))) (node (node (lf 100615985488019) (lf 8043555121041219354652) (lf 1044953874362597450) (lf 100615985488019)) (node (lf 135802102669479) (lf 8412697182392592056374) (lf 135802102669479) (lf 135802102669479)) (node (lf 57731139018789) (lf 1103475378200330276) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522881) (lf 999876089399083020) (lf 3522881) (lf 3522881))) (node (node (lf 2214846491) (lf 864785690750451752) (lf 2214846491) (lf 2214846491)) (node (lf 15369543813) (lf 8634031099575349706824) (lf 15369543813) (lf 15369543813)) (node (lf 61030076604459) (lf 16443179088) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359091) (lf 1071957876451164182) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1105927) (lf 100059182432263) (lf 999900283352629284) (lf 1105927)) (node (lf 1035927981531652230) (lf 819749695953223724) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5839151123) (lf 1130493675819008012) (lf 5839151123) (lf 5839151123)) (node (lf 16577781943) (lf 882793492458504200) (lf 16577781943) (lf 16577781943))) (node (node (lf 5436088337) (lf 105562176667712) (lf 118759067615280) (lf 5436088337)) (node (lf 7449468971) (lf 109956934729780) (lf 7449468971) (lf 7449468971)) (node (lf 14832853205) (lf 134704671146006) (lf 14832853205) (lf 14832853205)) (node (lf 3162395) (lf 6493920523659648335884) (lf 3162395) (lf 3162395))) (node (node (lf 118759605141654) (lf 7822239228152575868956) (lf 118759605141654) (lf 118759605141654)) (node (lf 12953559197) (lf 13422477384) (lf 12953559197) (lf 12953559197)) (node (lf 1892455) (lf 1103509463061299236) (lf 1892455) (lf 1892455)) (node (lf 3342667) (lf 828752501322055700) (lf 3342667) (lf 3342667))) (node (node (lf 999887088878043286) (lf 125351036878888) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 44535120453701) (lf 9150611997831264501844) (lf 44535120453701) (lf 44535120453701)) (node (lf 1957999) (lf 14496473158) (lf 1957999) (lf 1957999)) (node (lf 3416479) (lf 747682205236772890) (lf 3416479) (lf 3416479)))) (node (node (node (lf 352267) (lf 125353386082356) (lf 828759099599880230) (lf 352267)) (node (lf 1400875) (lf 864785692227010604) (lf 1400875) (lf 1400875)) (node (lf 119311307530437) (lf 1103509461450686476) (lf 119311307530437) (lf 119311307530437)) (node (lf 208914994790492) (lf 101166210138120) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 14161191059) (lf 1026937272333533268) (lf 111063023091786) (lf 14161191059)) (node (lf 11215908654132681342992) (lf 1117012562409111604) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14967062734) (lf 137999044624410) (lf 14967062734) (lf 14967062734)) (node (lf 3211559) (lf 693631313126834188) (lf 3211559) (lf 3211559))) (node (node (lf 981870491076804746) (lf 7379562406379015110684) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 106115288670369) (lf 16643981398) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143526567) (lf 134704671277094) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391835) (lf 101165002522644) (lf 3391835) (lf 3391835))) (node (node (lf 2617548835) (lf 15301640232) (lf 2617548835) (lf 2617548835)) (node (lf 15571026121) (lf 138001863581764) (lf 15571026121) (lf 15571026121)) (node (lf 15973810352) (lf 138003608223824) (lf 15973810352) (lf 15973810352)) (node (lf 109960223064075) (lf 999883785980395546) (lf 109960223064075) (lf 109960223064075)))))) (node (node (node (node (node (lf 155653) (lf 774704900767711239) (lf 738678304516898848) (lf 155653)) (node (lf 11208532131) (lf 954868679756480552) (lf 11208532131) (lf 11208532131)) (node (lf 12175256455500754599946) (lf 137998641561608) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 974931) (lf 122060287156318) (lf 974931) (lf 974931))) (node (node (lf 1663115) (lf 12214255627) (lf 101166210400294) (lf 1663115)) (node (lf 96218878664867) (lf 8633977040986658373676) (lf 96218878664867) (lf 96218878664867)) (node (lf 9003002018649834406084) (lf 1103469879568367636) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1810621) (lf 1044926379994693640) (lf 1810621) (lf 1810621))) (node (node (lf 7748434236364146507923) (lf 126452897726550) (lf 127555697705040) (lf 7748434236364146507923)) (node (lf 106114751766673) (lf 116560447045686) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610177917086) (lf 1130525562596212762) (lf 122610177917086) (lf 122610177917086)) (node (lf 3457321) (lf 8781343810401557757964) (lf 3457321) (lf 3457321))) (node (node (lf 15944730714125) (lf 8486367050803601473564) (lf 15944730714125) (lf 15944730714125)) (node (lf 869298094524989600) (lf 126459138850916) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1108013067185963174) (lf 1130500274902138922) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3408225) (lf 8191237155624174780436) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1335431) (lf 1105960) (lf 1071957877122252832) (lf 1335431)) (node (lf 55528357437477) (lf 119852807929896) (lf 55528357437477) (lf 55528357437477)) (node (lf 120959836651660) (lf 16845832200) (lf 120959836651660) (lf 120959836651660)) (node (lf 2056403) (lf 118756651139080) (lf 2056403) (lf 2056403))) (node (node (lf 647199) (lf 13422362635) (lf 999890383050244134) (lf 647199)) (node (lf 59926672416805) (lf 9150638997438796218412) (lf 59926672416805) (lf 59926672416805)) (node (lf 1794139) (lf 1130514567077117972) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 130854232637448) (lf 3211529) (lf 3211529))) (node (node (lf 954848892909928580) (lf 1026906483658653724) (lf 1044953873959944260) (lf 954848892909928580)) (node (lf 11363716796102272647188) (lf 8633977046484216512566) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15369789603) (lf 134700912476192) (lf 15369789603) (lf 15369789603)) (node (lf 3424565) (lf 118759604977676) (lf 3424565) (lf 3424565))) (node (node (lf 103914654638229) (lf 1053928081825906716) (lf 103914654638229) (lf 103914654638229)) (node (lf 11953940559313576148996) (lf 1026926274868330560) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108608659657) (lf 1130514568956166192) (lf 128108608659657) (lf 128108608659657)) (node (lf 3441003) (lf 738672806958759958) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4630618117) (lf 11543085067) (lf 8191102056431446442020) (lf 4630618117)) (node (lf 56628003282983) (lf 900814488306352172) (lf 56628003282983) (lf 56628003282983)) (node (lf 130856783569098) (lf 138004682096648) (lf 130856783569098) (lf 130856783569098)) (node (lf 8121147495) (lf 720660604922314760) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695919) (lf 15435874315) (lf 882806693846089776) (lf 1695919)) (node (lf 792728653582860428) (lf 15435874356) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9224371956933029675162) (lf 1130494776001740822) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326223) (lf 122060286967816) (lf 3326223) (lf 3326223))) (node (node (lf 12416458903) (lf 819740897712701468) (lf 1044957173837004894) (lf 12416458903)) (node (lf 1107986675685277862) (lf 8634112154473037873206) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 107598678058756990325784612) (lf 1103489671851704356) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3211591) (lf 8781650055176219508748) (lf 3211591) (lf 3211591))) (node (node (lf 253979) (lf 1026915279751708712) (lf 253979) (lf 253979)) (node (lf 47834058006599) (lf 8634112164368642523208) (lf 47834058006599) (lf 47834058006599)) (node (lf 13355938164155175485482) (lf 134705745166440) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3375481) (lf 909809593470238742) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1237127) (lf 425995) (lf 118758262226980) (lf 1237127)) (node (lf 26940786663433) (lf 105564659515436) (lf 26940786663433) (lf 26940786663433)) (node (lf 14295916691) (lf 1130500272888872972) (lf 14295916691) (lf 14295916691)) (node (lf 206716307161204) (lf 999887084514967560) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 96767761850508) (lf 1116998269764829248) (lf 107764488126532) (lf 96767761850508)) (node (lf 11879702695) (lf 116554004594740) (lf 11879702695) (lf 11879702695)) (node (lf 1810589) (lf 1130534358420930582) (lf 1810589) (lf 1810589)) (node (lf 3391773) (lf 666609716033650700) (lf 3391773) (lf 3391773))) (node (node (lf 10404098780955983101962) (lf 8633895967397272535068) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 532535) (lf 136352864600136) (lf 532535) (lf 532535)) (node (lf 61029808365639) (lf 1103478676869480486) (lf 61029808365639) (lf 61029808365639)) (node (lf 3375445) (lf 747678906701889556) (lf 3375445) (lf 3375445))) (node (node (lf 4362346525) (lf 954863182198259752) (lf 4362346525) (lf 4362346525)) (node (lf 57729259986953) (lf 1035953265466703958) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927727) (lf 138004279394374) (lf 7449927727) (lf 7449927727)) (node (lf 3359103) (lf 792718201510559770) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 286731) (lf 10470088732) (lf 747685503771656224) (lf 286731)) (node (lf 11476983971) (lf 1053947873035026472) (lf 11476983971) (lf 11476983971)) (node (lf 15772278987) (lf 137999044263944) (lf 15772278987) (lf 15772278987)) (node (lf 679987) (lf 134706148081774) (lf 679987) (lf 679987))) (node (node (lf 9887652990688889487364) (lf 900819990092513334) (lf 999900283486847014) (lf 9887652990688889487364)) (node (lf 8633859947400709554314) (lf 8486457131592242069548) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 9003002018649834291348) (lf 1103473178103300116) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3162371) (lf 882802288551657480) (lf 3162371) (lf 3162371))) (node (node (lf 46732801122323) (lf 1117018060974129252) (lf 130856380727406) (lf 46732801122323)) (node (lf 864788446912544912) (lf 126456051843126) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 193520355475488) (lf 1130493677161185312) (lf 193520355475488) (lf 193520355475488)) (node (lf 3244331) (lf 972865489837752332) (lf 3244331) (lf 3244331))) (node (node (lf 10478164982626875817996) (lf 8486403079600620503068) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 5033746499) (lf 136354877866086) (lf 5033746499) (lf 5033746499)) (node (lf 66527500755045) (lf 138000118366250) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539297) (lf 999880487445512212) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1597579) (lf 109960491499560) (lf 118757993791520) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 136347495612456) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436465223) (lf 16844898312) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 882786895388639240) (lf 1728691) (lf 1728691))) (node (node (lf 1187975) (lf 14228217940) (lf 1071975469710950438) (lf 1187975)) (node (lf 11068532859376786243596) (lf 954863182198259764) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 52232909840411) (lf 1103503964429336596) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326217) (lf 999906875724562440) (lf 3326217) (lf 3326217))) (node (node (lf 10256632915856606773254) (lf 774704901304713244) (lf 127550328799302) (lf 10256632915856606773254)) (node (lf 30239992635415) (lf 8412670160794827784246) (lf 30239992635415) (lf 30239992635415)) (node (lf 15772442819) (lf 1130525562998865952) (lf 15772442819) (lf 15772442819)) (node (lf 3359031) (lf 909804095509413900) (lf 3359031) (lf 3359031))) (node (node (lf 6936696433977169445004) (lf 9150566931048665137180) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 125908377182403) (lf 9150566950839874437184) (lf 125908377182403) (lf 125908377182403)) (node (lf 15638241481) (lf 1103503966308384816) (lf 15638241481) (lf 15638241481)) (node (lf 3342701) (lf 8191102048734865047574) (lf 3342701) (lf 3342701)))) (node (node (node (lf 10000375941) (lf 954857684640038919) (lf 792723699739787300) (lf 10000375941)) (node (lf 88858040197222780681601030) (lf 1026915279751774252) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1728595) (lf 1103464381473275916) (lf 1728595) (lf 1728595)) (node (lf 974935) (lf 118757590777864) (lf 974935) (lf 974935))) (node (node (lf 2214731789) (lf 15704612970) (lf 1044936280431722544) (lf 2214731789)) (node (lf 1433647) (lf 954868679756480564) (lf 1433647) (lf 1433647)) (node (lf 1810525) (lf 134702523662358) (lf 1810525) (lf 1810525)) (node (lf 3277077) (lf 1071978764487606280) (lf 3277077) (lf 3277077))) (node (node (lf 14563942549) (lf 954848888547082268) (lf 14563942549) (lf 14563942549)) (node (lf 1107986125593821334) (lf 12885606464) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 128108474425509) (lf 1103492970386636836) (lf 128108474425509) (lf 128108474425509)) (node (lf 3342663) (lf 693635711173345300) (lf 3342663) (lf 3342663))) (node (node (lf 778271) (lf 100059182432296) (lf 778271) (lf 778271)) (node (lf 56630687948871) (lf 1035944469373567060) (lf 56630687948871) (lf 56630687948871)) (node (lf 1126030764498763946) (lf 138001863278660) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 3473785) (lf 1044953870872936470) (lf 3473785) (lf 3473785)))) (node (node (node (lf 9740061023700435124228) (lf 116557292929076) (lf 1044925280483409956) (lf 9740061023700435124228)) (node (lf 57727649128485) (lf 119858310889516) (lf 57727649128485) (lf 57727649128485)) (node (lf 1744981) (lf 134699570216972) (lf 1744981) (lf 1744981)) (node (lf 1121531563521933528) (lf 101166075904008) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1812127763) (lf 1026930675263766600) (lf 1071964475802632260) (lf 1812127763)) (node (lf 16040452263) (lf 1117009263874179124) (lf 16040452263) (lf 16040452263)) (node (lf 6376054863) (lf 1130494776270176282) (lf 6376054863) (lf 6376054863)) (node (lf 3211553) (lf 8781316788803793485836) (lf 3211553) (lf 3211553))) (node (node (lf 87421711769747) (lf 116558702215196) (lf 87421711769747) (lf 87421711769747)) (node (lf 450591) (lf 126458065109076) (lf 450591) (lf 450591)) (node (lf 61029808136231) (lf 138001058676774) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490133) (lf 8560036929110215540756) (lf 3490133) (lf 3490133))) (node (node (lf 106113677910173) (lf 1035927976698888232) (lf 106113677910173) (lf 106113677910173)) (node (lf 57729796874249) (lf 9150612001129799385178) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943791) (lf 138002265931850) (lf 16040943791) (lf 16040943791)) (node (lf 3473791) (lf 118759605092378) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 548899) (lf 1026906486007955484) (lf 765699902281170976) (lf 548899)) (node (lf 15235113123) (lf 1035937872303685672) (lf 15235113123) (lf 15235113123)) (node (lf 8634058124478159274122) (lf 137999715434504) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007267) (lf 666609712007053320) (lf 2007267) (lf 2007267))) (node (node (lf 95118293049477) (lf 1035927978913873974) (lf 972885282792177702) (lf 95118293049477)) (node (lf 1417261) (lf 1026915279752052780) (lf 1417261) (lf 1417261)) (node (lf 12618104422856248672326) (lf 1130500273425743892) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3252619) (lf 1044931877552914440) (lf 3252619) (lf 3252619))) (node (node (lf 10182981046450943836164) (lf 774704900767809564) (lf 107757508804676) (lf 10182981046450943836164)) (node (lf 3557187603) (lf 7822284278442500816950) (lf 3557187603) (lf 3557187603)) (node (lf 6913040483) (lf 1130496975696117792) (lf 6913040483) (lf 6913040483)) (node (lf 3391789) (lf 828753600296828940) (lf 3391789) (lf 3391789))) (node (node (lf 88521223397517) (lf 8043735265026314502172) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161633475) (lf 9150485886046581620800) (lf 14161633475) (lf 14161633475)) (node (lf 66527500754985) (lf 134704671309866) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457381) (lf 1044916484390387732) (lf 3457381) (lf 3457381)))) (node (node (node (lf 7158066364012550996100) (lf 9060401192) (lf 118757993873440) (lf 7158066364012550996100)) (node (lf 125355869642914) (lf 1035953265466703912) (lf 125355869642914) (lf 125355869642914)) (node (lf 6375989323) (lf 16844980232) (lf 6375989323) (lf 6375989323)) (node (lf 958565) (lf 999880487445102600) (lf 958565) (lf 958565))) (node (node (lf 1302667) (lf 1138774) (lf 101166478917674) (lf 1302667)) (node (lf 103915460059301) (lf 1035927976698888244) (lf 103915460059301) (lf 103915460059301)) (node (lf 12765570287955624935450) (lf 1103512760522489876) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3260685) (lf 14496088072) (lf 3260685) (lf 3260685))) (node (node (lf 10671546515) (lf 7379472334386467536924) (lf 1044957166320730182) (lf 10671546515)) (node (lf 101717107957927) (lf 1026920777310191670) (lf 101717107957927) (lf 101717107957927)) (node (lf 59930162520101) (lf 1130534359092019232) (lf 59930162520101) (lf 59930162520101)) (node (lf 3350935) (lf 1071933684510670860) (lf 3350935) (lf 3350935))) (node (node (lf 8117414155484147122316) (lf 94561490010152) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125908377215173) (lf 9150639008433912496192) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925227) (lf 134703731900490) (lf 1925227) (lf 1925227)) (node (lf 3309935) (lf 101165136740374) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13221666949) (lf 1035922481624170540) (lf 101166076182564) (lf 13221666949)) (node (lf 819750800901554310) (lf 7084369473998944649260) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5704933395) (lf 1103469879031496716) (lf 5704933395) (lf 5704933395)) (node (lf 7986667575) (lf 765699900402040840) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288473609) (lf 900825487650652224) (lf 118759067533360) (lf 3288473609)) (node (lf 7449485359) (lf 1035933474257109044) (lf 7449485359) (lf 7449485359)) (node (lf 761941) (lf 1130514567211335702) (lf 761941) (lf 761941)) (node (lf 3277079) (lf 6051198665889813790732) (lf 3277079) (lf 3277079))) (node (node (lf 118757994446996) (lf 100066027552796) (lf 118757994446996) (lf 118757994446996)) (node (lf 16711688377) (lf 128655746220096) (lf 16711688377) (lf 16711688377)) (node (lf 1099005867797004452) (lf 134704671260708) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3195211) (lf 720657308937617428) (lf 3195211) (lf 3195211))) (node (node (lf 10671579287) (lf 116553870114856) (lf 10671579287) (lf 10671579287)) (node (lf 98531217821735768226848774) (lf 9150566961834990714964) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7315742765) (lf 138002265882694) (lf 7315742765) (lf 7315742765)) (node (lf 3219847) (lf 720660608143589402) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740205152083120300038) (lf 119855827861556) (lf 8560289139485441769508) (lf 9740205152083120300038)) (node (lf 10920940892388331929636) (lf 136350985551916) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12544308434414017740820) (lf 134704671064076) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056427) (lf 999889283538255880) (lf 2056427) (lf 2056427))) (node (node (lf 10134659219) (lf 1117002667811340360) (lf 122058139484230) (lf 10134659219)) (node (lf 35737416572945) (lf 136347495612468) (lf 35737416572945) (lf 35737416572945)) (node (lf 778271) (lf 138001058578458) (lf 778271) (lf 778271)) (node (lf 3195173) (lf 5903651734897633214476) (lf 3195173) (lf 3195173))) (node (node (lf 711654513434574986) (lf 126454307012636) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 175926222913568) (lf 15301640278) (lf 175926222913568) (lf 175926222913568)) (node (lf 128108608643239) (lf 1130514568285077542) (lf 128108608643239) (lf 128108608643239)) (node (lf 3424599) (lf 972874286467776532) (lf 3424599) (lf 3424599))) (node (node (lf 106113677893777) (lf 14227767336) (lf 106113677893777) (lf 106113677893777)) (node (lf 127557845983428) (lf 9150621013826612281444) (lf 127557845983428) (lf 127557845983428)) (node (lf 1076488969238724782) (lf 16443441232) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 9060122635) (lf 909811792090808346) (lf 9060122635) (lf 9060122635))))) (node (node (node (node (lf 1204357) (lf 3489988619) (lf 101165807747104) (lf 1204357)) (node (lf 29139809902627) (lf 1026937269984591912) (lf 29139809902627) (lf 29139809902627)) (node (lf 14832672909) (lf 138000118136840) (lf 14832672909) (lf 14832672909)) (node (lf 2023651) (lf 101164465094664) (lf 2023651) (lf 2023651))) (node (node (lf 6346382602072256233604) (lf 12885426187) (lf 999890383050162214) (lf 6346382602072256233604)) (node (lf 24741897609229) (lf 9150566939844758159404) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564368585) (lf 1130511268542185492) (lf 14564368585) (lf 14564368585)) (node (lf 3326211) (lf 12348686344) (lf 3326211) (lf 3326211))) (node (node (lf 10537312389) (lf 900805692213231644) (lf 118760409792580) (lf 10537312389)) (node (lf 100067571941522) (lf 900819986804178998) (lf 100067571941522) (lf 100067571941522)) (node (lf 6913024035) (lf 1130511269347491872) (lf 6913024035) (lf 6913024035)) (node (lf 3309873) (lf 8191120057635816423436) (lf 3309873) (lf 3309873))) (node (node (lf 121506572230805) (lf 9150539909450900865052) (lf 121506572230805) (lf 121506572230805)) (node (lf 55531042021443) (lf 8486457142587358347328) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731139051561) (lf 1130531061228175402) (lf 57731139051561) (lf 57731139051561)) (node (lf 3408231) (lf 693636810684973078) (lf 3408231) (lf 3408231)))) (node (node (node (lf 2483101701) (lf 94567060111404) (lf 6494001601647080685604) (lf 2483101701)) (node (lf 1368103) (lf 1117021358502264872) (lf 1368103) (lf 1368103)) (node (lf 7449862223) (lf 138003608223752) (lf 7449862223) (lf 7449862223)) (node (lf 2007269) (lf 882787994900283400) (lf 2007269) (lf 2007269))) (node (node (lf 1433735) (lf 15301640199) (lf 93463857643562) (lf 1433735)) (node (lf 97318390243469) (lf 14227767348) (lf 97318390243469) (lf 97318390243469)) (node (lf 122610245066907) (lf 1130491477466808342) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211535) (lf 14496169992) (lf 3211535) (lf 3211535))) (node (node (lf 819742003734659206) (lf 8412490002516081475612) (lf 122060286967888) (lf 819742003734659206)) (node (lf 135802102669463) (lf 8634058111277509328950) (lf 135802102669463) (lf 135802102669463)) (node (lf 59930162274341) (lf 1130496975964553252) (lf 59930162274341) (lf 59930162274341)) (node (lf 3547567) (lf 1044912086343876620) (lf 3547567) (lf 3547567))) (node (node (lf 2214846487) (lf 900814488306286632) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182341) (lf 9150539933640156676168) (lf 125908377182341) (lf 125908377182341)) (node (lf 58830516477995) (lf 16845832272) (lf 58830516477995) (lf 58830516477995)) (node (lf 3391859) (lf 882787995705966614) (lf 3391859) (lf 3391859)))) (node (node (node (lf 73735) (lf 100064618266676) (lf 1044936279626416164) (lf 73735)) (node (lf 8486322024707295297670) (lf 8043600165833586163756) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6107586627) (lf 1103473177566429196) (lf 6107586627) (lf 6107586627)) (node (lf 136356019617974) (lf 87965628104712) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 5436219409) (lf 981890280943468608) (lf 1044931877553176624) (lf 5436219409)) (node (lf 385063) (lf 981894675969933364) (lf 385063) (lf 385063)) (node (lf 1810651) (lf 1130525562327777302) (lf 1810651) (lf 1810651)) (node (lf 3195163) (lf 828743704692031500) (lf 3195163) (lf 3195163))) (node (node (lf 118759605141652) (lf 819740899860201500) (lf 118759605141652) (lf 118759605141652)) (node (lf 12684992669) (lf 119860189937736) (lf 12684992669) (lf 12684992669)) (node (lf 57731273482311) (lf 1130531060825522212) (lf 57731273482311) (lf 57731273482311)) (node (lf 3178833) (lf 738671707447132180) (lf 3178833) (lf 3178833))) (node (node (lf 1318945) (lf 126450682724392) (lf 1318945) (lf 1318945)) (node (lf 57729259987013) (lf 9150639019429028773972) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449960551) (lf 16443441222) (lf 7449960551) (lf 7449960551)) (node (lf 3441021) (lf 828755800259641370) (lf 3441021) (lf 3441021)))) (node (node (node (lf 614411) (lf 126452897726516) (lf 792724799251415078) (lf 614411)) (node (lf 10994466657705893576714) (lf 8412580083304722071596) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 119311307530389) (lf 1103512759985618956) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056413) (lf 882796790993436680) (lf 2056413) (lf 2056413))) (node (node (lf 10403111059) (lf 1035944471588290644) (lf 118760813297738) (lf 10403111059)) (node (lf 11215908654132681310224) (lf 1035953265466703924) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 122610177917086) (lf 1130514567479771162) (lf 122610177917086) (lf 122610177917086)) (node (lf 3227943) (lf 7453178237092054122508) (lf 3227943) (lf 3227943))) (node (node (lf 981871590588432522) (lf 7822284264148849655836) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115490054320) (lf 125358956118106) (lf 106115490054320) (lf 106115490054320)) (node (lf 135805726941351) (lf 1103503965637296166) (lf 135805726941351) (lf 135805726941351)) (node (lf 3440987) (lf 118759605043220) (lf 3440987) (lf 3440987))) (node (node (lf 2885984291) (lf 15435874344) (lf 2885984291) (lf 2885984291)) (node (lf 127557845983428) (lf 138003608412254) (lf 127557845983428) (lf 127557845983428)) (node (lf 1949872) (lf 134705744511056) (lf 1949872) (lf 1949872)) (node (lf 9060401163) (lf 118757591220250) (lf 9060401163) (lf 9060401163)))))) (node (node (node (node (node (lf 286725) (lf 774704906874748956) (lf 738678305187987488) (lf 286725)) (node (lf 11476967587) (lf 105558888153128) (lf 11476967587) (lf 11476967587)) (node (lf 12175328513094792527882) (lf 134700240912392) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 974899) (lf 134705074339934) (lf 974899) (lf 974899))) (node (node (lf 1155085) (lf 12214951990) (lf 909828290939273254) (lf 1155085)) (node (lf 129204361732267) (lf 954857684774584364) (lf 129204361732267) (lf 129204361732267)) (node (lf 9003002018649834406036) (lf 1130491477332590612) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 137455329837244) (lf 93463857414152) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 1220629) (lf 136348502523990) (lf 130854232637520) (lf 1220629)) (node (lf 12953460909) (lf 12214517814) (lf 12953460909) (lf 12953460909)) (node (lf 6376005665) (lf 1130531060154433562) (lf 6376005665) (lf 6376005665)) (node (lf 3522857) (lf 828750301761896460) (lf 3522857) (lf 3522857))) (node (node (lf 18143888187405) (lf 8633941003393546321948) (lf 18143888187405) (lf 18143888187405)) (node (lf 1597507) (lf 128658162139236) (lf 1597507) (lf 1597507)) (node (lf 1108016365787996326) (lf 134702523826218) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3440993) (lf 909808493555925012) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1597575) (lf 327691) (lf 882793492593016864) (lf 1597575)) (node (lf 55528894308389) (lf 125351037157416) (lf 55528894308389) (lf 55528894308389)) (node (lf 14765555852) (lf 134703328296968) (lf 14765555852) (lf 14765555852)) (node (lf 2056371) (lf 693635708220506120) (lf 2056371) (lf 2056371))) (node (node (lf 647215) (lf 13422911560) (lf 1044926379995037734) (lf 647215)) (node (lf 11068262641749675245580) (lf 12214255668) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 52233044189259) (lf 134700107169812) (lf 52233044189259) (lf 52233044189259)) (node (lf 3227913) (lf 107756837699592) (lf 3227913) (lf 3227913))) (node (node (lf 1237015) (lf 1035913683047612444) (lf 1071975471724216388) (lf 1237015)) (node (lf 1387172460461588500) (lf 9150485880549023481910) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15772475619) (lf 137999447359520) (lf 15772475619) (lf 15772475619)) (node (lf 3473717) (lf 1071957875780075532) (lf 3473717) (lf 3473717))) (node (node (lf 103914654638221) (lf 1116978477548617756) (lf 103914654638221) (lf 103914654638221)) (node (lf 13490495683) (lf 1053947873035206720) (lf 13490495683) (lf 13490495683)) (node (lf 16712016103) (lf 134701986218032) (lf 16712016103) (lf 16712016103)) (node (lf 3457387) (lf 738672807629848598) (lf 3457387) (lf 3457387)))) (node (node (node (lf 2483200005) (lf 11543863340) (lf 8560036937906308562980) (lf 2483200005)) (node (lf 56628540153895) (lf 954857684640104492) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436465225) (lf 666609718516678668) (lf 5436465225) (lf 5436465225)) (node (lf 8121147479) (lf 101165404733448) (lf 8121147479) (lf 8121147479))) (node (node (lf 7600842271574581133446) (lf 15436177510) (lf 101166881570864) (lf 7600842271574581133446)) (node (lf 846773498580123788) (lf 15704342580) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 9224371956933029609626) (lf 1103475377260806166) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178773) (lf 127557845188616) (lf 3178773) (lf 3178773))) (node (node (lf 14563942551) (lf 10469408796) (lf 1071978771601277022) (lf 14563942551)) (node (lf 1107986675685277846) (lf 9150620988537844842550) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 107598678076771388835266596) (lf 1130511269615927332) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227975) (lf 675621312663830548) (lf 3227975) (lf 3227975))) (node (node (lf 6375596059) (lf 1035922479140667432) (lf 6375596059) (lf 6375596059)) (node (lf 56630151028807) (lf 9150620998433449492552) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407411765419) (lf 134706147819630) (lf 131407411765419) (lf 131407411765419)) (node (lf 3408249) (lf 118757322784790) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1368199) (lf 1138740) (lf 999889283538534436) (lf 1368199)) (node (lf 57727649128487) (lf 109962706092076) (lf 57727649128487) (lf 57727649128487)) (node (lf 14698569923) (lf 134702523580428) (lf 14698569923) (lf 14698569923)) (node (lf 136905775456441) (lf 1044923081459761160) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1204243) (lf 954873081225707592) (lf 107764488208452) (lf 1204243)) (node (lf 16040468655) (lf 981901273039798324) (lf 16040468655) (lf 16040468655)) (node (lf 1826911) (lf 1130491477735243802) (lf 1826911) (lf 1826911)) (node (lf 3490077) (lf 972858892767887372) (lf 3490077) (lf 3490077))) (node (node (lf 85232590831888008332066826) (lf 9150404801462079504412) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 532527) (lf 14227783764) (lf 532527) (lf 532527)) (node (lf 61029808365607) (lf 1130500274633703462) (lf 61029808365607) (lf 61029808365607)) (node (lf 3391829) (lf 747678907372978196) (lf 3391829) (lf 3391829))) (node (node (lf 4362346513) (lf 100061329932328) (lf 4362346513) (lf 4362346513)) (node (lf 57729796874309) (lf 1117018059967332438) (lf 57729796874309) (lf 57729796874309)) (node (lf 13503516619794991923246) (lf 134706147213382) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3383707) (lf 101165405093914) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548875) (lf 10469212171) (lf 747685504442744864) (lf 548875)) (node (lf 12013854883) (lf 954873077803057192) (lf 12013854883) (lf 12013854883)) (node (lf 14698504387) (lf 134700912082952) (lf 14698504387) (lf 14698504387)) (node (lf 13651122103079349665842) (lf 1103509466953613406) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 95118293082253) (lf 900819990360948790) (lf 1044936279760633894) (lf 95118293082253)) (node (lf 1053937981860438154) (lf 8634031084182186917932) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 47834326425623) (lf 1130494775867523092) (lf 47834326425623) (lf 47834326425623)) (node (lf 3187075) (lf 96762392346632) (lf 3187075) (lf 3187075))) (node (node (lf 29139004465157) (lf 1053968765702455398) (lf 1044957171689521246) (lf 29139004465157)) (node (lf 1466419) (lf 128655075131446) (lf 1466419) (lf 1466419)) (node (lf 193520355377184) (lf 1103473178908606496) (lf 193520355377184) (lf 193520355377184)) (node (lf 3260715) (lf 6125057699778824273932) (lf 3260715) (lf 3260715))) (node (node (lf 10478164980977407000588) (lf 8633977032190565351452) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13624713411) (lf 136355146301546) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498697) (lf 1130514568553513002) (lf 57731273498697) (lf 57731273498697)) (node (lf 3375461) (lf 1044916484390305812) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1335443) (lf 116553870016519) (lf 999887084515278880) (lf 1335443)) (node (lf 125905692565667) (lf 1026940568519524392) (lf 125905692565667) (lf 125905692565667)) (node (lf 6376005711) (lf 134703730999304) (lf 6376005711) (lf 6376005711)) (node (lf 9224480056518695862450) (lf 81368558239752) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1302673) (lf 704519) (lf 8560289140584953397286) (lf 1302673)) (node (lf 97318390292645) (lf 100061329932340) (lf 97318390292645) (lf 97318390292645)) (node (lf 50033349713947) (lf 1130525562193559572) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178765) (lf 1044942872669356040) (lf 3178765) (lf 3178765))) (node (node (lf 10256777031044682629126) (lf 6715389547731715719196) (lf 122060286967878) (lf 10256777031044682629126)) (node (lf 3691307031) (lf 8486457137089800208438) (lf 3691307031) (lf 3691307031)) (node (lf 15772442787) (lf 1103509462792863776) (lf 15772442787) (lf 15772442787)) (node (lf 3244351) (lf 76971183226892) (lf 3244351) (lf 3244351))) (node (node (lf 8117288054694580748428) (lf 8486529180390187106332) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14295834821) (lf 8486529200181396406336) (lf 14295834821) (lf 14295834821)) (node (lf 136904835899593) (lf 1130525564072607792) (lf 136904835899593) (lf 136904835899593)) (node (lf 3162479) (lf 8560036930209727168534) (lf 3162479) (lf 3162479)))) (node (node (node (lf 11074117765) (lf 954857688062918700) (lf 972874287541518372) (lf 11074117765)) (node (lf 88859811084653856798556166) (lf 1035922479140732972) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5839167571) (lf 1130485979237498892) (lf 5839167571) (lf 5839167571)) (node (lf 974903) (lf 999883785980035080) (lf 974903) (lf 974903))) (node (node (lf 3288473613) (lf 16644104312) (lf 1071957878195994672) (lf 3288473613)) (node (lf 3288719403) (lf 105558888153140) (lf 3288719403) (lf 3288719403)) (node (lf 761947) (lf 1103489670912180246) (lf 761947) (lf 761947)) (node (lf 3162391) (lf 5534689831825006821388) (lf 3162391) (lf 3162391))) (node (node (lf 14564139157) (lf 981870486713958428) (lf 14564139157) (lf 14564139157)) (node (lf 12953526455) (lf 119859653066816) (lf 12953526455) (lf 12953526455)) (node (lf 125909316706469) (lf 1130514568150859812) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424585) (lf 693635711844433940) (lf 3424585) (lf 3424585))) (node (node (lf 10805829787) (lf 426024) (lf 10805829787) (lf 10805829787)) (node (lf 98530627489893313900199942) (lf 1117009263874195540) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1126030764498567338) (lf 134704671522884) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3506553) (lf 6272613645666841002010) (lf 3506553) (lf 3506553)))) (node (node (node (lf 9740205138888510980100) (lf 116553870114827) (lf 999917875538673700) (lf 9740205138888510980100)) (node (lf 57727112224777) (lf 125355869110316) (lf 57727112224777) (lf 57727112224777)) (node (lf 46734814781461) (lf 137998105100300) (lf 46734814781461) (lf 46734814781461)) (node (lf 1121531563521933496) (lf 90164651393032) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5570224147) (lf 1035937874518523976) (lf 111063023042630) (lf 5570224147)) (node (lf 1450033) (lf 119852807929908) (lf 1450033) (lf 1450033)) (node (lf 778327) (lf 1130496975293464602) (lf 778327) (lf 778327)) (node (lf 3244321) (lf 7453160222693544607756) (lf 3244321) (lf 3244321))) (node (node (lf 120407194837147) (lf 10469687324) (lf 120407194837147) (lf 120407194837147)) (node (lf 1432179869500162078) (lf 128657088397396) (lf 1432179869500162078) (lf 1432179869500162078)) (node (lf 108203214782563847118798918) (lf 1130511269750145062) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3539285) (lf 972870987932844052) (lf 3539285) (lf 3539285))) (node (node (lf 12953329823) (lf 1053942375476805672) (lf 12953329823) (lf 12953329823)) (node (lf 12101532530700077023300) (lf 9150621008329054142554) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16040911055) (lf 1130525565817438282) (lf 16040911055) (lf 16040911055)) (node (lf 3506559) (lf 999900282681540634) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053928083772227612) (lf 972870988738150432) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 1117002666804314152) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14832722117) (lf 134701314785288) (lf 14832722117) (lf 14832722117)) (node (lf 2007251) (lf 693631310173929480) (lf 2007251) (lf 2007251))) (node (node (lf 10537246853) (lf 1116992772206690358) (lf 8191237165519779430438) (lf 10537246853)) (node (lf 26941055131685) (lf 1116987273641639980) (lf 26941055131685) (lf 26941055131685)) (node (lf 12618104422856248672278) (lf 134702523645972) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3260675) (lf 107764488110088) (lf 3260675) (lf 3260675))) (node (node (lf 10537312403) (lf 85765396955164) (lf 118760409710660) (lf 10537312403)) (node (lf 3691405347) (lf 864791189785149494) (lf 3691405347) (lf 3691405347)) (node (lf 7181475939) (lf 1130500274231050272) (lf 7181475939) (lf 7181475939)) (node (lf 3522861) (lf 747674509326467084) (lf 3522861) (lf 3522861))) (node (node (lf 103914654638235) (lf 8412670146501176623132) (lf 103914654638235) (lf 103914654638235)) (node (lf 15235375299) (lf 954868679890862144) (lf 15235375299) (lf 15235375299)) (node (lf 57731273269289) (lf 1103503965905731626) (lf 57731273269289) (lf 57731273269289)) (node (lf 3506533) (lf 1071938082557263892) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1089541) (lf 125353386082344) (lf 1044923081460154400) (lf 1089541)) (node (lf 1026915284114751620) (lf 1053967664244621352) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449731147) (lf 16443441160) (lf 7449731147) (lf 7449731147)) (node (lf 958549) (lf 1044916484389896200) (lf 958549) (lf 958549))) (node (node (lf 1433739) (lf 14630838362) (lf 118759605223466) (lf 1433739)) (node (lf 95119232770189) (lf 1116992771199516724) (lf 95119232770189) (lf 95119232770189)) (node (lf 12765561280206010400794) (lf 1130534358286712852) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3293453) (lf 122052099489800) (lf 3293453) (lf 3293453))) (node (node (lf 12282159251) (lf 7822194192156302082076) (lf 1071978764487606342) (lf 12282159251)) (node (lf 101717107957911) (lf 1053942375477067830) (lf 101717107957911) (lf 101717107957911)) (node (lf 59930430971973) (lf 1103473179177041956) (lf 59930430971973) (lf 59930430971973)) (node (lf 3440961) (lf 8191264172823892541452) (lf 3440961) (lf 3440961))) (node (node (lf 8117414157133615890572) (lf 819749693805658152) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15369674949) (lf 8412670170690432434248) (lf 15369674949) (lf 15369674949)) (node (lf 61030211084363) (lf 138002266783818) (lf 61030211084363) (lf 61030211084363)) (node (lf 3342703) (lf 118759605059606) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13221798021) (lf 1053936880133685292) (lf 101166076264484) (lf 13221798021)) (node (lf 1035923583015338118) (lf 7379517379178834346028) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107619411) (lf 1130491476795719692) (lf 6107619411) (lf 6107619411)) (node (lf 16712130791) (lf 792721498568917000) (lf 16712130791) (lf 16712130791))) (node (node (lf 5435957257) (lf 954868683179196480) (lf 999895880608301104) (lf 5435957257)) (node (lf 3154468903) (lf 1053947873035026484) (lf 3154468903) (lf 3154468903)) (node (lf 761885) (lf 134700241387542) (lf 761885) (lf 761885)) (node (lf 3293463) (lf 6124985642184786214924) (lf 3293463) (lf 3293463))) (node (node (lf 972878685320429716) (lf 7084369465202851627036) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 136352328261814) (lf 136352327729216) (lf 136352328261814) (lf 136352328261814)) (node (lf 1099004218327990436) (lf 1103503965503078436) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3244363) (lf 720657309608706068) (lf 3244363) (lf 3244363))) (node (node (lf 14966579355) (lf 5771788328) (lf 14966579355) (lf 14966579355)) (node (lf 98531217821735768159698950) (lf 8486529211176512684116) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315693613) (lf 16442327110) (lf 7315693613) (lf 7315693613)) (node (lf 3375485) (lf 972865490777276442) (lf 3375485) (lf 3375485)))) (node (node (node (lf 106507) (lf 119852807651339) (lf 828755801064947750) (lf 106507)) (node (lf 10920940892388331929608) (lf 7379562415175108132908) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 102762974726246480931749908) (lf 1103503963892465676) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056411) (lf 1044925280483049480) (lf 2056411) (lf 2056411))) (node (node (lf 10403094675) (lf 116557292945492) (lf 127555697705030) (lf 10403094675)) (node (lf 91880723694654925561987088) (lf 1026940568519524404) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6376087639) (lf 1130511268944838682) (lf 6376087639) (lf 6376087639)) (node (lf 3227941) (lf 6272586616372495335436) (lf 3227941) (lf 3227941))) (node (node (lf 8043492070650799079562) (lf 128653330300956) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115557171377) (lf 15435874390) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407277777063) (lf 134701315129382) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490135) (lf 882806691967041556) (lf 3490135) (lf 3490135))) (node (node (lf 864779649745649808) (lf 704552) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14497161412) (lf 9150639028225121796196) (lf 14497161412) (lf 14497161412)) (node (lf 16040927409) (lf 16846094416) (lf 16040927409) (lf 16040927409)) (node (lf 100064618266635) (lf 84667764621338) (lf 100064618266635) (lf 100064618266635))))) (node (node (node (node (lf 1335429) (lf 9328558120) (lf 101165807829024) (lf 1335429)) (node (lf 55528894275619) (lf 1035944469373550632) (lf 55528894275619) (lf 55528894275619)) (node (lf 14765605060) (lf 134701985955848) (lf 14765605060) (lf 14765605060)) (node (lf 2023635) (lf 882782497342062600) (lf 2023635) (lf 2023635))) (node (node (lf 139275) (lf 12886040640) (lf 1044926379994955814) (lf 139275)) (node (lf 59926403964965) (lf 8486529189186280128556) (lf 59926403964965) (lf 59926403964965)) (node (lf 16711885013) (lf 134700107087892) (lf 16711885013) (lf 16711885013)) (node (lf 3350935) (lf 14497021960) (lf 3350935) (lf 3350935))) (node (node (lf 14295474325) (lf 954848888546983964) (lf 999906875724660804) (lf 14295474325)) (node (lf 29140480991253) (lf 8043681236124437119030) (lf 29140480991253) (lf 29140480991253)) (node (lf 15504023779) (lf 134700912394272) (lf 15504023779) (lf 15504023779)) (node (lf 3326257) (lf 972874285930905612) (lf 3326257) (lf 3326257))) (node (node (lf 103914386186381) (lf 981870486714236956) (lf 103914386186381) (lf 103914386186381)) (node (lf 55531042054213) (lf 8634031095177303195712) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500509225) (lf 1130534359763107882) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457383) (lf 693636811356061718) (lf 3457383) (lf 3457383)))) (node (node (node (lf 4630585349) (lf 94561490010123) (lf 828753601907441700) (lf 4630585349)) (node (lf 30239321546787) (lf 819749693805723692) (lf 30239321546787) (lf 30239321546787)) (node (lf 14966972619) (lf 134705744510984) (lf 14966972619) (lf 14966972619)) (node (lf 2007253) (lf 82468069883912) (lf 2007253) (lf 2007253))) (node (node (lf 1695879) (lf 15301640203) (lf 999917875941326890) (lf 1695879)) (node (lf 103915728511117) (lf 704564) (lf 103915728511117) (lf 103915728511117)) (node (lf 122610245001371) (lf 1103472078725873686) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 122052099571720) (lf 3244303) (lf 3244303))) (node (node (lf 10805764245) (lf 8486276978811053899804) (lf 127557845188688) (lf 10805764245)) (node (lf 100617327796375) (lf 9150566945342316298294) (lf 100617327796375) (lf 100617327796375)) (node (lf 107598678076773038304280644) (lf 1103478676735262756) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178821) (lf 999917873928060940) (lf 3178821) (lf 3178821))) (node (node (lf 270367) (lf 954857684640038952) (lf 270367) (lf 270367)) (node (lf 8412670170696942895236) (lf 8486484168583169130568) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13355938164705535475786) (lf 16443441336) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3473779) (lf 82468741365782) (lf 3473779) (lf 3473779)))) (node (node (node (lf 188423) (lf 100059182432267) (lf 1071957877390688292) (lf 188423)) (node (lf 26940786663461) (lf 8412535047308448284716) (lf 26940786663461) (lf 26940786663461)) (node (lf 6107586579) (lf 1130494775330652172) (lf 6107586579) (lf 6107586579)) (node (lf 2039929) (lf 909815090625380360) (lf 2039929) (lf 2039929))) (node (node (lf 10805715085) (lf 1026926274868150279) (lf 999917876343980080) (lf 10805715085)) (node (lf 7449468967) (lf 1026930672914726964) (lf 7449468967) (lf 7449468967)) (node (lf 14832853149) (lf 1103509462121775126) (lf 14832853149) (lf 14832853149)) (node (lf 3244315) (lf 7231790286609372577804) (lf 3244315) (lf 3244315))) (node (node (lf 1269787) (lf 8043600157037493141532) (lf 1269787) (lf 1269787)) (node (lf 105565801250972) (lf 125357748158536) (lf 105565801250972) (lf 105565801250972)) (node (lf 61029942616135) (lf 1103512761596231716) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211601) (lf 738671708118220820) (lf 3211601) (lf 3211601))) (node (node (lf 2214846493) (lf 136347495333928) (lf 2214846493) (lf 2214846493)) (node (lf 40136939708425) (lf 1026940568519524438) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076833871) (lf 134705073340486) (lf 61030076833871) (lf 61030076833871)) (node (lf 3473789) (lf 765696604417376282) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1155211) (lf 126453166161972) (lf 972874287675736102) (lf 1155211)) (node (lf 90068884478223274941366282) (lf 9150449846254446313516) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 117112149942421) (lf 1130534357749841932) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056381) (lf 91264834125832) (lf 2056381) (lf 2056381))) (node (node (lf 14161207443) (lf 1117009264881107028) (lf 999910180299456586) (lf 14161207443)) (node (lf 106114751783085) (lf 1117018059967332404) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967062686) (lf 137999044706330) (lf 14967062686) (lf 14967062686)) (node (lf 3260711) (lf 693631313797922828) (lf 3260711) (lf 3260711))) (node (node (lf 1286173) (lf 864776896133988380) (lf 1286173) (lf 1286173)) (node (lf 106115490054304) (lf 126458467762266) (lf 106115490054304) (lf 106115490054304)) (node (lf 1108016365787996386) (lf 1130525563401519142) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3490139) (lf 999900282278887444) (lf 3490139) (lf 3490139))) (node (node (lf 2886000675) (lf 15704342568) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 134699569741832) (lf 1663051) (lf 1663051)) (node (lf 15973810352) (lf 138004279394384) (lf 15973810352) (lf 15973810352)) (node (lf 126452897726475) (lf 999917874867585050) (lf 126452897726475) (lf 126452897726475)))))) (node (node (node (node (node (lf 548869) (lf 85770967089180) (lf 8560027928508030550048) (lf 548869)) (node (lf 12013838499) (lf 1026926274868150312) (lf 12013838499) (lf 12013838499)) (node (lf 99740291233317385788735498) (lf 137998775795720) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811091) (lf 134705745428584) (lf 811091) (lf 811091))) (node (node (lf 80999653353768227677749252) (lf 864791193073483830) (lf 101166210482214) (lf 80999653353768227677749252)) (node (lf 129204227498147) (lf 8043735273822407524396) (lf 129204227498147) (lf 129204227498147)) (node (lf 9002984002601856041108) (lf 1103472078591655956) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 909407) (lf 118758664650760) (lf 909407) (lf 909407))) (node (node (lf 29139004465171) (lf 1117012563415990362) (lf 122060287705182) (lf 29139004465171)) (node (lf 11879686289) (lf 119858981978166) (lf 11879686289) (lf 11879686289)) (node (lf 6241787937) (lf 1130534358689366042) (lf 6241787937) (lf 6241787937)) (node (lf 3162411) (lf 720652910891106316) (lf 3162411) (lf 3162411))) (node (node (lf 51129505521685) (lf 7822320292945868685340) (lf 51129505521685) (lf 51129505521685)) (node (lf 4765294659) (lf 136354743648356) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720846502) (lf 138001058709546) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3490145) (lf 81369229738004) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1204363) (lf 1138728) (lf 882793493264105504) (lf 1204363)) (node (lf 55528894341157) (lf 126450683002920) (lf 55528894341157) (lf 55528894341157)) (node (lf 1695823) (lf 138001863180296) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 720657306387382280) (lf 1859795) (lf 1859795))) (node (node (lf 81605370723245044590002182) (lf 14228185172) (lf 999917875672891430) (lf 81605370723245044590002182)) (node (lf 11068532859376786292748) (lf 864791188308672564) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 51133398212635) (lf 137998642053140) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260681) (lf 107757508788232) (lf 3260681) (lf 3260681))) (node (node (lf 47832446984211) (lf 1053928081825529884) (lf 14496170054) (lf 47832446984211)) (node (lf 1499191) (lf 954863182332723254) (lf 1499191) (lf 1499191)) (node (lf 15504007363) (lf 134704671227936) (lf 15504007363) (lf 15504007363)) (node (lf 3506485) (lf 882782497476739084) (lf 3506485) (lf 3506485))) (node (node (lf 103914386137229) (lf 8412697168098940895260) (lf 103914386137229) (lf 103914386137229)) (node (lf 14295802051) (lf 1116998268757917760) (lf 14295802051) (lf 14295802051)) (node (lf 15638257865) (lf 138000521101360) (lf 15638257865) (lf 15638257865)) (node (lf 3178861) (lf 828753600967917590) (lf 3178861) (lf 3178861)))) (node (node (node (lf 4630683653) (lf 900814488306286599) (lf 972870989006585892) (lf 4630683653)) (node (lf 30239724199971) (lf 94563771777068) (lf 30239724199971) (lf 30239724199971)) (node (lf 5436416017) (lf 1103463281961631756) (lf 5436416017) (lf 5436416017)) (node (lf 8121147447) (lf 882790193923571720) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187857) (lf 15704580202) (lf 118759605272624) (lf 1187857)) (node (lf 846771849111306380) (lf 16643981364) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9224362949183415074970) (lf 1130496975025029142) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195157) (lf 130856380121096) (lf 3195157) (lf 3195157))) (node (node (lf 14564139159) (lf 864776894657495068) (lf 1071984269159415912) (lf 14564139159)) (node (lf 9076626847213796245654) (lf 109964048269376) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 107598678076773038304034852) (lf 134701180829732) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3260743) (lf 675621313334919188) (lf 3260743) (lf 3260743))) (node (node (lf 253975) (lf 1053936877918584872) (lf 253975) (lf 253975)) (node (lf 56630687899719) (lf 981901273039814740) (lf 56630687899719) (lf 56630687899719)) (node (lf 129207851638955) (lf 134703328313412) (lf 129207851638955) (lf 129207851638955)) (node (lf 3424633) (lf 1044917583902015510) (lf 3424633) (lf 3424633)))) (node (node (node (lf 40134925950981) (lf 105562176487476) (lf 1044925280483328036) (lf 40134925950981)) (node (lf 57727112241161) (lf 116559775957036) (lf 57727112241161) (lf 57727112241161)) (node (lf 14698569875) (lf 1103489670241091596) (lf 14698569875) (lf 14698569875)) (node (lf 136905775325369) (lf 747687700647411720) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1543675923) (lf 109960223178824) (lf 999906881764573252) (lf 1543675923)) (node (lf 11745452199) (lf 1026937269984591924) (lf 11745452199) (lf 11745452199)) (node (lf 6376087639) (lf 1103472078994309146) (lf 6376087639) (lf 6376087639)) (node (lf 3522845) (lf 8191020978444014092300) (lf 3522845) (lf 3522845))) (node (node (lf 10404368998033204142090) (lf 105563585773596) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 532511) (lf 119860995244116) (lf 532511) (lf 532511)) (node (lf 56631493189671) (lf 101166210785318) (lf 56631493189671) (lf 56631493189671)) (node (lf 3424597) (lf 972868788909555732) (lf 3424597) (lf 3424597))) (node (node (lf 10625612834976808796176) (lf 981884780365135912) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 44535120437257) (lf 1117019159478976598) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943847) (lf 138004682096710) (lf 16040943847) (lf 16040943847)) (node (lf 3408255) (lf 909828290133966874) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 286739) (lf 10470121500) (lf 8191102054232423186464) (lf 286739)) (node (lf 15235080355) (lf 109956934729768) (lf 15235080355) (lf 15235080355)) (node (lf 15772246211) (lf 137999446966280) (lf 15772246211) (lf 15772246211)) (node (lf 2023669) (lf 1130531064717836382) (lf 2023669) (lf 2023669))) (node (node (lf 10537279629) (lf 954863185621057590) (lf 1071957877524906022) (lf 10537279629)) (node (lf 1053936882281627786) (lf 9150539918246993887276) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 52232641372183) (lf 1103475377126588436) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195139) (lf 118759067353096) (lf 3195139) (lf 3195139))) (node (node (lf 46732801187861) (lf 1117019160485757030) (lf 1071978769453793374) (lf 46732801187861)) (node (lf 3691421747) (lf 136351656640566) (lf 3691421747) (lf 3691421747)) (node (lf 193520221159456) (lf 1130494776672829472) (lf 193520221159456) (lf 193520221159456)) (node (lf 3309867) (lf 738667310071709708) (lf 3309867) (lf 3309867))) (node (node (lf 10478164982626875768844) (lf 9150485866255372320796) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 14161584323) (lf 7822320312737077985344) (lf 14161584323) (lf 14161584323)) (node (lf 57731273498665) (lf 134701583564842) (lf 57731273498665) (lf 57731273498665)) (node (lf 3391845) (lf 909808493958610964) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597587) (lf 116557292929064) (lf 1044923081460072480) (lf 1597587)) (node (lf 125905692565637) (lf 1053962166686400552) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449747535) (lf 138002265882632) (lf 7449747535) (lf 7449747535)) (node (lf 2007157) (lf 81369229328392) (lf 2007157) (lf 2007157))) (node (node (lf 1433745) (lf 1106006) (lf 8781650069469870669862) (lf 1433745)) (node (lf 103915728511147) (lf 981884780365135924) (lf 103915728511147) (lf 103915728511147)) (node (lf 12765570287955625001034) (lf 1103509461987557396) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3195149) (lf 1071964470836232200) (lf 3195149) (lf 3195149))) (node (node (lf 10256777044239291965446) (lf 94568469331996) (lf 127557845188678) (lf 10256777044239291965446)) (node (lf 7986405415) (lf 8634031089679745056822) (lf 7986405415) (lf 7986405415)) (node (lf 1876069) (lf 1130531060557086752) (lf 1876069) (lf 1876069)) (node (lf 3277119) (lf 118756651614220) (lf 3277119) (lf 3277119))) (node (node (lf 8117414157133615939732) (lf 8634103132980131954716) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15369576645) (lf 8634103152771341254720) (lf 15369576645) (lf 15369576645)) (node (lf 16712016073) (lf 134703329247300) (lf 16712016073) (lf 16712016073)) (node (lf 3244399) (lf 792716003158392854) (lf 3244399) (lf 3244399)))) (node (node (node (lf 13221601413) (lf 94567060389932) (lf 8560081973902582349860) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 1116987273641361452) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6107603027) (lf 1103466580496564236) (lf 6107603027) (lf 6107603027)) (node (lf 7986798679) (lf 738678302235164680) (lf 7986798679) (lf 7986798679))) (node (node (lf 5435957261) (lf 16643981323) (lf 882802289357127728) (lf 5435957261)) (node (lf 3288719399) (lf 981890277923356724) (lf 3288719399) (lf 3288719399)) (node (lf 6241869909) (lf 134700241305622) (lf 6241869909) (lf 6241869909)) (node (lf 3211543) (lf 5682263784414951669772) (lf 3211543) (lf 3211543))) (node (node (lf 14564139169) (lf 1026906483658752028) (lf 14564139169) (lf 14564139169)) (node (lf 136902151184567) (lf 125357211287616) (lf 136902151184567) (lf 136902151184567)) (node (lf 128108474179749) (lf 134701180911652) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457353) (lf 972862191839690772) (lf 3457353) (lf 3457353))) (node (node (lf 10805829783) (lf 105557411659816) (lf 10805829783) (lf 10805829783)) (node (lf 98531217785703672605851654) (lf 8412697198885266473044) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1126029114627145898) (lf 1130525565414785092) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3539321) (lf 828750302701420570) (lf 3539321) (lf 3539321)))) (node (node (node (lf 79791760605864921497911300) (lf 5771788295) (lf 1044953871812460580) (lf 79791760605864921497911300)) (node (lf 57727649128457) (lf 126455380754476) (lf 57727649128457) (lf 57727649128457)) (node (lf 12544308438262509879364) (lf 134699570298892) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1121531563521802424) (lf 90165322481672) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3422773267) (lf 1053952271081603079) (lf 12348686406) (lf 3422773267)) (node (lf 35737416622121) (lf 125351037157428) (lf 35737416622121) (lf 35737416622121)) (node (lf 6376054815) (lf 1130500273828397082) (lf 6376054815) (lf 6376054815)) (node (lf 3277089) (lf 675616915288408076) (lf 3277089) (lf 3277089))) (node (node (lf 120407060603027) (lf 119857237147676) (lf 120407060603027) (lf 120407060603027)) (node (lf 1581121) (lf 136353669906516) (lf 1581121) (lf 1581121)) (node (lf 108203214782563847118798886) (lf 134701315047462) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359063) (lf 792714902975676436) (lf 3359063) (lf 3359063))) (node (node (lf 10805813393) (lf 12885426216) (lf 10805813393) (lf 10805813393)) (node (lf 12101532526851584983048) (lf 9150639022727563657306) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16040911023) (lf 1103509465611436106) (lf 16040911023) (lf 16040911023)) (node (lf 85770966892555) (lf 1071957876719599642) (lf 85770966892555) (lf 85770966892555))))) (node (node (node (node (lf 1106053) (lf 1116978478555529244) (lf 792721500045443104) (lf 1106053)) (node (lf 1351717) (lf 116554004594728) (lf 1351717) (lf 1351717)) (node (lf 13624713357) (lf 137999849668616) (lf 13624713357) (lf 13624713357)) (node (lf 2007219) (lf 720652908340805640) (lf 2007219) (lf 2007219))) (node (node (lf 11610988677) (lf 12885426183) (lf 91264834388006) (lf 11610988677)) (node (lf 26941055131661) (lf 8412697176895033917484) (lf 26941055131661) (lf 26941055131661)) (node (lf 12618104419007622332438) (lf 138001058529300) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3285391) (lf 12348604424) (lf 3285391) (lf 3285391))) (node (node (lf 14295408787) (lf 819740897712603164) (lf 999906875724578884) (lf 14295408787)) (node (lf 12282388643) (lf 8412580088802280210486) (lf 12282388643) (lf 12282388643)) (node (lf 6778806339) (lf 134702523744288) (lf 6778806339) (lf 6778806339)) (node (lf 3178801) (lf 8191102043237306908684) (lf 3178801) (lf 3178801))) (node (node (lf 86322065875085) (lf 8486457122796149047324) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 8043735284817523802176) (lf 1613893) (lf 1613893)) (node (lf 66527500738633) (lf 1130525563669954602) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539301) (lf 999917874464931860) (lf 3539301) (lf 3539301)))) (node (node (node (lf 872488965) (lf 126452897726504) (lf 999917875270238240) (lf 872488965)) (node (lf 125355399856260) (lf 1117018059967332392) (lf 125355399856260) (lf 125355399856260)) (node (lf 6375989319) (lf 16846094344) (lf 6375989319) (lf 6375989319)) (node (lf 958517) (lf 720658405899026440) (lf 958517) (lf 958517))) (node (node (lf 1695883) (lf 14630469643) (lf 999900283755282474) (lf 1695883)) (node (lf 103915460059277) (lf 12885426228) (lf 103915460059277) (lf 103915460059277)) (node (lf 122610379350171) (lf 1130488178931875862) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326221) (lf 127550328717320) (lf 3326221) (lf 3326221))) (node (node (lf 12282224791) (lf 774704903586414620) (lf 999917878088810570) (lf 12282224791)) (node (lf 101717107859607) (lf 1116992771199778870) (lf 101717107859607) (lf 101717107859607)) (node (lf 59930430971941) (lf 1130494776941264932) (lf 59930430971941) (lf 59930430971941)) (node (lf 3506497) (lf 118756651696140) (lf 3506497) (lf 3506497))) (node (node (lf 1302559) (lf 11543085096) (lf 1302559) (lf 1302559)) (node (lf 14295801989) (lf 8486457146985404858440) (lf 14295801989) (lf 14295801989)) (node (lf 61030076801099) (lf 12348989520) (lf 61030076801099) (lf 61030076801099)) (node (lf 3482023) (lf 999900282413105174) (lf 3482023) (lf 3482023)))) (node (node (node (lf 882795696851353733) (lf 1116987274648551468) (lf 118759605174308) (lf 882795696851353733)) (node (lf 1035927981061849222) (lf 7822239236948668891180) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5839151171) (lf 1103472078054785036) (lf 5839151171) (lf 5839151171)) (node (lf 16712130743) (lf 101165807435784) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288604689) (lf 954868679756480523) (lf 909823887121399856) (lf 3288604689)) (node (lf 385067) (lf 954873077803057204) (lf 385067) (lf 385067)) (node (lf 6241820701) (lf 137998776270870) (lf 6241820701) (lf 6241820701)) (node (lf 3326231) (lf 6272559594774731063308) (lf 3326231) (lf 3326231))) (node (node (lf 118759605059732) (lf 7379517370382741323804) (lf 118759605059732) (lf 118759605059732)) (node (lf 12953559213) (lf 116561655005256) (lf 12953559213) (lf 12953559213)) (node (lf 1099005867796758692) (lf 1130525563267301412) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3293515) (lf 972865490374623252) (lf 3293515) (lf 3293515))) (node (node (lf 14966579351) (lf 119852807651368) (lf 14966579351) (lf 14966579351)) (node (lf 1646665) (lf 8634103163766457532500) (lf 1646665) (lf 1646665)) (node (lf 1639370194860933164) (lf 16844980294) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3391869) (lf 828753601236353050) (lf 3391869) (lf 3391869)))) (node (node (node (lf 221195) (lf 119856096297012) (lf 972870989140803622) (lf 221195)) (node (lf 10920940892388331913224) (lf 7822284272944942678060) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 12544308438262509764628) (lf 1130525561656688652) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 893021) (lf 792724797103849480) (lf 893021) (lf 893021))) (node (node (lf 12013707411) (lf 116554004594699) (lf 130854232637510) (lf 12013707411)) (node (lf 11215841098488869093392) (lf 1035947767908483124) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6376087631) (lf 134700509741082) (lf 6376087631) (lf 6376087631)) (node (lf 3162407) (lf 828747003226963980) (lf 3162407) (lf 3162407))) (node (node (lf 981871590655615114) (lf 136349911810076) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 106115557171361) (lf 15704342614) (lf 106115557171361) (lf 106115557171361)) (node (lf 135805324288167) (lf 137999850012710) (lf 135805324288167) (lf 135805324288167)) (node (lf 3359067) (lf 101165002440724) (lf 3359067) (lf 3359067))) (node (node (lf 1335331) (lf 14630469672) (lf 1335331) (lf 1335331)) (node (lf 15570903236) (lf 137999716098084) (lf 15570903236) (lf 15570903236)) (node (lf 1949928) (lf 134705073340496) (lf 1949928) (lf 1949928)) (node (lf 105562176487435) (lf 118757591138330) (lf 105562176487435) (lf 105562176487435))))) (node (node (node (node (lf 1597573) (lf 100059182333963) (lf 118759605141536) (lf 1597573)) (node (lf 29140078370853) (lf 1053958868151468072) (lf 29140078370853) (lf 29140078370853)) (node (lf 13557596300) (lf 138000520839176) (lf 13557596300) (lf 13557596300)) (node (lf 2023603) (lf 76970511663112) (lf 2023603) (lf 2023603))) (node (node (lf 385041) (lf 13422362631) (lf 909818389563260966) (lf 385041)) (node (lf 59926403964941) (lf 9150611975841031946284) (lf 59926403964941) (lf 59926403964941)) (node (lf 16711885001) (lf 137998641971220) (lf 16711885001) (lf 16711885001)) (node (lf 3514795) (lf 122058139484168) (lf 3514795) (lf 3514795))) (node (node (lf 14295408773) (lf 85767678656540) (lf 1044942872669454404) (lf 14295408773)) (node (lf 1387172460461703204) (lf 8412616117599299239990) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15772459235) (lf 137999447277600) (lf 15772459235) (lf 15772459235)) (node (lf 3375413) (lf 909828289194442764) (lf 3375413) (lf 3375413))) (node (node (lf 121506572230797) (lf 1026906483659030556) (lf 121506572230797) (lf 121506572230797)) (node (lf 55531042021381) (lf 9150539929242110165056) (lf 55531042021381) (lf 55531042021381)) (node (lf 15638257893) (lf 134701986136112) (lf 15638257893) (lf 15638257893)) (node (lf 3359083) (lf 720658408449245206) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1409392645) (lf 94567328546860) (lf 747687703466000420) (lf 1409392645)) (node (lf 56627600613411) (lf 11543150636) (lf 56627600613411) (lf 56627600613411)) (node (lf 16040714443) (lf 138004279394312) (lf 16040714443) (lf 16040714443)) (node (lf 2023543) (lf 82468740972552) (lf 2023543) (lf 2023543))) (node (node (lf 1433759) (lf 15301959780) (lf 1044953872215113770) (lf 1433759)) (node (lf 103915460010125) (lf 14630469684) (lf 103915460010125) (lf 103915460010125)) (node (lf 120410684874907) (lf 1130493676490096662) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260687) (lf 127550328799240) (lf 3260687) (lf 3260687))) (node (node (lf 12416376981) (lf 8633850931400998748188) (lf 130856380121168) (lf 12416376981)) (node (lf 135801968320663) (lf 8486529194683838267446) (lf 135801968320663) (lf 135801968320663)) (node (lf 107598678076773038304280612) (lf 1130500274499485732) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195205) (lf 1044953870201847820) (lf 3195205) (lf 3195205))) (node (node (lf 6375612447) (lf 94563771711528) (lf 6375612447) (lf 6375612447)) (node (lf 47833655337027) (lf 8486529204579442917448) (lf 47833655337027) (lf 47833655337027)) (node (lf 13355938164705535475754) (lf 134705074077790) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3506547) (lf 118757322702870) (lf 3506547) (lf 3506547)))) (node (node (node (lf 319495) (lf 425991) (lf 882795691616272420) (lf 319495)) (node (lf 22542605918217) (lf 8486322023603420708908) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698586323) (lf 1103475376589717516) (lf 14698586323) (lf 14698586323)) (node (lf 1693419988264583272) (lf 87966299193352) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 11879456909) (lf 1035933476472012864) (lf 1044953872617766960) (lf 11879456909)) (node (lf 909359) (lf 1035937872303685684) (lf 909359) (lf 909359)) (node (lf 1810645) (lf 1130531059885998102) (lf 1810645) (lf 1810645)) (node (lf 3277083) (lf 666609715362562060) (lf 3277083) (lf 3277083))) (node (node (lf 50029859676187) (lf 8412535038512355262492) (lf 50029859676187) (lf 50029859676187)) (node (lf 4362526767) (lf 126457259802696) (lf 4362526767) (lf 4362526767)) (node (lf 61029942616103) (lf 1130534359360454692) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244369) (lf 972867689397911572) (lf 3244369) (lf 3244369))) (node (node (lf 4362346527) (lf 12214255656) (lf 4362346527) (lf 4362346527)) (node (lf 57729796874311) (lf 1035947767908483158) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449960527) (lf 138003608223814) (lf 7449960527) (lf 7449960527)) (node (lf 3506557) (lf 972870988335497242) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1269899) (lf 136348502523956) (lf 8560081975002093977638) (lf 1269899)) (node (lf 10994736874783114616842) (lf 7822320301741961707564) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 121510599237829) (lf 1130485979774369812) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007261) (lf 118758396182536) (lf 2007261) (lf 2007261))) (node (node (lf 12013756563) (lf 119855827861590) (lf 14497022032) (lf 12013756563)) (node (lf 11879702701) (lf 105565330604086) (lf 11879702701) (lf 11879702701)) (node (lf 122610177917086) (lf 134704671178778) (lf 122610177917086) (lf 122610177917086)) (node (lf 3309863) (lf 972862191302819852) (lf 3309863) (lf 3309863))) (node (node (lf 18143888236565) (lf 8043645193033766928412) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115489988768) (lf 128657491050586) (lf 106115489988768) (lf 106115489988768)) (node (lf 9076870068535266394278) (lf 1103512761730449446) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3318163) (lf 882786895523250196) (lf 3318163) (lf 3318163))) (node (node (lf 3422871587) (lf 16643981352) (lf 3422871587) (lf 3422871587)) (node (lf 58829979639883) (lf 137998104625160) (lf 58829979639883) (lf 58829979639883)) (node (lf 1900720) (lf 134706147213392) (lf 1900720) (lf 1900720)) (node (lf 136348502523915) (lf 6125057710773940551712) (lf 136348502523915) (lf 136348502523915)))))))
set_option maxRecDepth 524288 in
private def p37640 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x97c60552718e1a09f24c2c67312e90be633e867b020a06bc67292a519e60d3433982f906e2261217ccce50cf604149528cf3069a1844339862305f212140f192d715a90be6082929319ca035c9528cf3064e4adc0a38cb724e2302c02e928d04d2098c3668ce919d61f4402682030e2e08c4168837105260be296bc10f17394b5603e80df0576499a969d2b30e694b4610582e705214b3e33a84f8a59b336c965c68719c54b2617182528cc31984963c6790f8a1f643eb52c58f6e1c0a8f5c0a723d601b295ac13f027a0df2952c673161a193446592a525524ad41a98ac5171a18dc33a867316fe2ddc331845509ea1f143bc915aa56b19f433a8cf3256a0df234fc69f0ed54b0e17191e2a583464428552bb8cfa19ec05f80ad039a4aec18552bf8c82198295ec07f0cea05ec0bb867d0cf600b400d80f504624aee15d81b48ef31f643bc52b9a4861c2a95bc67313f94ad60e681f102ed4ace3e487c6a5631b0405352af869a0df2956c7750f121fb2955c7d90ec94a9633992a4a55319cc5a952a78ce629c2952c36316194a8e03f8673051e0a3401680bf23b94a8613c8379243649bc631829b1a7d4a7e0e6921a8473074c11c529d80fe19d407a819702f148c606e9230a53733b42dc8cfa89fb13f46055299888213fa94bc4371ae1479e05680b323cd4a5604d801f009e104c20e5293a5264a54624817f18a14a560c2818119014a4e6428ce503063152948cc0f18761414619528f85da17ea938d271196e06e465d46978d2e4a2a946c12b01d6039c640528b80be1afc37e80a70bc2093a93fc0a724161c22383c7d10e0d49be93f926f18c14a260fe856b049d4a1e3e086faa50b04ac663528381a603345ff528184ba098c609527f85420a5c69d527d8dda1a963e086a4a4db017c131926ca49716e46b946938d26492a93dc05d014e490409852798cea123c2818d7ca4ef036c0535275871a1092939c0d701a6303a938c1bb03823392937c29518b149b601c806aa4d71f4c35751eda3da0bda934cceb0ad633e23eac60d0cf21f543dc51fb8c1a47ec3c65267809a026a932c7d30e11498e0dc8181014e0224930c6b90fa21ab2346c0370d3201bc12686a100261a343a083cea47710d421c8dd28d3b1d2c053869d0d851a6637b86ff0d1a1a6435087492475497e35e80a6a4bb029c35c86bd0d1a1a4c3508745247748ec037525b814e0f3c35e92598f821d1292bc05f00c235c292ac1f70521494e1c5848f07a9494633a8502a49f00b4148524da436345211cc07f0471492e368812aa49303ac91f524780d6000c0955245a482029a91fd23f014d490e3e086d0a4831b443e086bca47f1a5c35f523d814e1b0417c871b8d321c6a91dc007079d48e603b807919d948de06d80d3186548d60268230a467176c526523180fa06848f3522f8fa21b32916c05d00760344915c06b2453029c8f5d1eb0d41489e3d886de9a8b351460983dd1a914896339820b0521488e1b781e6a4434844374521f8dfa1a5e34b86d3025547f68fe86f6a43b0704095521b8326482290cc7d10ded485e3e986daa42b08141485213887a140a908c7d10e81483e2158061038a029c35e86930e8a139c1e6520d8db6482e3e986baa41319d4903c07f02ed47a68f4818100fa31f2902c0ad0615480e36987b10df94806095806b23ff1b348fec7d10d411b1e3e986c6a3f71f943dc517d810645f28fcc6990dfd47de3f387a18fb21e828f8c6ff014e1a6436042398cea47c2119c233003a08e28fac07f23e147ce0fe824aa3e303ec0bd51ef85ea47b6053871723d71f4435c51e982fa05fc0c08cb518fa479e025809aa3cb10dc6f351e38406094a8f0d1590cbd477e00f80310461477633a91db80fe05ea8ecc5890bed475e31e83ad09be120a106c20d041e18b28eac63906a619ba34fc69f0f99474e1ac863d0d0947461cb8424a39f04140a951cd8f8a472e3ec8720a3931a348e3c75b0891471632783c70925470e31c83510cdd470632b8639069e19ba8d4c639235146fe1048032a37b142c31a844d0f0a1d9c238472b8fca1caa8ddc4e10d0946e624f91a4a36f16bc2fb51b589ba1a128d9c7650fb21e0a8c0c3210e4719e48c08722a36318c433151af89b61a128d6c3c722611d9e3e487668eef1f943bb51ab8eee1f943e151a98b4a19aa8d3c0e10615469631c85af0cd5468e24991a18ec61dbe3f2876ea33f1f24391519d86120c0406251698c42184c8b4519b86b21a128ccc2e70515465e26f83b508391cf61d080150e7a1f44345519589b6104420e51938a1246463e387c90f09463e31d8550a31b18d4226846ea3173aec1ef8eb2a3131bdc3e88716a30f02b405884faa30b1d1c8c1c7b10da51e4633c879123031f243ed4209840e0824316517f810619cc61d917d887a104a8bdc5f70bfe0b948bcc441018945de0e884faa2eb02ac05c81f48ce318e43385173817e07d28b8c7410fa21d6a27ecc2f095630ea27cc4fd018213e28b7c4e322db0d6c342516b8c4618548b4c35922cf138c3425165895e19e43bb87d58fca1f528b1c2e9051945861058288a2bf18c4330853f22bb1f143c7c7d90f1d456e26684b0a2b31f0c8abc7e50fc5455631886470cc5454e23084630065454610582e704b5453e26684e7229b1154257514b848a09ca32fc6310cbd) (ReplayFast.packedGroup 6 0x186411d834b0cea279a93ac4ed025d356e05f92fd039a097c1339301244608e4312861904760d2c0ae817703aa06dc060805b1ab64bac3d89305260e49d434392251aad4c1e0ea92e71c224bee2fa8e0e9a5f4bec69753058cea2c1a93ac25f04ce05740bb80c103aa356c059867b0cea19cc2dc868724ea37b2973c6d3036e016c273812e9ab74c146ab92e71ab54bf60e6825f04ce4c041b792fd260e34ec18292a2a60f0754982d27d1b2e366c2fa86871b394c0e689927d1a154c0606892ff81aa349297ed22302ba05dc0e681d5036e030405f805b25d61ec436986ef25da34ac697868725f717d469952ed836e02cc02d86750256079c07292eca4470cb49115275a4ea104a911c1cd0472016c33e8cbb01a20b6c911837f2576098c1b8889b25f308e40e68cbb06e2075466d92ef036e029c97ac6b90fa21c5c17d52238472488c626803703aa336c97782db039a32ec06881b700b602fc97980a70d721f4437486ad015a02cc33a92f502f205f40f3808725ef0dbc149830aa5eb08e40e68cbb01ea31fc0c28088a44708e40ea8cdb25de0b6c0e68cbb01a206dc02d80bf25e6029c35c87d10dd21a8494e8c7f007201ac12f8cbf24464b52979c07900ea331c978d2e118994bbe21b8cd0a5db05f40bc52bb865a3322911c17d039a08e40db8cbf1976488c95d52eb85aa07f403c86730d7e1bf4053824f0ab217742f991e51c211b7607581c100f20cb40b1870324861b72905c015014e482c34752158efe1c3a69fc6731a7e360c04092148e6307f41b686730e5a1cc43e0877f0df61b0412780a70ab210ec8f292e985ca17ca93ec20524f94b9e34385f51abd1b860e180770dc14b96119823725c70814162474b8e661d2a970c07d0ce60ac414646e186da058c398877f0dc1498693080a6a5bf013415a92db840a08c296cc6bb014d4836053920d02c54b5e17285f6a53f03440648d0f253e317295fc0e901ce33ac11c8cc2a573020427b52b7a5a60dca954c0df061549f63398081055a0a3a644c2eb0bf11f8e0be81e68f8f49f40f34765860a0b12390c05b01921c823a7c0370072322462492d519251c86043806d0e0b1a94358470381d604aa366c4cd08aa139c258455181c21542331c065258515460e691dd004200b411c807f0c4a18641a582e304aa1f8c06243ed81320b1a17cc07904f505de3128619254a0be411c834b256e4a941f682f90f8e1b3496b87050e9e4b641a681770e064a8411b86110c421544320863104764aa42ce86630f8a1f643908765072e19d43398b7f158a2d8418f83b30c162db4267846ea5534a9c13992c50f951c0e1378d2f06e24aa20bbc2f90d9a4a8495292d7046e08e431286190b1205dc05c80bf0696167c12a417785f24a9411c86250c320d2c3e386cd256e4a9417c83ed25ae1c1433e807f0cea05dc33d91dd01ea06d415a80e525b20d343a792a725521f2c3db8703052608e4193805b047609cc17783711976344c03c81c702564ae413f4705847201fc33e86250c3219cc0e691dd243600841a5823b09ee0b1417680e105c6031412a87e30b12169413987050e761f3c5c692a78c624afa3f1c5ed0bed1b363e382f900fe1b340e691dd243600b43f146cd87da2fdc17c8239197e1f1c03f92a5064e4adc02d867d0c4a18643a78d0b0c8203440dd834b047613dc16382c1253a0bb4644803901ce198c09587cb0d9a1edc3e887030d4209cc2ce806c8f8f0fb417c92a5256e4b6c3e392d9069a08e431286190ce60d2c95392dd1a7e0bc45a952dd80fe19f433d867505c60c2c05680df02ee49be8ee80f503691f1e17c823907da4b6c951807f254a19d43128619039a05dc90d81f103de0d2c953926f0f8e34fa96dc2f9254a4a8411892d78472189430c820306954b461788372a54301fc33e867b0cea006c028804d02f205ec0e681b48f8f0b8c18543ed8e9e19cc3e383ed15891f1e95b826d0e9e18c495f87c70f921cd4134821705f208e403f92a50ce6076c0e692d723ba486c01687e325464b4410f837315aa4a841bc8d82a5a30be403f8217039a486c8ee802d254e1f8e33e867305920b1c17082908e9f4a9417c92d906a219cc5c643eda56e089410f821b04da09a410b92a505f24b641a6863700b608e403f867d0c4a18643398641257e0fb43e187c7063a1f943e48b5314e22e143f1873506e603440de8365069613dc96e82c7253a32421f6d2b704da18dc95282f925b24afc3e387c90e6a1f0c3f287e30f961edc3a787c50fb21c843208225043e086c1348217069a016c11c807f064e184433a86250c4218643398321020a054c96d80d1255206f41b2834b16fe23245c285530aaa0e5c1f88b6125ba0fb405386bd0f821b4427b8cc701ce4a1227bc67325a10fb627b8689085e10e41f652dd8c4218442a98673119219d45bf827d0e121f4c35d859f014e2e2427b85e10d114b6e339837316a54b6611c92d78c4a18641a2528d80b603440dd81e70256490c37652718f621c32680c745079d32063b087330d6d0be668082f919020534679522581be0aec18542f999e60be40a78d00930b035467e42f999ca06f417c8cef0cfa19ec08281af19e64a941a6898525264b5467480df00fa0c9c96b833705c632dc912830b00ba4a34676923905261b4c16b81fb0f6249c296bd2b719d6)) (q (ReplayFast.packedGroup 6 0x331c0fe82810bbe31766718c558be626162fa858291131acc0eb8cb700ee074465d80d1017e02cc339828d25c20a4c62a8c4c8e630b6c0db921f0df61f04396836c8dfb478c62e86fd065a049431286190696277c19682db0d6606dc060805b04c6097c9008ce525fa33cc6778ce906f249f44c288890e6233b2900c25f04c60cb416d81b7018202fc02d867300ee480468a9301260607f41b6872d0e5e1f043d886fb2516093c6a48d32a403098c19681d125da48046e083791b594b9e9738b06a6170b3c06080bf0ce617cc2ac824d2313462417d53098522344a979c7d90f76183237ec36f18ba478c09286b30c4a1864196834b25e64bf437e89df240301dc16d81b7015a02fc02d826304be099c6d68d571c1e0c2c93e92250bea0a4c6cb8c771c2237e40fe80c9085e1c3693f827a8dfb01dc19682db036e02b405f805b03a21c0c36987b10dfa1c34900826304be3454981830b03fa4c16149827aa5fb340c0e88ce4a5e70cb4976d30525cf13d45824c5da3c6049431286191a1e07441a58d7d18ba35c4247929786c62c1291ec363260931768f18d0f03a235f494b80bf0d6633ac03b81b7018202cc02d86750ce631746b08291051a00c414984131ae612ac93383051aca034c168923ca4cf19d45a64c5da3c6343c0e88d7d0cea317469bcb4d09ea2d2a62ed1e31a1e0b5c0e88d7d252e07ac62e8d6506f235aa62ec6b319d601dc0db80ad0166016c069923d05260a5c14a8c5d24ce34da965cd7d0a0a35da95fc5051b4d4a7e14991e6a4eb016c12f803b00d5488e182837e8e331a9438c51e38d66076c09292cf03b1315601b8c549adb034413182cf1ab535262ac85f298ab060404346b3836e030405f80b30cea189430c8673047207540e68c55244635248f1834b253e35f468792f31ada35849518291052600b40188179082605f46b9807b24ea0dc49828d6525ce4b843d88c5d0d66021a93ad2f3253e079c94686ef257e1ec464686b3253a021c62e51e3839a4ae48f192ed259649d2976c07925d949d68f181cd24ea4ae4976cd130a0a364293ad1e3036e016c976927505ae029a93acd49244606dc02d86bd0f821b4493a52ed839a4c028f1d2b91a92488c0e681d5036e02b405f80b300b619d46958d9701a201e416b91e3014e1ae435e87d10f821ab437486d125da04ac1b7837101ca000c0738dad02f232b4185817d253a0a4c0438c76a3c707546ef842b1bf135269118c55039a07540db80c1017e02e4059805b0cea19cc1938d491afa34ac95c80d11b2e01e416b91e31aae00ec0fd92fd245a01ac35087d10e821a2c9848ded0826377c0188385071a096c00a8dcf0ab2049c1ee83d0a61310c46ef52fd9a9207541938c551afa478c6ab92b91b2e05740bb80c1017e02e405986750ce609b41298e0f006234fc2098e1123df16e46f64d4998aa07340db80c1017e02cc02d86750ce6352494f8d0f252e4bcc6b68d6125460a44149802d006208140bc84131a6e05f46b9807b25fa1f4c357808718ba4b846b2837105a209a48f752fd8d761bac053835f03cd35b662a929724464a7c0ae8177036e030405f805b0ce601e416b80a70d7a1f043a28d6d1ae616e46c085f30ab2494c6b852f3806e00e462e929d19194bae02d803d07d201b26b6cc55252e488c06080b300b619d433984131ae20e141c6848f079a0f746b64d499a924b2e21684371bad35266a4803b25961d143e086bd0e821f4435092b9039a06dc02d92f31a260344035826d25d6366c03d8d3f014e4be616f8d9ca5e74b2c3a287c10d7a07340db805b00f20b5c98080a69a934b2c3a287c10d7a0c9c0e681b700b6478c9798d0b00f20b5c06880a69a8b0304059805b0cea19cc6a684131a920e141c6848f1a8a0f32979d2b923c634ea965d2cb25d74ae419381cd036e030405f80b90166016c33a867304a600b40188179082605f46908d8d01a201e416b80a70d721f44374836303cd4b2e95c8327244605740bb80bf0172016c96585b904b215649298d8aa3c702fc05c91e2a5970c9c91180bf0172016c96592eb25e6156492991e31a914bce06080bf017219cc12d85f30406357a975c07b2572488c0e681b7018202fc33992f30be601ec95c805b0ab2494c68f92eb1b154bce6998d9d25d70b5c91652cb817e02e402d825304b2080c2ac92531bce34fc6a4826d1bc549561ee83cea48f156412a52238472075466d81cd1976141466b4d3f818202fc33985750be531560e681d5047206dc06080bf00b619cc9118c551976336c06882db25de34fc97980a70d7a1f0437d921f04be32fc93e8cc703fa093c2ac85f32595487e05f80b30ce647cc1259255198d34fe11c8c5505b6073465d80d12446189430c823b0696016c33e837f1992098c1b8888925f131560e68c551a7e03449398d149a7f315491182390c4a186411d834b02ba05dc0ea81b7018202fc02d921f04c6097c6d68d3f25d61ec49739304a43f488c0db82db1ab5480605f80b30ce647cc12592551a25356e02d8c850efe1bfc125800f000a480262ad22303aa06dc05f80b300b619cc6ad82db18aa4bf4642877f0dfe47cc12592551b2d321602d86a90daa491a62acd5b05b6488c0e681b7017e016c06880c918aa4a749708c851a26039c90f91f2a60f10ec8f252fd89d2356c91182390c4a) (q (ReplayFast.packedGroup 6 0x19ec30886750ce6188c0ec86f702fe060465680f31a3605049458483074e104c019842103ee479c00a8293071609ec6c6528b81e6048a656ccb50d0e32b268dc5df25721cc48f88d210dfa1acc91c81b7015a02fc05c8053009631849238c688def177c95c873123e2348437e86b3247206dc06080ad017e02e405986750ce634cc6898d2b248e1bdc68d925d871a104a92ac17d0bbe1acc05f80b90c42186410192d504aa4a4c2be80510b3e08da397c6b30bbe4ae491c8d21036e016c39891f1014e1afc3d8872f0d7a1f043a286fd015a02fc05c83cf0ab20964185832706de0db2923c05b014e1afc3d8872f0d7a1f043a286bb0fa61c241ee8387079e156412a825903ee0c9c13d92f706d948ee66d8cad18ee03ac0c18162a43f177c95c86b3241f05dc94d8d06880f16e42035201a59e365a8f8c2d725f147a635e87c10e8a0e14018805b07ba491c1e751e5864e094a690c731087210ac70047318e6210dc21591f08e63030433980bf0be615642ef8d3f0d664ae491c81b70166016c3988dfd07c247942244731818219cc05f85f30ab21acc2ef92b9247206dc059805b0cea0f8c8f291e90e6248041e983cf091e0e141c5841319a6073c6905201a47206dc3a287c10d7a029c16b84491b211cc602d80c1036e177c95c86b3247202fc33985f30ab20f8c90081d10e62365a900d1e900b603040db85df25721acc91c80bf0ce617cc2ac83e31a261cc616b80a70d861d2c39851e980b603040db85df25721acc91c80bf0ce617cc2ac83e30cea47a439887450f821af405382d709f2365a398c05b0cea0f3c1c584f90e6147c69678df8a3d3076c06081b70bbe4ae43599239017e19cc2f9855907c61bf405c84e503b214146c882d71a0209b46a88dbb066e4b0a8f2c6750ce61d7c3b087c10e661d1436183cf014e0e141c582d7082636328f1c50519f91d068e487409ba31a943af4d2f8b72101268ac2d70022004c0b484010501343e13783e31a03016c92e4731818202cc02d86750ce637b42098ddf070a0e343984cc98d0e365a65bc48f24f51bf637e85fa930b48ec6f384311be11bf637e85de91131ae405346fd9a7e17fa35ac59f0465177e35a81cf111202fc33986fd0d6a073c2ef80b300b632dc69580d11a0226146d68371261607dc0fe8cc8930b030433980bf0be6188430c89849a0332dc37e85df04c6099c97d8dac99930a446cb4cb7996e030405f86730dfa17cc2ac86b5039e1acc0db80b300b619d46808cc919ca03446878d15052200c40fb84130d8201ec67d4d15a47233b40fe86c09a1f10dc67c4cc99a0232dc06080bf0ce61bf42f985590d6a073c0db805b00ee332468792ff0d8210dc68f4d0f817e02cc33981f703fa4c22664c0c1017e19cc37e85f30c42186466485890b0533ce2fa8dfc9993034403b8d01196e1bf40db805b1992343c67980a706e24bd2687c0bf0ce602cc21b8da106e24c2c0fb81fd0522362a680c26304ce33ce37e86b5039e17646798d009a0b17d46824d019a5e3452679c6fd257e33262fa85051bf932de16d86b5039e22262ef92cb1a1d1bf637e86ff85be0b6c6c046fd8dfa1ad40e785df0d6606dc05f80b300b619cc37f8d811a0e34cc70891e500ee029c35c87d10d4222246ce8291040a49d46af48898d66341c03b81b700b6479405386bb0fa61c2436d80c1015a02cc33a867303fa09ec14991e902c6059c00884ab1be2104c6f3838d1ba20f749078e008dff1bf42ef86871afa1bfc21c8dde8dff1bfc6cb81fd0d66340c03b81b7018202cc02d86750ce6029c35d86bd0fa61f043848745050216e46f684131bbe0e141c6856b0e6349546e746ff8d66340c03b81b7018202fc059805b0cea19cc148803103ee08142098d571bda097c21a86c10ad6377a197c32f06521f5237bc6750ce61bda37ec6b5039e4c0237bcd210b7212ac5bf46b58bbe1bf435981b7017e02cc02d8673196e330c66d80770dee4bbc35a8cc70522081465f825f0dfe338c16e87310d82034c06492f119911bfe37e86b3196e177c66d80b3018219cc05f86b5198e0a446618205197e097c97786f700ee06dc02d85f30ab2317416d86c1a3e2093235ac6fd0bbe336c9778cc30dee1acc65b8077036e030405f805b0ce60b5435a8ce30be61564444824d0dfe1dfc36080a718bb035466b488984c6099c66485f519bd1ad637e85df0d0e336a2efc6fd0c4a186433981d70696330c35a826304ce332466f85f519c6177c12285db1619177e37e81d719861ad41318cc904ce337c2fa85df0c42186433985871711177e0eb86fd19861ad41318cc904ce337c2fa8ce30d6632dc12f8cbf24fa331c03b82db03a232ec06881b7018202cc02d86750ce616e42ef8cd3014e104c35e8cd719a20e143e083e11a011ad637e81d71986074465d8619018202fc31086730d6a0dc46648c5d0dee1acc65b807705b603440db805b11121bfc3bf86c1014e10bc21c8dd691130b6c1b1824a8d6b1bf40eb8cc30dee0b6c06080bf00b619cc35a824d0ab217cc67187318ad6334237bc0bf016619cc0fb81fd0522331a35ac05b0dfa075c66181d11976034439882db0dee1f4438b86b505f64aea35ac1d70dfa074465d80d10d6632dc03b8cc305b606dc02d86ff0efe1b0405386fb0f821c2c35a80c1017e188430c86731112) (ReplayFast.packedGroup 6 0x36b62208e009acb10ac6c8408da59e02326adc16124a1355e02d856b04be1b0263bc32d1ab52e265c48dd317f710a46eb4b89886210ac6f5473185a20b6c6b2456980b619cc6b88d8b1b420204174829104c607dc12645658cea058494c432981d60cb493d408d811a13a419484f78aca01dc0e185691c22377c21c82d900b6029c35c87d10eb611246fc4329811a13a470883291bbe10e404180771b2e13dc6be82dd0ad62e240e18730971313a46cb80d31b9e0b846d64731810613dc6be85691bbe1cc468082631b5915a62b48dde8e63377c04182e10d6615a61f08df8865313a4194856581aa37e2256c56b1711129e17092e0865313a46f6808d09d2384421a807700b6070c16f80a70d761f4c36d87090ea60ca495c87311b2d0ca604684e91c2210d403b81c300b60b7c05386bb0fa61c246be83291b2e16e40fe8280865313a46be808d1c2210d403b81c300b60b7c05384a7095a31dc6d6826301020b7c05386bd0f821bec5fd867323da0a4c14781f7040a1b041258d570ad2159419482a30fa931de04086b90fa21ab427480770ce60b84970828d18ee0a4c68751ef80b647a605386b90fa21d6c8f3c3e1089145c63438e009bc70e3406f84249a4334842094dcf81a6032406a8d911b4e4b846384d0f806e022a2efc34b02860d0a2ddc2e30bf5023633a867309d20234041843f0826377c1c2838d1b9e00f41ee8df900ee016c06a842b0b760b2c17282eb1b5a35f413181c30bbd16ee21580d50ce617cc2ac844922e24622197c0d30862343a046c4e91bda129c2568bfb00ee016c6fc80d50852023416582e505d60ba46d68d7d1b2e098c0fe81c3014e1aec35e87d30f821c2437d91ed050247cc14c85bb065d02362748ded1bf210a46f1808d1b2e070c8f34df584c637d28f3c4e9239237b20afc42900b60e2c0af51c98ce617cc2ac842901aa01dc02d82d7014e1aec35e87d30f821b6c38487451a2a377c8c4c05b02bf0f841e7408d8ce613a46fc80d500ee058402d867d010213dc14682911afa0a4c0118205018a355c183825f1b5a0b2416791ed011a057c48c4de389d237b46f18df89beb46248f94de389d2377c1f080b70852035403b805b03861acc6cb8d5f85ae353605391c90d711ace02d867309ee0a446be820505b61acc6ab4c6381a6032463145df8bbe029a6a2c1fd04c61b0269fc00300d934be33d84209a4300940624d1b810219cc1748291006219d421f84129a17016c3398d8d1bd6020427b82e901aa0a441f08d73040a0b6c6a686b3814e097c01d85df8d7a1a9403741618d66058406a8cfd02c203542ef8dd698d338442478ce28bbf177c63481d102c2035462ece010d0e37e22efcc6903a2073c0b080d518ba177c33a8df91993123c5b845df98d2073c0b08c5d0bbe34fc0e880d5019237e46388dfd0956123c1f18deb16b2105c1fb4c69a6020582397c00700d91bde34391ee8d871b0c053416182c21bdc0e8872f0df931363438dde8e5f1acc2ef92b92472058437b8c4d036e016c0e8872f014e1ae43e8875b1a7e378c6eb83eb0891313616b92b91b151bde96786f68e633454697472f9bbe10b46eb46fd9bbe1a1c6f346f782c2377c68f85051bad058669087310dfa1acc2ef92b9247206dc05c805b23e2029c35d87d30db61c2437b8161039e0744634816318b2003c07480eb04f631fc149872f246232fc14d8c4c993748e40b480eb259931a60be86b30bbe4ae491c8d21036e016c39891f1014e1bdc0b081d1039e1af43e087450d761f4c38486db0dfa31646348c9b1a36342c6a2829304f633240fd8cbe9a8b030405680b30cf619d433992949a374b54685d23b0d0e31f264dc085030648ec3438cb498d302e405f80ad036e177c35992b924721bf4690873123e2016c05386f702c2073c0e88c59248e1af43e087450d761f4c38480c1016619ec33a86730e5e326c6858cc90526479c634925d0841332635985df257248e413d827f03f6357c6ab85b91a89326e2ef87310d664ae491c8d21036e016c8f880a70dee058401b8c9b07c2052c6fa4c9b8d66177c95c92391a4206dc02d873123e247aa62cccc91b391cbe3128619258605241a246f79a421cc42ef86b3018202fc05c80b30cea19cc90f841323d20e3467a41618dee058435985df257248e469081b700b61cc48f880a70d761f4c38486db02c6004400780eb04f60a4c39783e11bea335c0a080e9194d1bde2ef92b91b22344c96785051b2d058635985df257248e469081b700b61cc48f880a70d761f4c38486db0dfa02b405f80b9016605f40b086f7252631649238169001e03a413d8c9b0526013c04d4c599a2605fc64846f782c205f435985df257248e469081b700b61cc48f880a70d761f4c38486db0dfa02b40598c5924aa05a437b8011001e346c13d829301361cbc1f08c7098b305f435985df257248e469081b700b61cc48f880a70d721f4435086fd1b22344c1f0818118c24b5469d803b00d905860be86b30bbe4ae491c8d21036e016c39891f1014e1aec3e987090dfa0bb492a86f702c2001401d874f1a76316494f827a82c319d427c81609a17331c6268cbf23ce07ec9824cad80b604b237bc1811a26342c0fd829b04f505863988d210d66177c95c9239036e016c8f880a702c205f435d87d30e121a3c06080b90166)))) (q (q (ReplayFast.packedGroup 6 0x1506077813d1b4d03be077842b085e31b42b28de685330cb458340f184c627da077c13d0bf61acc09e808d00ee016c3a780ef25721d4c168843f0386374c6898d8a81df070c359874f0bb204f4046807700b619d433982d1014e1ae435d87d10fa61a8436d87090bfe16242b48b7f1a7e05a41f3800f01e203bc13d8299052a1c5c5be85190c9215b43cc879b0fca1f643c687bb0a8218345bd8bf70a9e2fe238bd2471ae115a609e807700b61acc3a782d1014e1af43e086fb0e2e362c33982e90be615642b44717811a01dc02d8673016e030c0e18d7105b6098c05386b90d7a1f443e087170df647b417d8293247a0a3419391f31b151d3e09e8da08d6704f42fd813d0d661d4c0e1874e8ea719cc90f474f87c201dc02d874f05ae029c35c86bb0fa21f4c35086db1a7d1d3e09e87310e9e1acc1f0807700b619cc053875305d23524646475380ee016c05386bb0fa61b6c35c87d10d4202346b0826300de000c0b4474f827a360c68d87528d6704f42fd81c307c201dc02d8d5f087e1d3c95c813d011a01dc02d8d831b1a0b44359474f827a17ec0e1843f0e9e1d4e09e808d00ee016c3988d0b0d67029c1c586b28e9f0f8403b805b1abd04f60b0813d0dfa375c37e8427086e13de33a84ff1bf104f60e1813d0e9e375a09ec74f027a0b8c95c807709ee1d4c6958077027a4ae4171874f09ee45c43a9c05b0ce617cc2fa8d910ab24a7c6fe82d707c6496a27bc74f027a4ae403b805b1976347c8f880a70d761f4c3a9874f1a3e04f495c808d00ee345427b843d1b5a101c6f54d1f888237e265dc74f027a4ae4046805b19761d3c8b84cf3a572364265dc077087e37ac6c8838b05ae029c359c6b30d751d3e0e18cbb0e9e33cc6ad8dde99e71d3c65d813d05c6019404681610cea141469d8d1e8e9f32ec3a78cf31a5704f495c81610cea140c27bc4f71b2d33ce1f0813d05c64ae42fa8d5b011a19d43398d97239234ac6f6474f99e632ec09e82e300ca02340b086751a761394343874e9b0f01f4041842099e704f41718cbb0ce617cc2ac92b900ca02340b0867519e634ee07088b9018933ce03b805b0a0a33cc64680a69a5722e45ad8413074a0fda203c38b080d32d633a8cb4997f123c0964cbb827a4ae465d8cbf011a19d43398de70d0e362c5bf85b91bbe10f46e94cbf838604f495c8cbb23e232fa68ad2b9240132fe03b805b014e1aec3e986db0d721f4435083e1011a32fa65dc13d2572023403b805b087e070c65d8d8b1ba60b5c689c0a70d761f4c36d87090ea6345265dc07700b6344c05382d7027a4ae465d8d869a2732ec2208dc107c213b49664cbb888202c409e82e325720194046807700b632ec05385ed0bea096412a83370406494416b86751b36331c69d848f04da288a679c2d71a2532ee679813d07c20b8c032808d00ee058435d8c8d0fa6156436d8259066e32ec1bc81f502fa059a65dcd2b1976123c9664cf3827a4ae403b805b19e6029c282925185ae365a679c13d05c6019402d86bd0f821b44646855904b20c9c19b85050e06336a646c6bd0f821d1435d87d30db64b0c8c446fd884e10ac9288c6c827b058433a813d084e140c64693071c2210e437e4c8d884e315209ecc8d027a356c04686750c4218642208dad1bae35dc2c392ca991b33cc62a8c8d19e6315409e808d0cea188430c85870dfa3804965c56b16f933ce09e8cf318b9345668a840299e7070c09e807700b610fc6f58d771bae0e2c16d80a70d7a1f043a28e0f079e0f8c6794e0f8ac233ca6bec7d30ea5355e04082e1018904f6967813c98db10b46ef413d98da04f462a86fc9a7f023403b805b197f34fc0b44cb589da2dc2360c05b014e1ae43e886a100de00143604c9b860e0312636c13d011a016c63686fc991b35f43438d8098db070c21380c3016e01dc339843f1ba635c416d80a70d721aec3e887d30d5a1b6c38487530806001c68a8d8b094e0a346368293011504f609e8c550dfe10ac03b805b038647a23a7ce110a0a34ca359c7d30ea6100a09ec3e108560bb403b805b0386383c37f80a70d721aec35e87d10fa61f0435086db0e8a4b84359874f027a01b40038039231232d42b58c8c8e9f02f4046815d02c2016c33e867b0c4a1864965813b068604fc03681af00761d3a359c0770386016c05386bb0fa61b6c06180b7011a05743398c9b18d21acc93e8291091e32fc0fb8d5719854b8635e87c10e8a1ae43e886a107c210ac95dc05b25754b3602d86bb0d7a1f4c3e086db0e8a4b0c1e64e0f887e070c215807700b619ec70780a705ae0b6c6b084a70841383e1f0842b011a058402d86750d761af43e987c10db61d1496183cd231217d466f92cd07f22d6a66fccdf0ac235f42478cc299bf383c2478cdea59b02f43128619259604ec0a38342a597070c03b80e502d14b0e0e1808d00ee00440b452bf814e490409652bb80da001c1e6529f870a0e2c6f592958cea19cc949c08308254a2e0428420a4bb019417180c4a4ab31c42538d90a43f0bac90f4dcb810619d4339843d08260e341c28c5500ee016c6bb8da71b9607f4131803d07ba01bc35087d10d16005407480eb194e335c09f8dba98ab188430c867318a9491e02d85590d82098c6d04329838601dc194523b8882379a397c05b0e5d487e2f98dcf8aea17fa62ac2e518a9) (ReplayFast.packedGroup 6 0x10046d18d7324da328a27bc7bb1aee329c9368da68803109c0778731011a11042b287bb09ed05de04684410aca1eec2138cef19f633f467c82d109ed03be07781610cf619d4339840102ee4ae41718c710d3a020c2098de324b905de0bb80ef0dfe10040b086750d1a31c428182e1189a02342b2867500fe05840bd80e50472016c6ce8e110e2e01e498386d30f621afc5ef80a682ef10040b086750a0603bc200808d02c219d433981770106104c01791dd0df905de07786ff080202340bb8161130a2fe463882e118b201e437b867500fe05840bd80e5047202342b28ce318d23604196927b17bf03440648bde98e319f433d867518e11a76046920e8d2701e493d440188021a4c06180b7011a05dc0b086750ce636b421e8cfd1bd605ec2dc802d05223642349c0ef18ba100621380bd016e03bc046816100b619d406a84010d3a159463e92b923e21a3411c817b005a03946c58cd100f2029c96486bd064e1a4a63ec08d08021a742b280ef0dfe31f234ec0c3016e02340bb923b087a1a742dc8dd298fb035421380c3016e058402d86750ce61a3411c817b005a03941488d8b1ae2334403c832d247d1c5e02d8ce318fa360234bc427018602dc02d87171ac2331c03d832d014e4904942468d811a33e2200c0c3017a02dc077808d02ee058433a8673080208e40bd802d01ea0a448f8856904aa156434b843d0d1a31461f080d5084e030c05b805b027a1c5c6518079007247aa34bc0ef18a210022b4c0c30ce602dc33a816102f600b414880e5047202340bb8c51087a15a4346c1c719c6334c2dc8cc68ad347c406a8427011a05dc02d86970d1a01e405386bd0f821b442b4805b0ad6338c63ec32d02551a5e06a8427018602dc02d813d1be235cc38b869719a531460618673016e19d40b0817b005a0a448f883e101aa109c046805b0aca316403c8d4c97bf34cc90d8c7c971313b45ef469780f207f419686968d1b36742b58d6088030f8406a8427011a05dc02d8d0705be100495c9239253610f45c44401811a341c16f83e101aa109c0bb8ceb0ad61a3494d843d08011a36046805b24fa129c6748c5104be1a325fcc08d0dfb341c200c6871a0503be07786fd18aa356c20046fd8cf6361a200c08d00ca058492e919d01c20c1c96e8d0323c63392077c0ef011a19d437e840119fa347c11c8cc919ad1bf604684410aca109c05e80b70f760b940b0805b0cea1a7467c807905ae08e40bd80a719a2039435e87c10da204ac5fc832d1ae110060468441087e03bc33a840119f637b411c8cc919a5100620092b9011a11042b28427017a02dc3dd82e502c2016c33a86fd047205ec01680e504aa15640af813d0e8e0b5c3d88d97198e1b4c65f46fd88024ae404684410aca109c3dd8ced05ae13da200c08d0882159421f8427016e1eec17281610cea10046b9871719f637b416d80790df9100604684410aca109c05b82e502c219d43398401047205ec0168291191a0b5c16d8d60991b0e2c03d83e10f76016c09e80a70d7a1f042fa874519be0f32200c08d0882159421387bb19d60b6c09e85611a0903be3dd82e5011a058433e867b0cea10040778cfd18e301fc904817b004203d4636cc6d018903be3dd8401011a058433e867b0cea03bc6388cf900fe48240bd925d01ea31b2638c7bb08023152077c7bb080203bc16b8079011a016c21583e11ab62e262b28d4c8f7702340b080d1019203546928c71243633f2200c08d0882159421f8427017a02dc07782d700f2058402d8675014e1af43e086d108022fe45c48cfd1a3e08e40bd87bb19ad2fe6046816100b619d467c823902f6334401680e502560c9c9644b89811a058402d867509ee33ec6f6823902f6334c3ddc0e5197d1006077807905ae02342208565084e016c05386bb0fa61a3c21f80b708021eec6bb8b891bd5100603c808d02ee058402d867519f235c46e9817b03fa100407280f5002a00e464f47bb811a11042b2843f084e02dc0b0867509ee33ec6f68d730dfb08e40bd8cd301ca0cb465b40ef85ca02340b0867d0cf619d407787bb2572364467686fd00fe48240bd80f517f24974636c0df01c206d25fcc08d19da08e4663867500fe05840bd80f5192200e40bb805b087e110438b8d970d3a10041f0848f00da0f345fbd2110d411eee62a80ef05ca023405b843f08821eec34e87170aca0b6c5c4c07b084e023402d80a70d7a1f043a284f719fa347c707823924a6335a34ec08d02c219d43398cf90d3a362a3ddc08d02c219d43398ceb0d3a358238bc08d02c219d43398cfb1b1a1a76927817a8acb071c0e58cdb0472340a27bc07b23dd04f602d807b0d3a057a077c0c901aa4952046c161011a03bc06980c901aa04f433a86731b4e380492a868716fe37e42dc8deb087a13da09ec0ef01aa032406980c7011a058433a8da718e20b9403e88b5018a347c0468cb481df03bc2b240f186e22d32077c71701de375c09e80f1084e1d4c0778431086e37ac6e58df88e9f48f493347178aca03c43598d651b151ace68d8b888a83016c6fa40f18aca03bc0e1807700b6150407882d1014e1aec3e987090db633cc077813d011a01dc33a88b902d2059c00780e902fa09ec1498297052a329c6388d510ea60144058809a8ad3492c6c04565827a17ea078c54101de023433a80f11aed)) (q (ReplayFast.packedGroup 6 0xa5c9518c1a814f0234617817704f64ae427b867d06fe03c403d8239011a307c9398c07181e01740e3837107fe300c07384fd03aa30ec21980a70d7a1f04368812b025a0c9c273874e89fb023411c8c0700ba01ec33a920902fa079c37787b10d7e029c21384330a0630ea1ffc08d1836307c33e929d17fe0b1414b8a6284f7023461780f102ee08e43128619069619f41bf874f02ba4a941ff807b0e6208e413d807f011a19d460b8c1f24e6301c607832d038e0dc405386b90d7a1f443e086e90da205ec60180f50fc605e20bdc0e7025505de0bb82e325720194078823900fe023433a86250c3213f40e6921b01c248240bd8c71032200b421392c904aa0d141bc8551061615d414991f1185630bc6038c3317fe300c030807b038e033c01f869689fb05dc078808d185e13f4621808d2572306c21a82d70472301c02e8c0f037a01ec2b480a70d761f4c347808d0472301c02e807b00fe19d43438c3b03aa05ec95e8c2b01ca03d4609838b180607ec022801489fb023460781bd00f60b8c95c806500fe19d433985f50e2e15642f98255018200b40bd417781e205dc0e6921b1a5d129e0468c2282ef03c411c86250c320d2c0bb427f844a457a13dc05d00be330a0bbc15d254a08e403f808d182e30bc6078c0700be0b6c03d81bd065a05dc62184350b72306c951927d094e0a4c6098bff0196010434b417780f6017c046867305ca30cc2b48429014e1af43e086fb02ee093c0fb81fd0522306a0bbc08d0bea30fc2b08c2a81e3259c13d86c101e24ae4046867d0cea307c2fd870f02ee27dc5a682f114d60b04101827e82ef02340bb84fc8e1f03c413f801d257234bc06e807d011a307c032867d0cea0bac13f820318260b0414a809b14d607ac8bc84fc84ff0bac0328dcf04a909ee36080f1257209ec8f88967257248e40468c2f18560e2c0468c430b7210d407082e3130a0c2c149827f0e1e1dfc3ab840484f7023461780f10d8209ec4b34611839e031213dc753011a30ac697838b011a30ac61985f5187e0f7c03082d701c20b8c95c92390c2219d43108673130a0c2c91282931826154c0fd827b0e161f043a283cf0ab217cc22084fd13ee163c5bd4985811a0de4611496781e2023495c8c1a8f7704d408146c1a59e1b023a9c43117f51c5e0468c1b0ad230cc6158c3f05ae10a4030838b07be496a36dd27f050103c607886f68d6702048b1441385d217ca14cc25d23d903c620985fb082603c439881c300ee1acc92b870905d219cc0408291040a0a34149808d182e48dc94091ec81e31b6c07881cf03a20a62078d2cf0cfa104c1bf80f08db7023436d8c2e8e13023460f46ff8d7e029a078c08d0cea307c60784fd01e11b6e20986da8dfb10a493b46db8e62070c03b808d182e30cc60d8c1f00be036c21481fd014e1aec3e986db0e1209ec1498297052a2ffc609807d009a1bf491880dd1806026c074817d02c51bf633a92990d811bde0468c0a8dbb085401946d38196498a365c05f0db91b0604692908d3b023462144138826129c6974697a4c2022a256c95306c6259a14cc6250c320d2c0468675182e301c27e829888271594209808d0c4218643398c17185e310c2dc8587095a30aa209c41318a91a360468c3a8ad3023460780d9186515960468c1a882711040468c3b011a13f465a44018f621b2a0bbc4410ea503be02d80a700b61af43e086d123ca04aa046c0ef02ee02342fd8161887e1d4a046c67502ee02340b0840124261592200c0ef0e6202342098da119f235c406982390801104e07781770e621a3433986750106058434b817b005e104c2b4843d18b91a5e398868d011a016c6838cef19d649a421c80d304c61a5c94a838d19ea0f7436086990016093234bc43d17f11a36046816100b610fc68d9295005e0e348ee8cf519de33e46759239007a0f74069826300de1a843e886b9014e10ac67e432f85260bda0bbc17701de17ea0bbc0ef02ee1d4c0778177065e1a3411c869d0e6236846b886d308031bdc668432f82ee03bc3a98177065e08e436980ef0d3a189430c87310696100417486971b4635cc66986f784c631da369c08d02c219d428185648d3b058406880d3249a318a34bc38b086201ec398867500fe05840bd80e50472016c05386b90d761af43e887d30f821a8434786d10df61a5c34e8cc324f204b234ec67500fe05840bd80f501ca08e402d81fd002a00e46498c7f04c60cb48f946978cea01fc0b0817b01ea360c648926d1ac1100633a807f02c205ec010802d047219cc2f980c50522156406385030e6202342b284011b4635cc6698ded04c6123c19689e48803016c03d8431027a36446bb8d451b4d0cbe0bb808d19f603bc0468cef02c219d4281808d086201ec16880d300b6159405386b90fa21d6c8f38cfc82ef03bc046816100b619d433980b7017a030c21384410f7615940bb823902f600b407280f5052213dc1978da11ba6334464f807b014e1ae435e87d10f821a84368926d025647946b8432f81de030c33980b70cea05840bb817b005a0a4427b80f5011a11042b280bd080209542ac8575065d13de16b82d11b050cbe6288dfd1b2237ac6d38079065d10060618673016e19d40b080ef02ee05ec016829101ea039411c808d088215943dd842700b61cc434b8079014e1ae43e886a109ee) (q (ReplayFast.packedGroup 6 0x374e04c84249b47136c320851f082213046d185c89b9f117c6e5c3b5091136b6276850a9b4f0ecc2454da38bb213943444da18f721e942e04d9d8f8a357a6cdc3b50aa9364627284c29b1b35b42384d8b8a3e17226c1c4db082213026c0c523006535de32091b10f86455c6b9c6891ae317642fb44b389d212ca6b6c76b0f9a46c26b2c44f0ef635863b384709abf19048d84d5b8f8a46c26a8c3970a79352609084889a8b148c29080329a1f13546874d3fa3a211ba69dc45f0981326e17f8c9a99eb133c67a4d33823a12120c6c10f031934be0a681ae9a57147c2a94d25860a17ea68fc2050515345603d807919f9344e96391b09a1f01dc03a818b83c6062a685c6cd1a07340c3bd4d0583b60df2681d2b3236133f628a85c099eb113c25a4cf3a4be002c1264cef80fa03740624ce9803608c2672c4db098d1ea62b7879d0f51338e028823699bf0e2c1f18cdb879e2fdc03747c980ba123c3e491850261335e01f805d019633440bd8cd3a45e1ab2668c185010d332631d8236998f14942e44cc3807a0f741e78cbf97ee01b265dc1d301f605ca65bc1c7065a04aa021c0cf0086022a65ac173240e04042604cad8d4201ba653c03b00dd189629686249947128c27d4c9f80f20b5c90646db80f20b5c36d4c9387c6158403891fd0499324619684fd2406092a646c1f924ea31fe8fe824a98fb1c8c1914c7186ea1a12628c03707ce3142634c03703020222631c51f231d317626687aa98b30b941854c55885e3532308c0630c2131463ec806c989b070c0b14c43857a1a1261fc387079930ee2f480c4986f147c2e74c338d921ac2617c6c7022530ae3588088984f00dc0354c2389be121260fc031046d306e901824e982f460c34a4c13857e1a12607c32706a9302e3c486c30d421d2c03780070799301e31c86849807123c0984bff804608c25fdc71b05f52fe626f868497bf0e1c1e74a91809a037415f8985834a026a4b3c7910a8922261d79169231d1f962a783bc8fc71dd43064391822611ac250438f87220e3c31647e180d61f7e8ff87528fbb10bc22447db8f7e1e1c28447d98d4649ac04447d789c60d260d2868486830d0430f834881df0194077469780ea1a5a09ec4310279150616785408d33018434c47d3837648b2203c07b080d0ca616d83288fa3018494447c98866494a390c0750e4105ee0dd817a8f8306ec65647bd837635b23dbc42b23111ed603a8d0e8f67014411847ad8cea45fa037c05b00dd01ae02d806a80e3016c038406d80b601b2039c05b00e5150e31985428a8b18cc2a2416380ee058a125c05f0495022e03a808a84fb01e413e416580ee05920b4c07702d10f4603083d0879f01841e7408780ea021a202c07b08090f3603083cc87ab01841ea43d380c20f4a0b3c07702cd093e02f824e849b017c126413180ba04c2096c05d025904be02e812e82570174095440380f6100a044c07501110c8e31b8322864318dc19043258c6e0c92239c63508e511de31a847688eb18d423a44718c6a11c218fc637063d0a0603c828088df18d423745478c66151a29ec6330a7914fe319853e8ee71f243b9474d8f921d323d3c7d90f791c4e3ec87128dc71f6437146918f821a4237ac7c10de91b263e086c88f131f44444468b8fa21a2a3a8c7d10f591cee3e887508e731cec39c47298e761ca238ac73b0e291b9e39d86e68f0f1e243c3477d8f121df23bac7890ee91dae3c4876a8dcb1e2437247a58f6e1e923cec7b70f391e4e3db87928f3f1f943d347998fca1e7a3acc7e50f311cce39987588f631ccc3da47618e661d823bfc77f0f651bbe3d886ee8d371f4c34d468f8fa61a3a39fc7d30e7d1bce3e986f28cf31f8433c47bf8fbe19e23dec7d70cf11ee63ee86788f571f6c33c460d8f7e18323d4c7bd0c191e9e3dc860c8baf1e9c2eb47598f56175a34dc7a90bad005634d80148d2b1a5400a46918d220052347c68f00291a2e34580148d77034402d86ba8373016c0dc80d304c600e40bf86ba8ea703ac02e921c8d5f06e4357474f80ca4b223a2c0812331154e31d855284a7019412945cb8ce6172a12dc06504b5095e032825684ab019412a425980ca0962148c08105210a26040828885170204145428d81020a32398c08122c10a3e040828e8cd718e433544858c7a1212261c6750985173e33985ce898b19d426244c78cea131a260c675098104ee031813a813701f404d45578c76155a2aac63b0aa9122e31e848a890f18f424344838c7a120a244c63d0911173633985cc8b9319cc2e4466d8c7219b2337c6390cdd05d603f817482e701fc0b9417980fe05e2264c67509911cb632a91a88e2f01948a8470f811a30da381c08d18651bf60468c2a8df7023461346df811a305a36cc08d18251b460468c068d83023460146bf811a2ffa35ec08d187d1aee3e3806a8d730a4c11846af80ee03a40bf81628c4b14ac019456981a649b20d6c357058106ae0d686830355154616880d706e20bd227ec1c300be0cb438144f783a214021b6d2710dbd09ee16d805f03860db413d91f287ff1a0c1bd427b8df61f04396423989da2a420bbc7330eb103c63e886d8814f05dc078808d014e30bc03d81cd241206440be921b0472023460f8c0725062ffc60182d100ba071c01f827b010e1abc3e986bb0dfa30ca13dc08d0526) (ReplayFast.packedGroup 6 0x9400b91bd267238aa8d0c4d3089a47148d09170a37b204403188e502a2134c47381db2379204683d934b00c605440f8849f03be480c87983e1102223929a7c3e107ce16a41de90e2a69741ec24f8063269623940a881f110214d2e012801726964d3699c8e94a697077c1ec8e969c5738ac9a4c3e107ce3dfa715ce2d07b238aa9a3c3e107ce438a9a2c56122194d0e32b834f0cd94d0699f913307d63ad299fc3e107be3b2298dcec307c244b283dd20320f5092693a86a104921e2283dc1df00ca005c0118ec3214e44b41f0907b04be099c836931b22854cf6269846ea0f741ec414533ba4063ad299cc5a90779330e1c38cc2a0f716bc1fc503f80ca39f481f826920f5077e90181dea66f097412f8e8ea66b4afc18f533386b244d20efc1df22754cbe1a8932d865a2242993c351264723641b18890a40702f48ccc0b90a0145261279203026144d633a91aea15f44d4856909b0aba42ba89ad1492266157c89a51498ac215ac8a441df83be02e405e85010cd244020efc065093e127499783530cce0d440a6814f26464cb48cc81df0b0a1764326933283bf4c9c0ef53338d121fb43c3850909a60d8c46a519980ca223c448889309a6192c2c285090bb246643c0532d8ab2077c122888f265a2242997c0b9017a1404879849d0cda18fc32a932f26620f1c4605331893e2282408c811021e21a2997c0b9017a1404032890311ea134c284878122ae1a242b5855d215946a632b866c9d270974749509d86b60264164504986b646a27d6d03f04ce39ba7b5c26304be41220efc06503be23b447d89031126134c22686530a121e0c3c292ab0ee611bc24983db07ba3a0a0efc06500c64cbc47387fb112223642ca90111f5a42747b581e503be039c1e2835f23e54cbe99788e5265b134c9968508a65f01942ca83c721394cb622687830f0a472c955877308de47141cb888b10d20c3c18f932b842e08942ab88eaa653097c75f532791f6224c26985090f0a1dcc481844d0ca60cb424a532580ca4c82991c065106620a441784d3089a14243c1878525561dcc8c691c5073a20dc41a93218a3a160a98fc017004608da3f1c64f0fc6471298ec44d238a14243b78780a63716a411b52818d024a0295dc6a70e8e0f8495d46998d32093298cc6270c56085298bc1f9262b0b741265313816202bc2f944bb8976476a988c20d04a51d5e20285e50efe1d5a987c4ab02d14c361ca862ca61709f438887b10bc94c263dc87a50b7914c6319871f0e521e7c3e785310cbd4c1e032825500520312982c7c50f1e14f2981d2bf06414c063048322a5eb0e7494dc5150a79180e301860525354b7620884228b4714742d152c7899a13a425752b186b6026416250eba1d63a8c1ee90f6a4371d9405a48cb820a0c8a05ac0b511a218c444288452562455496384d3099a22ac459d2851171132631884d51a2502d642288852436006401492f5016a19b42d288c50b5222fc11a88270446091481e40b5816e02d432a84c925ba13e445988c509da232c2f985db221d4bfe3b78494a5bb020c04092dca5fb137c21045a38b46463a97dc2230a8d4be6041807f09ba131297bc6550cd94bd605a802904a5132605b80b3010601fc30e850109914836906850aa5e3305c0bd52ef8c1a4bb63b5846ea3a713848e952e189c6108296ec61b0b9d36763d38d9ca59f179c2fc52cd875e463a7a8c7a70f8a4a9a7a4cf511e92060476d52cb86421ca43e791b0a59301f400c8081005208dc16352c38a7e4afe3c98724a437486c422876586ae1d9295ac30f0641486e1a988d1110a486c1ac9155257a1f1495a88aaa57b01f403f84e1023a06ca95ad2b10c62134c3d3521ba56218c440784d524354ac604180810ba617544658c37117d4a9631d8684a53f145429f529d889e11c2942c08300fe1364942529b88e24a4619092898e521db2942c45f098d4a0e00c802904614a0666482c6a4ff1ee43c9853c99bf10c466f527d858e49e600c8029046d1d9603e80810ec949de34192b4a4ab1ca492a5273871647f2938c4e9096149b601b806d0e0a1ed2934c1f106f9499e0878864a4c706140bf8efc9ac335843d5525b9bea11ba92ac7cf0cbd3c2e0c18f0aa4a70b9c1058254a4a30fa413685391421493e8ff812aa49b0b8c922524b8c02181c24942118422084c316524780f20b34958524584060952345c05f03f21a2a920c0e106f20c2a219c07b08661e2291ec0d301aa412a91dc0e124730744062523185c20ab4916c2050511487e8ae865ea43b14542a2521ba58e455265fccbf079900560bb8014a42703747714dd19ba21122907c2970ad21c14043520d8f0e1efa904c0e701d63b3a900c0ff23b547f634786a2a3e7017495f51f180aa153c11b51ef80aa00ca8f3c52723cb196431651e386060d5c04882c4a3bb074c07d813aa3a306ec922812ea393134c28487830f0a4aac959847708e20f6c301865e8e6b467c39a51a989c602640da5199a2ae1a228c4c1db0a1545fe3c991798a2614fa8b8c44d08e145b63ac878ca2c71e1c3f651618cae16a4336515181ea05ca708c45f0905383e33a86849c0318e48b64dfd8c421a126fcc30f0e520c7a6fac76b0f7d37c62748ded899a142a6f5c4d908be121268ac5d11a29379e31887a69bc7117c2444ddf8ce61a126ebc5ab231d))))) (q (q (q (ReplayFast.packedGroup 6 0x1d560338f790eaa052c03390fe8eab018c0ac83d7024e128424080670d6f43bc283c3dd21c911e601280170fc9100641c91c9105d019e1eb812703be019c74b934721e210047bb84810941100603381df1d2e4d1c1f580631f620194841844701ce201c74b90f500ca420c93a90530533153c98f406783be018c28380671e8a0a647e0406787ae049c22381df1c36141c43c84a1029e0fac22280bd017210047158f8b1f1a3d4c23c847f09f6128c40980670022000c0758f4b097a3e14201875502ee1a9435b890b01123b7a033cf53037601947b18059002e008c4118edf1bb249d44858f5b00ce153c11a90491001376603288071ec5242e0328f63002e008c035927504c63d6c7b7854f057608d2411c075006e022435886ad0d4a490c3c4806b048204aa409c17d10263b7c0c08f4b097a1082409c0b90042105c0b98ce488030f5c093844703be386c2838879094211ac0a783e70172008401c80e7053240b488b81bb08f211fc3fc8f31080205f40bf8ff9082e13040ba440180ca426c01c80bb02261b2420086ed0d4e079c93a856906de419491290d48ff306143fc42999c360f5c093844703be141c43c84a10c7a053c1f383eb053202f405c84fb09b21a1422f84d909120ed44858813082e208a409c421097a10444098815902a3f440c18f06902b06140bf8ef89027205c4098815254e14542e893049217208c25e8417035521e61f383eb07ae02f405c806500c6009400b931b225e44547df90991f1213ec0738deb077a153c8319275100f1a849178cb68a0f052470d83e707d6077c2228447024e01940318059029a3efc84c902b0a0e21e440387fb1c4921e605e80b9029a4c6c27d81df09b6376c14c8684900f01940a690991bb2018c7df9115020a201c3b887c5254e21fc41d83210e4e1ca43b58679231a23f408e83b5102e242c0f185d511c60d5c42b483b8c1618142494807837604148e592ab0f4e46344038325064249d41878313249d201e435811d076a201c43c81e30baa219c1ab883aa2974c14953507b8836310a6e5c4df1b953a4632086889ca710442e44e4d857a0c2a712c32d05b6474270dc1df2675204609384a083bf20441ec83e1024e02f405c81df1d523a547558e1b09f6117c26c814d0911386e1ec83e11d520f5c250468d8716100a0efc3d7024e077c250868c913302e401091da9047136c05c802119ca1084402c19d02e5077e14c81df0d1b480c98d4299817a02e433a84ff0d19077e23f848103be0f641f0863d0b12111422381270d0a201414c835b1132208a70ac7c51867472c18f4899817a02ec05c80ab002e008c18582310a0201947408e7304ba3a4214cc1270b12120423f88050c7a1a1440580b9015607d423c848100ca018c02c802106ba0a4c0b9889910a20af415b8417057e33946198e511c6e394c7218e4f1caa01e416a81c1053130ce05e80b902fe13ec72648999c4e078c44c48058c7a1a1405c80ab0042005c1bb835706b2026c0b98805120321447138e1303023892428c8511c2e060c7214851830a05fc70a4805902e201c40292a7076a1f14409878f0437089c2ea854683bf0f641f0863d088a111c05c80ab00ca018c02c8021002e129c73c8e391d2a120423f8e29043621440ef868506ae0d6404d81731c36391401f8183011207049304851888e018c71c8e2901ce129c31e846b02a245d40be83491c3600fc3fcc0891866044a10dc07500f6386c20b8e9883bf0b741678ea30bea3a22093c1df20f6086c3348127093a0f5c01280170ff24d3c74b47f987ae009400b83e107b24d32306d3471d2d09c63c78770824f41ec8a58901043616bc4738653093a239422686350cd209c43fc81df00ca018c02c8025002e20a42d285a910a223ac1de82450a26420c73c8fa721020f2406a81270c1a00f418a91fd00d9452e031907b043619a40328340a0bf4aac3c184d30a15336e009800519b5242673283df1cb523e618585fe8437077c10d8811a4064d0210dc81120f6086c8d488f912020d8c46948f9893e41ea138c4d300c61dac3c391710a1604140ed81508437204483d81df0cce127c24e835111a6239444588e710d220a431a84d3061e113410d932b063e1c9c3b5878708de142c38f80d910d20c3c18f8725258a194c41487f900ca01643b78493092a10ac094827111da160c288879e84e309141af83710f12452c13886a125d5086e472844d0ca60c3c26987f900b2009400b8397077a11bc99287630eda4aac428876f0e521e0c2498495063e0c84285842b079204a40938045043603641af920a90230d4c83d849d20f6077c408866d0caa480c9a0885111f243ca480c49f111523e603293452115214624f88ec902316a4408484f807a01b41d1873f0d4520462d28810909b175497d4811a0f62044082849f109a23ac4848901234223e2426c81120f6052c082849f0b12213447288e711da134c8de844d08e220a442487690baa088c8bf484d902241ec0a5810503be127c0128017077a1624011884f11f623d41e391bd105e08d4426822320be0f9c736484f89a60e7423b87690ec61e4c3b791bd10a2144c29e85d5109e243622691c490a3240c42885d5121946f61ab83050705243622691c5073a077c05e80b90a7a4bd4925890d07c2465427d8eaa902341ec24f881103be) (ReplayFast.packedGroup 6 0x1fbc0be8065201615a4354871b059e098c06980ab002e2006197809a8fdf018c7cf80e700ca402c2b486a30de61b1c01c811308d640a4032900b04c60f5c05d8025002e008c1f383eb204e40bc23c83bd200614bc0fc822b05260a54144901289d733dc3f78f8f04920f5c0328063260a425c7de90d10ad2098c16791270fe213aa3f7c2491f1e33dc40087ef1fc63cb47cd4fe38dfa01946b791669f371bf40318ccf22cd3cb60738f2d06de0cb49464f2d820a02ec055904906151fbe67b8f8f049204141eb80630fde054c79693051fea018c7de8065212e3e6c7ecc2db09d53e6e0318fbd00ca425c068927520c248c436590ba9e5b008405c817289d706ec07380d10072016435086a3245e1e2436387c1022611ac275881099ef092405c802102fa05fc67b81731fe933de12480b902fa00847c783e719ee05d40c288010dfa3cb463591ae9eff136c2104f2d90023e3c79680b9004205d426d86fd082e4bac3424f2d817200840ba84db0dfa0f5c20e91a90d0933de0bf80d10dfa0194031805919ee20547ec8fe51f363fc40dd841b082e3fcc411807b08523f8c2b482cf245120067c78249020a483c7968085030a06ac9828065212e20049a2826317fe0ae48684f2d9e5a483c34186811f1e1bf41248f7f260a4d16068803900ca018c84b8fbd1fea418412f832d0fc1483e402920f1e5b4c14796520f84923e3c05c8021260a05cc0329097017602ac011835b06b20a2485d920f06164342907c18501a200e49074805817200844025341a486039c0bd823d0d214cee6078cd69c9b02ec0558e4ca657005c0118cc91a8d2ffe00b8bfea63f02ec0558c7106153e3e74b8f8f1cb63ac4982c50500cd3e560c28f94a4c302ac00b82b50135438e03c81fd0d1d419601f8f95819602227c7c14f1d653dfe00b8023182608c27b8c03f0ff3032c3fc4f5da31e10063138488878b0ed42004249878a09247ae90651d2d3d7612483c51eb9396672c8e5f07b2396a7b2cf651d4a3ac41f28eb69ecb242c75683d91d7d3d7693088329d170f6473e4e1d9c420f6470e4e3b9d160f647464e2b80c638ec1ec8e3e92170f7c48548339c5638ba360c4e309110f1636083e7078a20cc877814d1f0d3d1e19687bc9c4f0a8404546c184920f148718833029a3dfa200c51d231d0f161f082490d6e20cc12483dd07c205347c04249849220cc0a68e27263e100403183c5091e3d1a1e2ce270d82100498f843704920f5c8d4883300ca018c71783e31f263d1c7b281c9078a3b8c20d84171f1e208c7b8807b00b24c12411c0bb015631c4621830a878b1b041eb91a9006e03241e28f71104631c40328f65017602ac02c830b0bea0a4c7ca82dd0d2d208e0328f6500c63d1c05c80590042138c26d814f02ea3d544118f4c878b032401b80651eca016400b802304c60b3c1e286971eba0a4c2a78234a64b053c0da4e279066092498f83e1080214140a78e26a63f09244198401263e3e1c282814f1ea54c7e1249261829a20ca8e4c69f254d208e0688822a03b1ca41924249906609242408e291eee0f847bc4249906610041eb806500c60164930843723923de474d8fb3210e0f8c0e4848f220611e40a59055203a00ec12f80d100d61a84908922f025e1f04004801104920f528e4c40124c220cc1f091c8a4c320cc2008f7721de052c282901aa39338a40a585051cad3e261e390989bb319148d8482381d6208a419c40125f63e240a48833263e449a419c14923920194031802324c20f741f0911b21423f146ec848f20d2097c419531f8a0a40aa98dc65f239a0c82982c0d304c60b3c3c491f30d42000c0354f899c623e241f08f90a5f73a7487883e121fd472689e91c8a22b44541f4912ea2470f741f19122a5d737541f38dc6a4c339842828ebaa393462c762513d87c20f8c89e51bda3523732646c25f19190f1616781f905421a5c04583c50d624a1c12651a9804a005c31e863b0779468605e802523334a54053517f899e4a7286ad01d07c2406a813d02507c2409a832ce9507b23a6a7fcc25f20a93f461f0911a9f333acc7c2d11507ce449a7b7c60506413d8e3e291cb25693d6e03290989e8b449c1f5912e904706044114201840207fc3cf4e938f3e1f0a369c69f0cbd100620086d3240638ca712c74724b2460c92f80090259242e1ed8ea690f314542e8853e8da7100436948738a3a154a403ce931d051d5640b81e311c51b4e0338ebb00ce053474d458580ee1b4a200c4010b0a05343aa45858b0a162420080670046201c48591c9254e1f143e691cb0f0e143428484cb099a21e410b8dd9064a21cc708886a90f3019443c8e249df3144c29e4e2581a201940318fc5214206ec70dc2db18ed242e40383dd0b0a1004033812700ca008c88d890b1bb3153c671490b907221e6834825f2141204e2b590a0900f019c893458588021d540338585029a449a2c2c755080205341f180bd2332450a200c4010b0a0f8c9018f988fcb472c1924585817a02e42808f8a8b03161430d85808803019c7c3875500ce0f747c08401076a1f9498f8f5c8fcb01947b280631e8e1624093825f0fca3dc43f88839254e17d43e68f950f0e10e416e87d30a191f967c880651eca0b3c069825f00c63d1c0a78f55037631da200c3d707ba3e040328f65024e11e47ae825f0801)) (q (ReplayFast.packedGroup 6 0x21c1bb81df029e4c1472c439185f2485492343758dda1ba4921878904ef0f0c0964241810e0ddc0ef814f09d6092472c8f650cd209048d086810d060dd4726931f185e3872120c08703be0ddc0a78e5904ee13ac04381df06ee3d942fa8569014219a4485814f1cb2468417683d918621a141c8859f0d2a090441a839d09be20ba34ac07500f6388420c8eb88483092402384eb070e10e416e81bb010e0164120934124be078427188168ad33b041ec8eae872313ac043824903be0ddc0508f650cd2053c72c890b05da01642b587fd106e243c1208277a60a3a9a120c0e7070e011c95387cb258a09dc0fc823d8d2a460c65b40a180ca3a2c73d408789d60f8c1f083dd049200e4046837703be053c1eb80650fea204441c80d1010e02848529091047a01ac4118299207d08f61f083dd00ca424407380bd01721a84917873b10021f0485183bf0786105c27d909f0946100a050c0d107ae0f741f087f5011a016411e80a10722090441190ce8723023493a88232095090602c823d07ae0f741f087f50072023407386a1245e1f041df84171046435c825807b0d15028602c823d07ae0f741f087f507c6023405090db05764c7a11ec1bb01a2039c2b48263059e1a84352922f24321f041e383c319e502860dd80d107ae0f741f087f5011a039c02c82991046433c2b48263059e1a8435287f124be48bc1e187c0810f0f741f083e30142021c79482991e75021e1f183e107ba019404390a505324242043c18500ea034401c83d700b2005c011885700d608f4367926b0d72021a11ec1bb01a200e4073817b0f82090411e83bf0786482a050c0d107c60f8401c80e700ca01643638391214a028483546c781a20f8405e80b900ca3c5478792750d4248bc40085011e710e4633480d107ae0f741f087f50072023407381851c72389c03586a30d8e0e42713ce27207d38e633480d107ae0f741f087f50072023407380590142215c2b4904b1c4f1a141ba931f185f0a4c99d4857830a01d47ec40a180ea028241cc3d707ba0f843fa83e30072039c0328059204e403481a88391e1201d40648299200a02860fc80a124ea0efc8fe483990720a64802483980ca403401c808d00b207e420b88232062406403d838b23fa15a2050c1f904be01d406492750d4248bc90c868b025a0f04050824c9023092427581df06ee0f8c1f083dd0072053c07383d700ca01644089027201a40d423f841b08f23c24802841500ea032493a81f924e640c2408c4eb07c60f841bb824901ce0f5c41c847f0836215c400881090af034401c80650d9e460c93586a71f2a01ac78a8f3b04be11e4787483989d60f8c1f083dd06ee077c1eb911f0cd2137c25047f5a35237223f7c4690c591b260c2817f1dfd0dde12486c909d60f8c1ee803901ce077c08283d7017202ac0328063004a005c3fa8377091e2004367890502a61b1c1a981f502fa044c997846b21524ce4849437789d61fd41eb86c907ba46f412483e1011a077c0828063024e054c0ed850d0f161ce41bb88390fde1a1241cc06521420de486c826310710dde0ed80b901560ddc47181f506b6215c96888388feb092436484eb07c60f8401c80e7020a018c95381530f9a076c3c3850d0a1e200426984d5185e1b3a364c249020a018c0a981df09d609240738ebb085602e405586c903ea1fd461a80651cfe1c3c02c82db065a071c91f80cf01b6388c74787ef10451fd603a80771c46064c72546c980ca39fc02c83791d1e0b3c06d832d038e48fc1a687f48d6f1c3c34241df8d6e018c71c84eb03be123c0318e3900ca39e41a0932c83bf1adc27581df1d35091e01f807501ce06ec7ca80cb0d621ab492186910f12091c09546b78d92034c27583e1218a1b2406880c909d60f8425380ab002e1adc6dc8f2121aa106c34282bd13091b2627583e307c2019436486b7210e440c93a829920a91b2627583e307c2440c35186c91c4e092427583e124d600e405c8021082e3c84044817d030605cc7f44e27849213ac1f080631f66039c032908725f61a8c36386a100720f5c02c90f900f60e2c34590e320aa42cc23c846b08fe044c0be9261084133de88790fd0b7242da400c1c9091e04b2364c4eb07ba0f8487244eb89d63e3c12480631f62039c87780d50d9243cc0e4842d00c63ec4032908300b20d0416d832d0fea48fa364c4eb21de139403344eb89d63e3c3648f8521a63e141eb8cf7235213ac1248f8f00721bf40558025002e034c7cd80e71c4e3d147ad8263059e15a435186a90d8e1bcc38d829920c607e420d8801077a14bc11582930692026a400c0ab002e11ac089817d1001389e7a280d300723d6c2b486a10d4648bc93582991e5e389c7834f9b80c63efa7c2c14f09d53cb615080869e0f018c7d180e7196d33de2758f8f029e3e12364c3d70d9233da1f4cf0707ce0fa48954f07a2260fac88c4cf786f21bf405d80b901561fbc342924106b607d2615c6270b951fbe05c80ab09c607d2364d1a925d513ae7c7824909d6406c3f790170d92347437e882308363cb2364c0391e0e032467b8c2b19ee3c1c06480631f3e039c032900b00720f5c35286c900d649d40898267200611ac81784791e5b40941f3902899ef02e4010817d1e591fbe12484eb1f1e02e401087ef02fa33dc796c173102933de1248f8f09d6) (q (ReplayFast.packedGroup 6 0x19146c64eb980aa1092757cf6322a93a9e3b6872925693a4e1dc8e8b845e1552742c5ab075e0fda741c6310c6a2baa737c1cd0189398e1dc84249cbb01748e84e558ac213aa726c34d0681392601288689c8f19048af4e43821e390623b92890649239601288e48313078c0c44e3f84160b9c1484e3b821e078c7ab4e39839a07d271bcd2d1c1a14146fd4da18c6617446d04e2b88e2389e30583209b4314546d04e219c0a37ca70ec2e90bf5381669385051c0938661aa8dbc8eaf10d43ab4c9384ce324a64fc1c3193d1b6e0e186da9c2f035495d47c983921f22648c2db192104f606a813c8a83034c2a0483581c220d2402c6451009242e1f1890a9ba7448c88a4d1b838a4c3a683c5d125e933ee26d92dc99a300fc66844b3899a12ca628c0cf18a133e616b82f8880f10c420347d185b21f42390c0370e411d1602a874499e707541e146b983aa1ae2676c03f1f2933ae2718dd299b7174490e4cb789a645c20bdc05d02f51ed606487b48f5b02343d64bb580ee01ec67d8cf900f233b495c8ceb1a36341c31086191769328e33a8179005e19cc90380c12526029a080c1d5020109de2b982768e630b9c3984c2f8ad61a625ffc44105d203125dac56b0b0e230a4c4c22705512616959865e9257080c12949098446206a44cc58f044617548bc485785c60962428c02d003608da41cc25905d616ea41bc0dd130920d61bc81f4905f080c12b4823a3fe01b22a8c2950aa11a6666d8698902301440914805889a125a364c6c91e163f523fec3e107d11fe632c851d0af912ee25d918a8fef12ec76247f595ba2ed40878988897744f47a24101820212ea3f8c1f905b6092a3a2c2ad0a9e081411a46f588be130a376c1d522a11b46067842f0d2d1b1e316838f0d2b14a401944eb8c824784344447f84161d1223cc101097e476a1e1c43d078312f427f43758a56103c2e4429985320dd4495822512750dd610f8223129d0a664898923044e245213bc61b0c261884313820d049b0b8c12a4249809e026a123c5130b16077e749865e81af15ac98a402580c613ac01280d703be0f847e241df80c6390206bc063004a077c27580d7048e053c71b424787c2018c0a78fa081af093403180250da213ac12483d7053200e41ee83e107c6091c1ba868509b6226426f83d700ca018c06b8fa91f8e3bbc7ce841508f201d47ca80e91f8609dc7d2437586ea106c06b437587ae0f74123837485330094031829886ef138c0da424d83be053c031802509d609241268e3705334c1471f424d829e1a0c34080630da2019401c83e107c6035c7e38fa905323e9412f8fa101a249d435086a324d609347d78823263e3bbc1498cd0849b486403180651f5207e4167824d07820ddc77788051f3a01dc074868a86ef0614796437580c61b44342424780c646a4666412d8d621bd411540d780c638ac1ee83e11f75028626f848881130f6475e4087899e113c23740678d1245648d8402586ee092407381df09d60f5c032814f010e0284123802500ce01d4042803f019e035c096847f09b611e444c8851260a02247288e5d1c9e09de356838b0d1504b6123928b00cd035e1ef806500b224240968e8280cf13ac12481df06ee021c0508247004a053c0328067260a3942033c4eb0492077c1bb80870142091c012842b014e0f5c8d4814f01ce035c72e8e1700f6106c03384470392123c8f982cf1046395206bc24909d6077c1bb80870142091c9828025814e0f5c8d4814f004a005c1e183bd08fe1b1c3768eb91cbe388413b80d70d2909de073869503760e2c218807b017a02e402c82cf06ea09dc2478d7d1d7a328c20146ed80ca39f2363c01707ae00941de846b01ce019401f86c70ff23942363c0590d8d0f0e0a7806500b20f0c73e86c79cbe04b601f807501ce06ec065812d1f290f0e05383d72352053c72f8e2108360f0c34ac8231d190f0e1eb8eb9086201ec0328e7d01ce0b3c1ba848f024e0ed4250424787ae0ddc0508025017a4a548d4808703be053c12480e709d6019402c8415082e1a5437686c7078639f472f81bb030a032c832812d8d6249ac9218277025a02941df8246878709241eb80a12352021c1bb81df029e033c1e1930512110f0e01f8c71017602e405580210cd21a14185829306b6022c1aa81730d620c9c9218cd707851b1e043837703be053c36346ed98e202ec055807900ea386434286e9855e0c2a34ac0a1082e0ddc04381df029e1a5403a86c79c424c1470b46958142105c1bb808703be053c27582490d2a397c72a8e170856242406d86c7039207047318e43097a2262363c03f00ca394416780590d2e0a8414c8e4e8d2b028420b80870d2a4c1471046b9897a05d234ac1bb010e092407384eb00ca01640c280cb20ca49ac98282771cfa0b3c74645698c7a12821e1c7531c850dd60dd80d723e5090611885548143021c2758375014201d403b8e1d100a39241ec8e4681430dd427580870142090471d82cf06ee077c0a78e5901ae06ec12480e700b209dc1e18ea70ad20e1c02390e28ad301647538e85070e011c34781f91cde0acc5ff437589d6021c05082411c760b3c1bb81df029e396406b81bb0492039c02c83c31d4e0e1c02383710ad20dd413b81e721c61a3c0be81851d0a07e470e92611cdd15a61bf87f684ef1b3c13b92d88787) (ReplayFast.packedGroup 6 0x336a9f4c5d127d14d4e2cc9352a7db17542e88aa2a7d7036c224529fa53e4a9a1c8c2cd072114c6319830f0f3e4bbc29887c3063e14e432f4d5b8c8e356a9f4c65f253f457494f53e78caa169433653e5812a0dda690c0831a414dee112937aa7c716bc9d453e182ba06ba934c35324d148a632a9228a7bf138c603536989a64da211cc4e9047116fe28a85bea7af08949eb47158e2a1e5a9eec4d3099a2f3a9edc4d3099a2b929ecc39d010d4f5e8de92bf253d4f56122856ea74f0eb49d351ab887e46ac949515ba79e456a86bc63321ad4f4e8c780550461342e3228d0aa7a31e9c6b9c7e71ae54f3e3bd8767010d35ce32584ed1ae54ea624f93a8a79b0f1c82953b1a762131a9e5c02d006211a2697c14f1a5d4f260588500a78f1e9c3f386888da71914369918ca78b0c3c8c0470b83f61a4438582f8a327464c8d8515b889e456a8f2c63b0a3a4792938c44f24e14f0e9e185910b2628329e1cbb70b3a28729e0c6470c862cb29dfc5230461398e27180951cc54ef68e48472a777102420e53b9a0ae43fc88590c71d3a422406a82d319194ede27c9106a76b134c23b53b3899a2f4a120c031003e148412053b1887a1402785cf0b0f094ebe27684e915d93d463188f50a75b01fc03e81b2a30318dc8c053ab893a4ea61a98670a73713849cd524980ba49229d3c4e1023a126c245535b823a4d6a7f1c44b0c163f8a9d2c64521f94e8e186831ea743087c18f539f89ea3a42252c4a526a94e7627684ea9fc73f8c244539b893a4e329ccc225138d4e5e10f91bca72b1dcc3bd5393a54e457c3e2860918654e463029334a71f012c04d511da23a44a41ee8ebc9f1f3e3c953538d823a122a0c4c4d5031137e62ea8df8a03313a480c52e9a5d217da9c5c657093a470a980d19f26014e2659e8363175537e61138df8a70f1964294862ca70b089c11289c8a707133426a89aaa703137c04a9002929b133426a894ca6ff18c4689537d8c164b1a9bdc227138125fe266897ea6f3137c9bbc11d0911198631886609ec7078c7b15375a58246c29b9c5910f4645e29b8c105256936763188d9ca6df14742cf918ea69b17449a6531f81864c7a9b6c43f0bf91b1e32c86c6a6d7015402884889f7f3efc9634df98c6e37e29b4c4cd150d264e26684d5132547de2e991f6a6cf464c95353658ba2487c94d528b85da4a2a9b1c455179947de8bc91f726a94d862ea87a6a6bf4d7c94d4d07873a341c9afd2ed0f2926e6113822513714d763418424a123424432f47918f224a6a9adc1f103694d661ce846ea6af01541de53558bb619243444d5b861e4bcc6ad53538446457a9a8c1f1035d4d3e2d78670a69b174c53d534b8c1e184c2be5345a5ae438a9a0d293267710fc2fb5339843e286a997c5af093e19c2948d29108ed4cb62768688a63f02c418585fca61f0f1c2c8930f23614c563ac87c2a61f1f2c3ce856ca61b0c3c328879ea61317442e98a4aa60b190c5594f298a32176c7944d818aae154c1dc8d80a5eb13543d352d7a5ae17fa974d2e90bfd1fde3c387750ed6192c22684ed0fed4bae7538cb6a2c30d448b0525b8c6a496a96ec6572439427e84f91549c2b1904113830f1c2a46c2969c4d31f454aee11385d5021e0c9426b92b98c6a1c8a95bc21f06494a2e0ed8372a4e7078c1b952618b2e341a914c5a5243b0d443365215821e135c7d1520f8bb217ea8f0c5a70bed474611391bd861e0c7a8d5c3932619407680e8678a35316a42fb51918b3e444c2c085fd0ff2198a8c5c21722250e56018801f072945e628c85db0b7937e66fc8678a2c70c2c79651519e72161a1cac395071a090289ec10f1f45448e95f83229f47180c7d15119a2ba4a9a88ac5a70b01444e28e859f0aa5443e11291789c4f389c23a50fd8c6e344a82fc4ed20be32da6facdf508ed4396276920ca1c710fc2f950db8ba21e9a86bc5150ba242ee3c8853ea13f0c3c70a50978a2a17449844f039e061a1c78050918f8a1de48a750658b3a164451950619f1e46c2825d1630a1140fe28591910cbd40c615a8424a04b00bc949501989da2f726a4c4df076e352280bc357180d404e318863315f9403601288f291a70094469500b8c6218dc43f50058936475a801c3b708493fd6016802f0522030c9494faf817e03047d74ff39a7e4a9a7f8c1f106fd3f8e08283209fb30c3c1914fc7875e33aa7e2c2ed06e53f0e95b91b099fb174467e4fbf8c160c7a7dec1e9018934fe27187c5255634fa0efc5190c86077a7ddc43f05d23eba7d9c213040a154a7d8c357060a0d341bd4faf852200c49494d038c82340c7c245a3875e168a7d4c397231d3e960e980fb02e93e8e8d88e2b8f8a472c9558e2a930b385495347a38c8226143d14f6f8f4e1eac3e2919f1ede197a7cec5a10a3a3e726b2cd651f093e866fa84749f3f19a472b4f9d8caa15f27cdc71f063d3e5627484ed178d3e3e3f287c49f0b113c9634f3b889e4b1c3208f3a8e6b043c39a47f788de124c1ec8508897712ec3fb473583c64ad439a83729ecb036c6a6427f8b3209fa7b1c37325a6197a777c44d1ddd3d6e3bb87809e8b0d540a84f3ba356197a79cc60f0d093cb621f85fa9b1b11346c64f29878e15b278ac5a90aa53c3e28c85db0b853c2e3b984929e0f043c65b4eff873a4632777c10f1b193b061d785549b1b)))) (q (q (ReplayFast.packedGroup 6 0x19d425c82090942196c2808327017e07440eb87bd0be6507408284a128822de489b8b8b235a2d8aa20d2a70f8a4aac7c78abd196e2aea8f4c4dd0839090605d90ab22c6090403e863b0aaa189c291809523d21024019862709ba05bc26186290a02075c08a8102a3d3137433a91e9098d3a3674684ed25a227d2a1dc4ed14d143065a88591168d42f686086872179501e0b581af039e040a8b1d4370482026405d916294fb501c53e5163811e138c20e92930186458aa1cd1ab083950de04c80bb0c76147c2aa918f23ee138c047840b286d3cee5358f3b14cd50de026867300fa08c496f80230b9617ac2fa8685018a06740d38a9104061284a0e8feaa3ef147c6c585cf040a50ea120c099017609022dec5190ba616f28acc40d0839150676190bd21ba15048534bab8ba64dca53eca7d17562ecc8fb8bb0a1a340dc1b890dca19f1904953915925cd3a3628283711d1a433c1ee90d0a1ab435472b541387b63aca885d1070d0e442a9fec56b198540e69fe8066a03f40e4a1b8505227d3fae7bd8feb1d3a431c844901f282606e23decfb51d3a431c84487bd203d464655089ba91f3164c54040bb813202ec2cf808f11f217bc8c854318c3a160aa15d41700cd4cf632c8fed0c5903e6a088b54817703e414980bb0bfe4b5c95446dd8dba357c5b146dd8f8a1c4c15585d316c10cfe2768b78866b00e403640bb81f20a4c027863b0a92153c19f80df0bea0c2c2718417076a0ea405d82e105c6029c342819d034e20dc027807d094250c41aa8153066a04d436e433f882e0ed419f83550a9e128486390571d3a09a48a2d43913bd3dae8a2942a9d133a247358f6b20790cfe1da833e886b087c17882a4867f029c02780f9052610d41d4807d00ca3fb43988c370476153c2a483970c76128419f83390c5a112c99e8b6f09a6505299ec589254e1f143e592ab258a4cf4a1fcb49287b2aec4f9821f05e209caa0ad25b2773174c5c650fba54e1f14955806709d24cf45b34435809e03e425084e30752023c2a78549052601f487d843521563fb410a8033022a04d4870834b0326187408150ab804a228221ac293051a0ba419393b905260a3406182cb017e0ba428090ab086943ee03e863b1b1617a42f58e1d2876069c41b802321f6031219fd0c720ae0a5485a40f981320cfc06f830b05ca03e42fb4aa195421674a1e5141a2664cfc8a04aa387be0fac74b40f98132013c19f80df082e0c2c17180a705c230dc17280c3017e02ec1d483b509c618ec2c485490a9e1a140ce81a7106e105c2718501098a013c1cb807d282a00cc10a831706aa03e45518a9b09d233da19fc33f0bfd50f62c889c495432a842ca89c8a877173c2f58288a853147c2e792db0aa50cfe20b833ea51b130c8f4c19d0d0921264248066a28f0bac10a4fed862e3fb270ec0a70d090cfe19f85fa909329bc2ed8a70867f026470e91470a9e152431d8d9b0752013c271817d23d2030c22080a70d0a06740d38837098a212401684a108d250a412c820d064e0cfc19c8fb51ef6504c74e901f01ce4a32a14c4a1042a0c5c1aa815a90932124027807d00665056250815b21c20d528f4c04f09c6212403e85f305d6029c34281a7106e12840a9815b06aa0cd436e90e1826a054a07cc0f9282a29da70ed1470132387414650ab86aa0c9c343907121c23b1c855913f01b632320efc63103bd451e2a785490132013c03e863b0ce6362c2e785e90bd60a2401184e31b36023c34280c5034e20dc92990fb836e1284a0e8e9d21f6431c878908921fe016c069807b08620b3c8f44e89a8523a2285bd1470d0e450a7f6c31900651b2e85b908b1f6e1b2c7f6543986c627ba7f7c2eb04a93ee67f790b9211e1b2c7dc54378d1219245c540678c82019aa1ac4e5281950ce844905704be3a72a18d0ff21f642248788e9d22163fac16e856b038604f2a17c16f098d50b6a0e815aa85713ac9fecb530bb62d428a2d2a70f860d8c8ab8b0d26aa2c2a89bcb8d0bb62e2a882c687220910d68a2906d21ba44dc89690a71d8644ec21a856b04ba034c9fe542984d2097473c542782da07a40d750cb9d42432c131908ca84b115427a91c4a5cf4b9c34454238b222742a10c1b5036607a48ed541f89ca13aaa0ec355283704dc0a952e786c64b9a8adcb8109d2456a0ecc1e903b1506604c92e0a82f2d6c27a8b5881f303e49535415a54e1f1495580871699504e8638371203d3a2683c8f6b1d110c6e18d838ea8230d8c5874bab89d22eaa07cc3630f8a4aac5818087160d03de07b80f90c594fd624f866aa64b19049fa4fbd89c24c9424241ef83de3ef2a01d40320f2099c744540f89c6108aa06c4dd0981502631d9408a81713b4457540986b6459e3399166a193140426146dba1e644048458fed216e4324030842b01b607f436d5407969a3cec5a4540588ce130aa01c26504de39e2a00cacd06c62ab29ffc2272725212601288488b8309e42e053fd87c21a622e0c3fd0b814fee28a85bca7f311345114ba1889e11345d053f7a1c23d041509070a55b192c95686888e2b1c5415553f58c96193459b53918f3615b29b1c44f26c51b8607486e08d2b4e4429f45278a4e1a52298c6470a614fce1d38488a55b4ab424a53f1a7c21b329a9c5150ba24d4a9f7c0d91a994cd62698a18a5ff4bfc3e14cdba66a) (q (ReplayFast.packedGroup 6 0x72c85a908921e2431c79190ff00f20b5c02f842b07be03346a6429f9a2621242de93c309a60a7a424cd130332065405d88f909ca280442448f98332344c0ca80bb0942450c47c943a9403128447cd0df1e7e0a8414b906f152242fa2decaa111f246421cac39526da4a4a14dc5bd21623c7414d904c833306540cc84e5241e019a0ccc4e30176108427180bb033210922dec5bd052a0a8478c45bd9e220a5c8234199940210242cf839507fa138c7f592f903321b6c68990ab0b12065405d83b90a92153c0198ad50b7a3fb42508bab0d0e4fdc20991470be52eae8368f3d054243722ded2a70f8a1e847b583630d0e2c342de8b0a95ab17ec20985f305d629f47f6821494fb0d8c5284a0189c602ec2108d13032a2f820ccc4e30176108405d86db09c6344c53e859f2156020c1ca8409207213947f58a01082617cc2128e6305d615242a78033042a0c5c0cc4a018176138c5008a758a9e1092500c6db1a26167c1fe8589254e1f342508ad5140229dc53a8a791e761fda56ad0390d0e41c20cccf7b03312806500821f15aa2b245d58ad29403282c5048bab14013dee53189ef043e2ada53ec5890b3e29f41fe84209e77134c53b4d13832a17fc27180bb084210442c492a70f8a4aac0ca84e3017617ec2ec8067084a0e5c87d8f95010e11345b84c9389a6143a363c4e32549066655b909f15fd065636d8f3b09c602ec0ca936f22260ee411880230331065627180bb0842065436d8f3b08e733dc2fb429f9abe1f3432086311a26174c5b087f716ed065636d8c0f072a4a5479d929301060ff467b81951fbe34dc17684e3017618ec2c484251cc60e5c2a4854f254e1f3c39c837303b61f2c96287c5255642ac1b1829f1fda14047f584a1221600cc10a823b066e0ce40a9862d020a112c239943d14cd0a7e7b5835514a22c2c5808b0d0d0e3c9485c829f26e5065636d8f3b09c602ec469819503331084889936f077208c410181f70052167c10387bd075214747ef8c0f0c764a4c94a85810bb2019c34284e52862130c36387b303320d5425090891e4643c485a8f7b1d3a0b5401f8c928f671b1c1aa84a1221106563d980bb1efe1b6c3d98f3b19ee234c7ef8c0f1a6e138c05d8083072a3f548608ff101c2497433a863b084a398c342854f032a14047f584c3263200ca7f8c501216e053c886868722213f5636d87b30cea3cec67b85f70f663cec36d84e3017618ec2c4859f0bea10842128e63072a0e5c2a4854f254e1f2c96287c52556020c4698fdf181e34dc7ea8fed094214047f58033042a08ec8858339066e18b40a9844b020a11cca1f8a769fd705bca024fdf85c20a327eacf6b06aa215c882850521aa406c81190090ad62e423d9c6db181e3cec27180bb0f6610827dcc68524de06c27b9c5010989303e0618c0e9e77138c05d86db0a3e3db42108425072e10441fe91a71a6e357c3e291cb25563cec2ec85f5094212eca154f3b8bee172c2c482891e7600b48ed81ab020a4ed44f992b715753db617082e50b953d9e28f91130bce48c42e54e8d89761764a154e8785c20a22741c51f0aa650a470ec055231d37f62cf92ce9a6f02fc9024cf7a6263162674c5f51b15303e058830a97c33cb43d9c39525251b6e1ac80bb0c761b6c27186850f662ece1828ff08f6707c43d94a91840a0a3a3d9c359036206d40d287b2840f18a410393d28f7b00b467446db86b202ec31d84e30d0a18842aa81f1234206c40da807f034a03d402980a70d970e3401946bb84be1aea0d4c305059102ee05d81a909c60d6431d86850c420d262aa81b9882e029a0d4c0bb06b218ec0dc81a90d0a129c0a6870e837302ec271804d06b218ec34281b9013208c20dcc35926a20696018802d0cea476c0609198817706e405d81a50d960d2431593788d97138431d8dfd0aa90d2604c804d037202ec118802d0406118c1a484e10326065c8ed84890916074c30e824102a10d2631d80bb0372013411881a50a46463c026823108c61384018834904064b7c270817d09f21b6c08e8d2f035e05147dc86870d951b6e270938c88c7138422f9376869317d470e86851e5a4a520d2c1b909c202ec9b7863b0cfa06740d381a506b61224245861d0c4e18ac22f846108c615548c7804d04624b7c2c48203069216cc2e585d90bea13e412086db06861ef427484ed17c11ef68678d3686931624a1c8349009a08c410192df09f209040a88343027603049499389282213a467b8bb286930134118820304820d0c1a48f6a848309041aa46e1833e1a1236ec6371d050d2634390eb282d09ee1a18241828e0d2a0dcd43722c6137433a809901764dbc31d8241042e013411892df0a46463c04791e9081206e417685f506161a1405f82cb033a2a4486484b909420d2413d913b225a448481c83d917250d262508367217a01e413d913b225a3b0c890903700c210ac1ec80d11a9909ee25080850d0e50ec89f8ec7224a0f9c36e41b98b120134118820325be137433a87bd235a12fc2508e8d04f60d240dc427ba20e303c2a041b98bf605f42f986850596069c7f58355064e09ec8588e871fbe3db483b81b9202909ee13d86e11ff614147ea427b9ece3d3c7188f7304c609ea746c4a10b120d24868943b1d1a4a362768b589d1b0cfc95387cf0e723a328d6c4dd0cea4a323dec203042e) (ReplayFast.packedGroup 6 0x196448783cb064e01940318fab102e21fc3ff88fd06ca0d9c1a0814f029a403c7b481e502163892076c8af10b6049c28686ef101621fc805888111fa03b4088c363112903b622684d30ffe18fc02c83270cb2243c1e4856b0ace1a2495687e70fda4aac9798787196e03b4188850b02224bc2440c6ef0a1a216c09388af201a126c40bc0bd01721404093880b0c3a019403188f3225a429c7e488fd1f061fb43c38f2311ca205a42dc6ef0a1a202c27689050cae0d8c858480b91c6049c27688d88a1b502c377863f0c3602f405c91b10f8a1f0c3bc9157115e216c32c85010a1a237c9aa806711c217642e483fd229e104446d450d8c7e46c428687cd0f0e3c8c32c83270f86455c1b38365110222d4405861d281a23049aa8411118d22068d887cd0f0e1f0c3b787c50ef2133422a8d0b229e142424a80770852492242dc88106c6216a286c7cf0e721f343c381e50a1a219e06d837288b3039c22c849490b722bc377863f0c3a018c433888711a60c3c42d88d5093623948ba91cf2595216e32e91b10f8a4aac0318cb7215604140ed8f448ff70ff42e446ef914202f405c8501216e216c719865d06de18fc02c8021002e23a444784a11c9a196c2ac91b10f861f348ab878700ce437c1f888910ff61bbc47a489186de18fc85188a6911f018c01080172216223c1a690a8911f223c875889091d302f405c85010c3a240c80280bd0172140432e863f00ca00948d8806711d21f143e187cd05be133422a8d0b0ef21dbc3c38e4d0386453c24a84930a12196c4458559065a04f474049039206126c01288e692070194853912d1caa240c32c910b112123962708d329143239484a80b900c60084012817303e204740a9849b1141442e0328063214e0cb47e448e5a16e216c7198e4d0cba019432d911f11ca442c033511f8cba196c03290eb004a019c473910b8bb24452875c65d0cb615641b7863f2362428e22684d30f8a1f0c3e692ab22ae1dbc3c387f7196e463474884930a12142c0878387037a10e406c81e724420f3a84ac0bd0172140430e90469c9b01940318e4ca08f136c2614ecb9d6a15ac765487b821e4ad2076c0ed01ce11c2434c44d0925216e43880bd01721404276886900ca426c0318fc121e60cb41a6885a90d321c427680bd01721404719865d00ca018c43d90a71d023eac43490ad09d610e403280631f563a044388e49208e0fc41a690a3212a196c06a8559198521a6438848d0cba16241f1886910e213b424d90eb10d521ee31f8e5510f6196442d9105089a1234885886aa2231764033510b80c63f2424d8e489cab15ac72a5105865a4bfc6ec50fb80c60cb47db50d5997e3a02479c44d09a6019403190a71f9244b47c187e70fda4aac3fb846f11e60e5c1fa4f838c7e1a24196856b112a19644874e33a1aa2332377c2df09a61424285842f01b206f437f87890dde1a840f3817d021e048c7198cbf1f0543ae26990df0fce4aac7f5846ea1bf18fc03280630d1217642c08e4d0cb5435609390b7a40642da868c4dd180d42de47f860f0c3a136c85b50cf87ba447a47fc4ed09d223fa864c025219142de85b84c2a19313b447350c18766375a85fc4ed120942de8d080b900421a1485ac35902e542c62768890a157134c9ba50a982b2055c0f88122a0e3135c23b504780ca420c247908aa073085c7c74e979cf215ac74b4cad80761a2c6565023a3fa01ba2dfc5bf042e09e4160501f860a17fa80ac3050bf1404e3e28ffba5564632200c4010aa93fc6352806c9fd70e5c1fb4fd584220a427ddc099281d3e162e893fa8b7f17442df499389a6264a7bdc5c51f753dae2e8929a99a3032c6684e1189b2384279fc6372025091e31982469c4b017491f4e1780ba389265fc3e7007a01b23e0ce1707c2460c3e08011000632fa6fac63326c10c0e31a8df485fb0c0c17e80c49e770b9491d4f2383c613542854f1d8b961cc42c34f1980fa020c2114ec580fe020c2634dd39ba63aa4a098ec49e23187430f81029acb14841d5918e9a27485c35140cd8af618b205dc0bb019a138414f4cf78a4608b42a94be19f660a422f7c5e70bde0a4235bc1cd23b50336066863b09c60d6c25086b697570b1c164855505fe148c28f829095ab41bc762825f21512a8616382c905fe0a42548c4ed0fb528069e78f8491f30cec316484f8bd63db42fd484999ee17fa3d9c3ab08c2122236dc3b526dd1b2e2f385ca872b10fc98f40cd819a138c05d829f876a1092103c6732549033627180bb084a0334103839714e60e5414f45bd89a62dba1cac9ff043e2b1a14fc6dd16de134ca0a860b053e0c7c563429f8e524ee433c4207819a147c1038e830aa6463c208805525b6172c2f38b8b16c627fc5c084a109f216542749142840f138c05d842114ea081a14dc3dd109d081e28f8555019a167c36d80bb07fa020c208840b040e0a7c2fd85eb0b8a0e540d581050b7a128414d45bd951e2a6c2698d64872b40340f7429f872e34dc7b685f509fe469c0d5810514e612845b784d308ee1d8c8ab8777203e3e143438af91462087c83642078822147c2aa839702ba456c5b74199a62617f20cac0830d9503360cc8d13032a1b6c27180bb053e444c548842122264dbc1dc8231040600a401182070f7a147431d83950b0219d4a1885d90f66479403383550942))) (q (ReplayFast.packedGroup 6 0x137c1da84009f5717449eb4f9789aa134c4b54f83805e119442dcce510b613027b4c4d512f523a62cb88e89eaf19dc482c59912093d4e26684d512dd25fe26a897e9e9f0e9c20684229e9702040418c369d170eec7454f478a4608b46cd4f458626041c1904f3ba4a609dc2e54e038c76380a748cc3d1d2237ea382c7050f693c168ae85429def0f846a34ef588161722765c10f122d3a461f08de09ceb0f846ed4e558f1e30ce61986090a85393625e91769c9319fc2124da581aa034c6d241ff83f207fc18f4e3d88561122719c64724aa46f260fc055183e0ef2701c2bb046537b62a18d5b8c120c7a699d20f0d11344e8fd853c97ef2fdc0384ced8a2649fa5ddc0d5197d2b8631c863d17762b84087898e8f2317443c84cd3818245ea656c8ff0bed31b64e8810f123530be33f868118d9306e087897c982f19449ea4c038ffe215c2fc4afd89ae4602488c63d06b646ea487c39309724a4a483cce50dda1302482c2250d29240e26f83b5090523fe2208f3a900f23fc4038e7491ff23fc131825f209d23fe822826920fd23f602d805d00c238f217ac87f04d20bd247dc6410baa4ffa47ac63d0cea136434248f389d23a42478ca6d11db28fc11289b691d746641c680a691d3487c93048e780a6120a470d18d118311348d146cb8a4a1b2a45ac8e1116a2302471c5e7198d06be340867f035d23860c288c091bf10e461748db837a036436148d985d20a4246ac4df0915234e31a84d70f4d231e4638ede9157499c45548cd9dca3d3c0c08f56918f3d4c0c08f4a91833c140bf8ef6916b060c7e748af946e277411389c8914f087c1118afc91432284558821f14b922861128223147921fe01d887e912b09bc0394893807601b2448c25904aa0ce4106488f8412338a445c3590361221e322859d0cbe47349d048819f260f847c642f58e320bd243fc26900d51bde65186f690e30e2c21883ce90d700dc036486187fa130242dc1d502e520a603c80771de91bae90b86ea863700c4017831a8437448c10d482384160b9c1294817887610bc284433180ba017c198480b882233923ffc2eb04b11a569c986010d291fce2738dec8d3f1a7c6ec47f18f8637623f5c6371ab51f8621484488f4b0944118475589aa483238ec44d239211c237ac6430bb61a22377c67521a11b563398c068aff14942bf45bf9e5a17a42e445b78f3a1faa2b3c5d91a49158e28a87930f4a16fc29f450d86ae488a27ec055032911668098d5e868f07340b9424181b60bdc22487610e39059601c80e902fe03440b28d1300d9084e218838b079908061468289042617220b1c1c9180504466768cd302f5042e28f85ca81db136437a40bd865a422202cd289196d009612f8cac802f02f405c8501002e042c45780251bb21f0c276806705be39243f987cd0f0e1dbc3e292ab0c8a019402c849b10d6134c2268cb7231a42ac2848495092611640dd80d90856497c71286a5220a4352012c0ed002e042c457811104023764012865d00ca13b403385d902c60dbc12086290b0e2302100c201002e042c4578111017a02e4280814d029e13b4888802500ca018c2768067068e3eac8078e81047a3da21a3c0630ad63b2c8168fc11f1608f6068817b0072208a100c0ed002e042c4578dd90f8600943228631017a02e42808063061e13b41b180670bb2058c100832d0ad63f02100c06500c6426c7d58563091a1e7a0b1c4ed0c8a01948518163105223b42c385250a3a144447888eb0ba209fa0b1c0650936445447d4111817a02e42808111017a02e4280802500ca018c276806721e6422c2ec8e550682224c88a888a8223019427681108217005c01293311199005e00b80bd017214040328063021618c43208d5f0f8622bc276912d214e3f247cb910b05b6123472a80e7038e04ac1008c1a8217005c05e80b90a0203b40858905004a4694473410b80ca018c02c84ed0c96049c761912d214e3f247cb8e030ffe00e424680e702a6076c08588fd1bd6241c266850b0f061e043bc8201229e1b341c58c1709f9042e246864b09da134c28587830f024aac100918d070e08f200bc0bd0172140403280630042005c011810b024605f40b184ed1d86429c7e491070292009481b80d122160b6c7a38c8d21ba41b4118829305761c8479e4191819200dc3f041638042005c0858123020a02f405c850101da21c447a850d02c64b4c85f91d5264e1374032806302b20644261862b068e4c8a0b1c4d302c5143626988ff02c7049c7d189048217042c4574111a1f6422a085c10b11fe049c80580bd017214044308111120e02f405c8501220e11543258127020a04740b18895061e4ad438f91570eee1e7c344914f0a2216dc2ec83fd0b9224420b1c127017a02e42808149069a1d5481b411190c23b0c3258105017201940318021225a429c7e4848d220a04440be81751ffa1d4c36a91f920c2097c3f841118c96019485380631f9244b424691050172008408e81751ffa070407587530d9e485c0b1410b817a02e4280845f09b2130c05c802111ca05ca076c8af0dde1434405885b024e1ffc31f8059102e03b444088fd0942134c22683d709261dd43b987ed0f0a1a24285850906ca0d9c21781e51a9903b6377850d10b622bc40b8127201a126c457885b024e1434377880b017a02e428080ed0222) (q (ReplayFast.packedGroup 6 0x10c024863d052603c429880a31a32319c390817d030a204464c40a38cfe0a4c21080a324da314a051c63b00aa08dc10181f7004618f41568fff00920a4c35c881124da317c62d8c4705aa00e403686a10d561c1c3b0827d0a0a11242b485b318ea028c627917d0946059235cc67f0d0218e4182829302fa06c43908c5f18b615a43af86a5250e01cc1338c7918ca17d41aa8c7b18d60c9c3e845698a0a112463a842703aa03ea298c63d1a12350c62b872102fa061464380f380a6048a078c0430576350c20b80430576350c02780490c7a352c078806d0072321c04c812281e310a46e8404385fe0c141498397007a010c07982bb1a9e0f9c03686a50ebe03c43f08d4a81e30aec03686a101e2353c024863d0a0a3554675809702461ae464386af19cd09ae2b08d3481e70e5c7244043807a3424691922507ce314c079804281f718ec34083071936355c03e927c81e73fc435840498c76214407d826b029a354c024826b01f6052407980d501a2348a079c3050c7209ac1aa832701f6053407a80f3009233fc6168cd90fbe224a135c0fb01e603d4678863b10a23504024802d05fe332c3078617068a094c6b4825f03f2324207dc0490c7621441358c87007203ea135c049007603ee07d86170c2a04cc08183050c7201240e6815106aa0c9c0db8c2501ca18f461884a107ae09ac036924f19a909ae17f802d01f6185c30a81330206183c1828639009207340a88355069609540ea86810cfe501c1eb85a71ae209aa07dcc25009218ec428802d0c7218f417f8569026a05140a380fb04a6345c0d78cf11a8232546b4817f04be248c48e8915123e24a448b844d0ca6134c87e85330a6115a631d8851009230940108027193630c42138c411a9e321c01c8d7f0c7215a2620c049184a00840138c9b186218e431e8c410942012401d84271aff0f5c655cdd100d93106024803b01ca309417f8021004e326c618802f003600b41838cd518821a849178cab1baa20046fb907f087a169c6f4825500f60e2c3458d749957109c31d86390c7a0ef46e492511bf616c42ac8cc31ba93106024802f003618ec31e889307ae0ef46e483dd1ba930c606a80d11a46053c6dc4c25809218ec42880e5060a354c01d8c25064e04d466c81c70256460c3538c2d00da03546f94c2d809200bc00d863b0c7a0f5c1de8dcd07ce37ca612c6391c31289e5f38599144d3026604855f0ac23792604cd7f0aba35ba024cc31003600bc31d863d00920ef460483f1186930266558c2d060a0c1c6688135180a0c9c0728021004e17dc47f8c39085a072409586d70ec211240678bfd186a02640a59036809332ac6168305060e334409a8c0500ba0c9c31d885118220394010802705fe0a4c6128049181217dc47f8c39039204ac367926b00862ff41588c1900f207ec3478387185130266128cd1026a00b430786170bea31042178c090b4e09541a54c0999a204d460283270c7618e42d8855918520e1c1e787430e8e49ac8c180430ea62ff460481931c7134a60a78c349957006c017863b0c7a32aa616c01b0c7600bc31e8c2d19570f5c1de8c2507b230a2616ccab1859334631c8355184132ae61a814d184130b660680d90c762144608830705fe32ac83f85f5188210bc616875d089130b66208c01005e008401386130c2e1854149926524d633445fe82b10b96306416c81fb04fa16e4616843d22fa031425e8133020532ae6068505187109ae31d885104d600ec809426b81aa18ec428863d0c5e0a4c655806d0d421a8c355870724d61bcc3b090951c1a34a46aa8cd104da31d41588d9503f6112411580a5085209ac84b827ca12b10b42244cab99061414655507f8042009c30b861522f6075c0ea8102a06f185c30a81f5039e07340814c8199021122809c039190d31b66368a0c9d233a446fd8dd507c630c2807d253249a0b1a7ffc031003e4a0275ed26b0f693a4674883df07d630a2756c67f0c7618f402a8421071a0ef22bfc6550bce15fa73bc011079939a6734905b211a097c7504e699cd2099c1308e6a9cd340f41368e789ca3215c41186ca9c9f500c8654a0783aa12dc90348c59ffe099c727480784da0984728426b89a6135448e40ff81fe05ca132c80704d6403c132880704d6403c73446e986c62c0227fc9cf1372281a135c80704d609b41308e7684cb0994733412788aa124a06fcf6d0bd617e2015c02b232a13e2015c5f70bd24b5c2ff812700561ba40ea80c501be33cc27f46e989f2136c2fb84f9082217a496b85ff0ce61ba460348bf86a20d02452c3e107b23ab227fcf7f09fd00ae00c802b1e96404c1de46e9898e140430e8627015a19b42e783530dd1221600e8031077920ae75e83e32251049e8648126904f209c44288bf1056167445248558cba40dc05d482b910a164c45f8591206e20aa429c0810ba2175442a86cb10a522fe44288bf0b32209a452c8a50b462312827c4ed09252bf60878afc919b1b24466503b89be0ed478c5037810601f41d7841e9ee702dc059808300fe3dca802c2d71c49187e30f86290af90fa62c483e307d1221646888850cae4012809c0b701664a1427d4885910a16249a1921aa01f099c137826d2075231e064926c913b472c8de4815902a231a442c89d06c62212806c0830102173a805c481077940162c4921c9f9f) (ReplayFast.packedGroup 6 0xb8418582ad013e3b4c76a85b305ba17943d79287262e097c70947e1887a11221c9c2e106160abc1c9843f087a3bac224c6871dcd0e4e1c98c49188e46bc949409f9dc60b84929820b0bde3bac2178e3f0b66156418582af1892311c76f8685082a3b741c383d9079e1d2492c877f0ebe179404f84488fbf1d4c76747d19dc61d6e709875181b60b74131870d87c2237a37cc42f1dc51bce63b8ecc8a7306dc0e181c71d9e3b3425e91f486db10ac1b682d3085617942d98539070a45f425e81c31d9d1ae600682d301b610ac0308d4c8ad3494c76b45318a6209bc70945318aba0f7c21585310a730f3c92c85388a630f7c21585310a731d7c9f54531800e036c1ef86a500de384a1b6c7510eb64faa19acedb028e3b9217cc42b1dc50b568ee8ece83cf079c7e88ea883cf0f641ee8eba834322d47a44193969e05961b18b0882232d441b18b0a81f729f453140f181a2079a051c4e30839008e01180a3181a34a40118c208147008c18280a3064e3342051c023052603ec60280f11802335c0bd8bfd0d9e0ac415d92651832028c60840f1860a008c07d8cd101e2183c30b814d068903ee0788023009503c60118c34814707ec67c404b828e3082024c2dd0da1010e0738e24804703ec182863901460d5419380230076012c0a3814d0086320c65c81c701ce04ac8c186a700923a44696826d00e1012607d80a30c720c140258147008632e40a68c8301ce071c0788355064e17d46918c311a6210bc088404381e201e4051804b028e008c01d805b01a2010c0de82d7009217d466a8ce1085e497c352806d07c2333a024c0f101a2008c0fd82931d22224c350870719f1010e068802301e207ec051804b029a010c14981bb00920b5c0b28e9111261a8438382f882cb01e402d85f5194a32cc21792d924be4994352827d197e16e464c8417194101260dd80d1004603c40fd80790c2e183c182863901460d54025814706960194193804300fa00ec02d80490c76039c0bd86cf23061a3c353838500da0f5c74885b10bea0944019804f02ca37fc6ea84390221059665f83e11b8d03c6182863901460d540258147029a03ec19380430562008c01d8cc5191e34440bd80d123061a9c0368d8f07c23622025c0430562364c0218639060a028c07d802305620d540c98165004607ec0218639060a028c07d81530c7a0124025819706aa0c9c1498cd901e233fa0b2c327027e0cdc6418c8f02ca322a0c9c0fb060a18e40518355064e010c1588023020a054c19b8d271b2635e40b2c0d105aa3232088c079200903c6078875281f7028c0a781491952028c31c83050286053c1aa832700860ac401182931b2633640fd80e7038e04ac078c6cf24ca33e2074ce751be5028e31e80490086028c07882b100460a4c6c281fb192a03ec0be819319e203a467c836d189903ee0518307060a03ec0e781f481f718f40248043014603c41588d8500460c1c182815703f601e402d82931b7230c40fa81b703a236fc21682d70e1903c60d0804a8147345c068802300860ac46c281fb00b6028c136825f1b8635a42fa80651b72371421780fb0d4203c444940fb85b201e414987070f1209f40db81bf0b7203ec6df843d1b65028e68b80d10046010c1588d8503f600ec149806b0d461aac37987610456028c6d784171b6636e4214844901e30f846d840a38a72370c2fa8db91b8a0f9c3ee4043804600ec18280430146035403686a1245e03c4632863906aa04441938c4718e6053c0a38c5302f6312a088c14d18e503c605180d500861ae2051c53100871a040118217058e012433f863b0c720a4c1eb8e910bea16c42ac804318de37fc0518d7500ca082c4118dd5064e0f746e48df3084206540298ca51b720cdc0a78cd50222348a051c25f262e3af437c40438d02008c10b82c7060a0a4c06a83e118d6010c93a80a31046376c6d88327066e05340a78ccf193a044468e40a38c7235a46bc8355029a051c0a783271916330466b8d0c80870a4c3824023866a03c4051816501aa0cd4078863b24f2010c17f85690046319c65f86ab0ec21124213842d085631d4995923a80470cd407881650ad2035431d8055046e080c62d802318f610bc2248c6b0ebe15ac92c86a50e5f1cbc3db4023866a03c431d8055046e080c62d81650cfe108401180d524f2010c18382ff0bea10fc63c861101f6099c62581b71c3515a60b2829301aa49b20b2c1650ad11ae6149926c8ad30cd4298cc6f0526231a078c3350526315c06480f124d90cd62b485310576012431e8d4707c21ae42fa8d59066a0fdc3e887df190e012e02581228fbf18ec31e8ae10fea166463647d18576351c02185310ad210ac1588d3900b605f40c981a119ce321c0748c9e866b0f8421582bb009e18f404c844902461d7c64386a506691ae62b482bb1a8e0f842158531056234e46ae86b9082e352c2dc838b0ebb1d7422446b985760ac469c8d5d05b215a46a383e1085614c403c807d00860bfc6a1803d070e1f446a586b900ca4ff469a46b98d7210f491d47d18fc216e43aec75d1afa101235ccd5500b6072c8f545698576353a298c2bb01aa353a021c2ff060a010c06880c91a1248946294043808605960b282bb01e1059605180f19dee353a051c3d70cfe3ab4212404385fe0c1414980431a9e48949368c6e8087)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x95a140c43d1dc103f68239292819b0a7477140a5859600b4140825305be3bac76f83d105020294072800d1892311c19383190ad215642ba85f1019a3ba407e84671d9a140c77381630dae1d2c3e983df1dc515a614082cb005a0952098c131230a084a2a8c7c91d990f46165802d05220f42066c579019911262818ee687a30b5c76b4011838e017414e83d108761a843529211245e04ac0088edf08561edc58585590ad110ee14e83d580da0f8476f43d1838e001c001803b02563b4c36b924d0e9615643db8ede865310bc16f925e85eb0c6407e88f880e31c0490c874b0d420f3c0038070837f0bd40e481bf1d9a2b8476842f587c20a7421c806105b201e437f87890d86460c350874b05ea0ca42b58ed5249a215c7698327007601bc5fe8ecd091e39dc0b1432980f20b6421c8061053a1b0c3a587890d420f8439742f580c20a74361874b0f121a841f085590e5d0a5603c829523d900360068ede853b0354709428185b63b52097c3d9187d0036771800d1d9a073c76881d70f5d0036771842b001a3b540db812f1da20364140848f1dce0754767920905b60cb43ef42819dc604bc768842b01b21f04709412f9dc610ac0068ed5039a07447098ecf1dce035424783288173034c709406981a621fa006ce13017201a40e78ed101a2016c0eb8ee7001a06dc03586a5025e208c76b8b0b085a3b8a097c43b00d102e603480bf017202cc6248c47007600f47698edd040609541298659067a04e43a840699d9a01a476881d11dce003409783d1031f1a1c775412f9da2003406080bf017202cc622820304163b4c76b81ef03da24644f784d5031e1b9c37286790e6e0a744db8fc5058501a6709800d01a201a477583d10406082c7698ed7007601ac354871b050215443d840699c26034400681b70df21c1c0348001000600ec7128ed305a60b6476c92311dad01a6006870701a206dc034806b0012493a034c05b001a06dc06882df245500360db80bf1c260034922925304b23b4c4878ed7064e237c775807905b23b3417a8ee31da2300406a81cd24123892006cbfb1dd215d4775800d1d9a075c224400d97f63ba42ba8eeb1dbe10e4709812f001a3b9c0e88068825f2fec77480bf04a6080c7698edb025e16941aa412f9c263b6c1348ed906f201a617a8ed0801b3b7c2478eeb0ab206dc193812f0dae1d2c3e983d500d2003400882df1c492fee70981b7017e31246238bfb04da09bc7738ed31db63b644959245066e0ccc19383391d9a0a0476881cd24823b3c90482ad0ea61b2c36792171a3605a43438ee1094646ac77543d1817e09542ba83d11dbd2fee0eb81d117f63b321e8cee9017e094c09b8ecd07a2123c77381d117f70a0476843d1817e094c09b8ecd1dd20c9c12a8559036e04bc36b91830e961a9c70983e300e2001c1e8490f9da609b413487b08fa7123c1e94707864e208c76b82d900f202fc12982031da6384c37c87d285eb0a047748e1301a206dc05f805b05ea0c9c495882304b23b4c76b85751dbe3bac21c8b0b0d4a224c1f08ee285eb0a047748e1301a20bd476982691db217d47758edf036e0b7c21c8707091e3b9c0ea8ecf24121f7e03b8e248e0f385c72e8079001a3b5c1ea855924a50bd61408ee91c26034405f8203248a3b7c2ac85751dd610e466191f11db90a0670980d1017e0bd4140826d1da624ac92683270ab23b7c1f18c411dce075476787530dae460c3a586a700da001c3db8ee285030bd46188eeb1c2603440db80c1017e016c6248c470fbe0c9c3318ed300761ffc129882300d615642bd81f71dae1a84352820d1dbe0b5c585870719be10dc7708ee7121e16cc14047df9c26034476f83e3188201cc77386a103aa48bc3ef42f598623bac70980d1036e02fc76c82d106e209bc17a832717f6321217ace1304de0dc416880d112563b4c01d82f505260a5476b820b0e2e0a2c76f85590b8a337c7704c319c2603446188ecf03aa1122625c82300f23b5a620c0d1091e10dc3e08ee298630b7c0db8e1300ee3b7c2ae843907c63404618826d04063b4a618c0eb00ee06dc05f80ee985b0c9c1294c2582563b940dd814f1da10e8e39f83a297fb0b8c926825911be3b4a308c0e10c211ec65fe8ed8849f156477182e71dae01e41718ed905d63bac02e82cb018602fc06d842f0d864b643d892170bca16e43438ee11dce140c25184bd1d9e48240b4400f838e01741968c2524be49ec943800f049d3096004800b22913066166829505ed30362808ee6980310ac76f47f5891e1fd216ac1bf1da20b547094bfd8bea3ba2585c07905ae497a46fc25f1db60cdc76a4751871e47ba219cedb066e3b3216ac75b00c23b6406d8269007601bc350921911be3b5416781f90ea2092c7758327088210fc7738ee1086607240e282d51d99237e3ad8ed901b609a401d806f0d521c6c350921111be156453e8eeb088210fc7738ee10426123c7668ae1828a3b9253eced904d2036c169925305ee0a5476b48df82be3b8421f836d1dd522d69098e130eb609a401d877e8feb04ec76647af8a0a3b9a3bfc0d500dd1d6e1f08e128d731d6c76a820301b61ebc92c877f087201841b6855924a63b5c92381c71d9a095c21dc3371db50db61f084390f6e057c1e986b91dc213bc1b68ee687270b64985409f872617147758ee70876) (ReplayFast.packedGroup 6 0x12dc0ba400d80220034175928e801b3b8c03280111c2600340108ee9104e09bc1f580c500c63b7c2988eeb02c6110421f825b1dce3b8419381cb0866123c098821300061d2c35580cc80c73ba476f85591c260fac00880b90a623bac21f8ee102be1d2c355889480430044709800d1892311c76f842b004215642ba85770ae63bac169806300de09a47698edb0d7224ac19b85e506663b342d986870c5a071c773813d1dc210f425c8d2080df02e470980cd006a001c01e803b0f6e3b7476987490a9e080c38d832f0469018e70986a124220db2010cedf00220bb4709800d248a3b4c01d8269019a1aa438d8a7d04aa058c98340119db23b7c0378e131dc60a741f0842b00220cf4770401180220034041925d1daa3b7c70980631dd217d47758ee305ba0b9c12f8ed31892311c0108685057229d411940219c2610ac14e806f082a330c76e40119dbe01bc0318ee91c263124623842702521a0c00882950bea3bac771824f1daa09dc80782810aee0e4c770843d1dce06fc76b809f004218b21c9ce1307c20a7419ec74102bd093e14984271c260b74173825f1da60ab476b81bf03fa093a173ce13053a1c3214ac30500210a064118663058d0046031806f1dd217d47758e131dc60f8414e8c0f084e016c14a8ed505023b4c76d83791da200440de88231dae224c3528b0a852b384c16e8edb06f23b440de813d0fc23b82140c6b5249904a676f8c49188e0a040948c0e85030a4c031806f084e3ba47098c49188e17d47758ee30d0a0abc15c8ed71da607ec0df824f87263b9c2dc8280825331c476d40cd87c21dfa037c06f1daa018c77485f51dd615ac76f406f8ab20332031ce1300c6156403782e6819b04a4709406f80c6158476f406380de384c0328ed504ce018c06682db014901be4138e13001e00346248c4700de099c1368ed51da63b6c92e866304060ce42138333019a1d4476e8cc31dbd01be1278589052a160414a824f104e1624006925d1dbe187c7718e1307c6209c0078c49188e0a740378ed30cc6080c32c87511dba05a401e874b0d561dfa14ace13052a0b9e0948ed485ab083412a406f9c260f8c01d8427001e003466f806f1dc21a8421e92111dce0f4c3e984330fe90a561278eeb1c260b740668edf08720f8c34c424f904e384c00682e51dc6031414e83eb087e3b7c770815f0e961aac14a82d519be00ec769924d049e3b5216ace1304ce09b476a924d1da50a564138ee31c2610fc7708edf02be1d2c35584411dce0fac14e824f1daa15ec0368e13001e31246238003007a00ec76e8ed30cc6080c3a88327067a1542127ce1304ce01ca0e0c00d0a0a30320b4c42b07b22f7a0b1c2ed1dd611047738061053a109c101820b1da63b5c16682d5052904a642b8ee301df3b6c008c327066e004476640a59d9a071c379409d8a3e1552010c3331db5003e76f82f91dc600840668edf0eb6384c007874b0d5601ca007cedf0eb6003c775809d1dce008470983351d9a029402e812902c603341e88c0b042614e47704021801e3bac0778ed5013a3b9c010802702d23b4447f8e1304c63b620b4c163001e3bac1e880cd02520cd476680a501ca06ec8f9400f82520cd476680ef1daa0334052800f1dbd058e09480ef1daa3b7c19a8ecd014a03340b18eeb001f15ac0074163825203bc76a83351d9a029407282e91dae071c19686928253033476f83351d9a03bc76a809d1dce05a476780e502c606ec0948ed10382384c0c78eeb1dc215ac1c58ee30f6e1d1c8c18c251db5058e19a8ecd01de3b541968163066a3b3405280e51c4a027477381691d9e0084013800d00f63b8421e84bd230e03120b1c09d1dce05a4767800d0186058c03d83c11dc1058e19a84491d9903be04e8ee701de0b9c76b82eb1dd601e405282e31db202e419a8ecd00ba071c361817702c6030c00684fa82c705a47678edf094612f42038ee081df384c19a8ecd019a0294072802d02c6071c07741c1888213da0c7c43d1c99058e04e8ee702d23b3c006807b07863b8204ec0cd1dbe039419a8ecd0382058c921809d1daa0724247805d014a49ec5858ed705ce0f440c741c1813a3b5419383351d9a07240168257049e094a04ecedf0a063bac2b583351d9a123c05281c1013a003a0e0c0cd0381140e2818ed9066a3b340e48edf091e029407282e5019a47cc1e8c02d00f201ec76b83d11dc1140e19a8ecd03923b7c24780a501ca02e42b48eeb23e600b428145698fa23b7a281c07900f63b5c77082e907a3171414841c1866a3b3405281c91dbe123c07291f282d305a476a83351d9a070403b8edf014a03940668ee308560cb47124169805a05a41e880b9049a3b621e8c15d02d2140c01683d10ad1140e76f83350042009c016800d084e10e421b8eeb1dce0bac12d80c50632040c233918682d303342818ee90ae615d40b48edf1dd610e42b4c3351d9a01dc0e0844981ca029471241699dbe3bac21c83351d9a070403b805d014a0394017802d001a0c9c36b8ed90172094c41192d90186485c0b484a30b964a4c7708d1b0891140e76f82f9066a05742c4857d05d603342bc8ecd038201dc76f805d014a0394017801b0042009c016800d1892311c37f91830ad2058c77384410a06119c99e82528afb3c4430f857d0c4e040a36bc2e30ad300b461643d1864e)) (q (ReplayFast.packedGroup 6 0x1d263fe87491d6d17be2f785b098270ed426f8f5c981b4ae4190860b1f4102e624d80b88407148c10185529817302c0c181811ea9302e000817f1e11300603f8e6e90e721cc1de4bff80ea01ec77d46cf81b20ca21d1c3a30d9d2ff68a9848897f711545cb45fd8cea18b4232c46708ca00ca126c24d1fde17f25fcc81101e615525fac04d046d14b629682870b952f7e38b85ca9617119c0814af981022ffa47cc513044a23e2570c63d17f1281e45389fe8de711042fd43a5874a1bca376c079059a497a105c5d505e2088c105410182021bb4503848484931084124841c94fb4fb454f85d317e929d634186810cfa304c15c84250a9e17fa4c4c2b90bfd243e2088cc691f3163c2a147e388aa139c3f147bb86321eea47ac49b0199237e944917e8f2318cc3c842b7856e0afc2aa84170b9d2366323931a918b18c47b74131826217ea43fc87f15be16744ed48b58c86164c32f48a58b2e47243a848959316164c48d48938a32305a43fc593284521ae03e82c29053095492982e30585048e017801f0245201e320931a8fff2a944a9810f160507ee0fd81f920ed1fde0648c268feb0d8c55247e18f0e3c8a3efc4d512ed022e065808a8fa7134c7b447d193f217444fe47c9958a25d43e0c10f16d91ee62e3862c8f634a2419147af82ba36423c4c5d10cc11dfe22a84f509251d6e08b811f006510ee324843a8ea3134c9ac474b8c964cb23a4c3df11491d1e26c8f4e881b10347c140f1837603c20c6c4d70319062e26a818a8d1b10c434647458ce6405a097c42b025d15fe2d2857e8e83137c9f9472f819221aa0d6c30503591c8e26c8d3a8e2b01d441441d383a647d2386c63525dd1c1e2e8935e848f190c1234701823a3ef237cc5d513111bce26d915883530d5c0d446e589ba509a36bc4db27751b0e26792708d730c5c9c346b58b2e4192353c6310c6e2be20cdc051237d00860ea80f50336008234cc2e90b8a347a0f3c1e71f31183630690ee8d27048408c85268cc7138408e80bb0936369a30fc4af07fa028a2d6c5ad075e463c30d93f48bd713b46bb45e599760d2a2dcc5a9268515f62d2835325ed15ee1e3857989da23822bbd2c11bb115ce18292e5035115a632a8f9d264221cc175892a8aa313543d5453986b223d2298c4d30fed140e128821489f74bfc32f44bd889e4a74258810527c112e62898c1681c70d5c07144b7821e41c2243d0b91e4a0a5c866444989b610341d48422887714642ed856e8867236416144078a3e02ec1eac3af1bad0f4e65685fe87a3137c24143c380a6402a1e0c7bd10210e4e2178f6486db1354499433d8c6a358219cc225065f18dc3dc86790f261ca419743358baa089c3c791cb065f356c29f42f989a643f2173c1d70a010a768ce8008852b18942e7428b88561f02102c45f0822241c24440638a3e019404e8cfb040a013415a8062850315d43ff4277875e155a137c17302f20754260426d89ae390a133c42509b64a4c20f42618b5634aa059c0a9016607d212dc35711e9093e2858f5b095d092e0188289051e0ba41ba415f844a057c19242358a5a0192105c7150a7d07060e0820b118a08d42828fac846b410c1338e728417201c13682611d02141473e41c18382401c839850520d507060e0820b04be404428290ac841739942828ec883834ca485241bf95ea275c524889915ed05d62f58c3a82d30edc05041638bce47820afd2bf0a8504f6028815682630b0c16486831ef61082094c083087a48e2077c2df0da1038e182837a819b0eb446a40b98766121c3138dd681570e2c3ab40a58e464e5a037c5a30175019620885ce80c7026c05791950515004626993b2801f18a430d8342801b10b40e5878880174b54271919b244900261ac837e8007102c663400180023b440068ee301620702000c001001a03841688ed88003000417c8ede80030cd4766800d018e384c02d81c700023b6477180091daa0cb470d8267191a3ba40018ed28013000476c80091c26198c769803b001a0cd47668ee3038e031c02d88231dae2c2c352843a80030024709800104d2098c0318ed304063b52000c00d018e384c19a8ecd038e000470d8ed480030024709800100763b4c101800d015e094a000c3351d9a071c709805b001a031c9158009066a3b3400680af00f200040058ed7001e3b4c102806300221a8490c806512563b52032c32d0495018e00680af1c26098c1298ed480230034063806b1c25003e00483351d9a384c134800f1daa0cb440f400f989600260318ed5002201bc76e8ee3001e01e476b820b00f63b8400680ab09fa3b4c0048327066a3b340e380c71c26019476c809f825647fc43f406f802200240008327066a3b340e3800d018e384c77183e7249e01b2008c3351d9a071c00680c7015e384c02d878924be1a8492c8ee300ca01bc76c8edd002209a476992451dbe15640b4406f866a3b340e38e1300b6003406387890d4202ac054800f1892311c0328ed901c63b6c199833900de3b4c45a8ede80df080c3a8406581de384a031c327066a3b340e3800d018e384c02d8e1b191a099c1318ed31dd23b64771800380c61e2471286a100060f52031c00d1dc60cd476680c71c2601e40048ed702561d148c18edd0d4e32fa008c03d07ce1dfa006c011001a3b5416780b91c26098c19a80a48043) (q (ReplayFast.packedGroup 6 0x6d21ddc4d309aa252a101c3d5075e148410143ab87560eea430c3b5231d20d62888fa88e1f45e4272886088d3095417182c0877714741dd8d2887f7147c1ea43d39786174c540439587c60f7c71741919e7a3b0c7e481911ff90d0e0a683fa84cf35b4237400f801e3a1468c4203883e0e54133419981364b540cc41cd84ce4cec20f41598aae0ea463d400f8cba346405d8d611aee003c1dc815907a60d0c2a68d5f0f8a4aac1a683a9072e128431d88270b121c3c0e68143026a0cec01982091f6608b4225846900ca20d4668846f04062ee241ac59d0b2228244ed89251c7628720e6c65d1a3202ec6b08d77001e0ee40ac83d306860d3441383a9190612840a98ca1248a07341e0c61d069507360ac834d0cba346405d8d611aee003c1dc83430942054c6508d5f0f86455c41383a91906162441a8cf70066040c1e081cd1b46481a41ad2410bfd0f4e0ac834d104e346400783a90772320c32e8d770942358405d85890aa631ec6958627026a0d0c0818153078316240e68e39106a06621a1c65d1abe1f1495583970942162408284bb19a211dc5068593176d080e6ce85d314fd05664138d19001e0ea41dc8c831ac219746bb84a1017616241e9854d0686056409a803317f208b4101865d094216240ad8ca1234e393c25d8a0f141a246c66b89d082b3209c64183d302ae35dc2c483c119ee0564650825506810f4e41385890aa631ec30d813506890d0e32e8d190176003c1dc882707521ff46bb84a10782055c2c482310406320c0ad83430c3a12ec1e991071afa505a007cd611a3216248c7861b0c5218843138557042e19746bb84a10c8202ec31d8827001e322c09a8345069a23341a2834d112123366af87cd0f0e04146e9906115922b644a4813d89da3c8a007cd611a3216248c7861b0c5218843138c630aae19746bb84a10c8202ec31d8051009a08bc6e9800f027a22440a18137119a13e436bc6d70a012336668865d094235f4a0b8fa51d86448479e9193119a31426bec4db1976130a448c153194222441a5413d80a2162409e815b026e32840fa91a70331003e2c48557231e148c1a6800f1fde49342fc4d77904e16246bacd65076a304c8c785230eb535a605880c103e9358668c936f222601541d488270cb2162428e858304a2320c32e83b5094218ec2fe8e8d0ff1355e6a28248944f2f8c65b8bd49427289c6698a12944f334c5134bbf86b24d6a513ca250b262f8a509c65d0b16289a508c1eb06f91ad635a8a130d6a2efc50842018402173267cccf913e1241e22f84d9120d352e9bd89d69a8b02b49e4457386ae15ca69dc63d0cea117c3164d3191ce00ca694c63d18da3232691cffb0fcd348629285e71ca534761cb918c9a3347642ec8cd31a31346e2f385f69a332dcc2cc89f49a23137c245848509060e9c3ad448b89be1184636875b076e122a686c50103aa131a680c1e312d12fd61608bf5058933e62cb89f899df008c69b4ce7a6122b12670c17f0531239e473848499bf190426684e9232531ae2668c6a99af135c7774b0b82de2c2a3d8c44d021e1ec42384cd389da019a668c4d309aa261a663c27f16c52c6e339891084ff09fc1478b1b1abe1f343c387c516ba32946fa8a6504b62d6c662cdf11983076c2864cbf86ae377a13fc28f04fe2c6a64cc62315c109fe1ac84e10c7a377c5ae8b610a2a1744320827e96370a3c58d864716ba32fc2868c98997f2d5c0ed928d2155158e2e8856296370a3c58f8b191abe134c3e28df514aa14340ed8641163242ac2768b1a8b03208c2c0428f8dd22d1a108c211051d32e6319927e996b0c242fd427f84fe2ae2659c35715c132b626a866099530d743424bbf8b262efa652c4d512d132860579172937726ec4e84c9f842e324264ed1bd256a085c0828c9099370e5c7f187ea9377089c4dd4c999602299470a8ab899234124945909c991f4a7c56243ed86b60fb25fec6270b0d005e00b8bfc95f3005c57c4c01802e30022fec0170bf9119600b84648337005c0cd475b802e1d6a349c0170d250f4e00b83d2852b005c14a4129802e04a2293c0170a4d0a7600b829c82eb005c0ba44fd802e13f2646c0172679322e00b8d44985f005c6174c85802e334a17ec01705f923fe00b88fe83df005c0f74195802e0652641c0171fd931ee00b8d8098f3005c6ab4c77802e326a63ac01719dd31ce00b919c98df005c8bd40c5802e0312019c017006531b600b915298d7139c2bb44c5996a1312633c35927bd317e1128513061e4c347cd4c5b8a7614d44c24c5391c616c2627c5d50ba22a0a626c5251e391b5627186d4942716642c58a128d6f13646e74625802e18920b9c4db0822360c262916b08ce05ca13fc27f13e10f461d383d0813f034c04f4307802e026484e82ff060e138c82481b3180250642058409154200b435b4c4b9cf615ac75243a1870e0e82624c44d0679311e10b909e988b41b4761825f214d305608792ea84bb097460a4c419cae3a7c2828e9a897b134c27484bc987f0f748144c3b89b2378a46cc30f11b130c6289815e8d3f1a7c26b918c817b02f47da4c27984e414a616c6550cdd309e2b5905c97e7394c3138d82978b09a473f4bc18ee6492a51cca3917822fcc2cd8bc4978316542c78bc09473285451b858d147130963a48ebf219e44aa3fec589203d) (ReplayFast.packedGroup 6 0x19746638b85112a07fa4bcc2670c8e197c3e291cb135e252644a8926928f2b145d7864704ce197c3e291cb112a282a3f5c7eb134511d63038474906b01143238267106a197c3e287cf23961ce464e8ac48fd711343f5918c91d33f3c1da8f4711af08bc00b4835808a2e94022864704ce197c04c8835173a113469f4835823a0c1c6238ac48fd71fac1cb85110aa91f4e32f87c50f421e3c3d7c51526ca368c43c47898ba63d42385c5190bb6305a378c2b5083d0b6668a8f8519fa0b6438542038b560f546e68523246a080a345c991132e0f1c4c345dd8cba115e22b80ba8917134c522445787aa37342918e631bc608c20c4cf230f5e0622022c36300890fce2698aba86c3135414c434388ae482a195c4d5129107fe687836083bf0e5c61d4107a0763d1c245890281732e845fd40458172177413381df06861f4c323865f0f861dbc3e5879d0f8a4aac0228acd15922b2c567918c808b14bc323865f0f861dbc3e5879d0f8a472c31892b5237a1e9c10b80450ba6444c195887b020e2e3c5ca88d7173614641e381ff19090cae4bc897d12f60cac4c1434383be099c323865f0f961e7413b8acd15920ed49b78ad31ba2273a13bc2670457191c32f8dcf0f8907fe2b88457048a1a2c0ff86f10455077e13386470cbe1f140ef83f315922b444748aca83bf099c32381df128e2b4426a878883bf099c26f8c9b169d02e62ee864704ce18c40ef85ab0172197c3e287d304ee085c44e8acd159637a441a40b98b56126c1d980b9068644220efc5dd0c8e099c0ef865f0f8a0fcc4a38ad11b2a2b2a1f9c7d3173218c486d41df84ce126c8eb83f30896169c6f481df02212e665cc9215130120d6955844d231a20d49794acf872e0cac9b78ad28bbb1774567865d0175177656782670c8e17746d38d891f8e174c5314da79b9a085c84f8aca959f099c32385dd0cbe1f145678da69b8f02646c94da784ce191c32f87c52396369c5cc8ad11b1246f49a68217060d369e323865f0f8a1e848e585d11b4e36246e34acfa55604147578acb196e2b322eec5dd04ce191c32f87c50ef204741da8fcf26f230ec10b844b213e2b3c56684e70c3d1776133811d0326138432385d119364d949bf8397099a17726f5c22d0aa937a61878ab69bcb0f5c6a64dd393fa4e5c5384bd797ae287c44ac2252379154695392b30c6215447a888951ba6290448b4de39f8e02ea6ecc5151c8e368c7b54dd38a2a17441128e469ba3146412283c70ae1373e8e591bd119a4ad26e6c5ab04ed046609081191915372667581952831290626a8f50937326e427f8223148135f61338631141a1e9c44a8d7d11f615426e3cb9914ee47445654da78ba2369a6d9caab165623ec52b432b889a191c1954805878e20126d3d3e90a2a4d946d1c217072e145a6cac5d111a50cae28c81df078e15c419588048aa315444a14a398ba64bd22eecc3b159d0f2e28c85dd079615b2466c217020a3f3a183c35b060d1ad635a8a388eff192c3bf428b81a20a2a206c4db081902de05880b68a4314844664bff80ee2ffa3a0c4610e81187e266861e9b27134c7f94d3f89a634fa6c8c05b2455363e02d9022849f13341274d8989a619821c9c2d3072515a62d08568840b136c1024c858c6e4c3205bc0b71909170647d8a508a2f0fb42e08fba87330e6428b853c99374a9c3e291cb0f1e145464d8f6a9b0b46345344d1da55634726c0c1930baa03ea02bc09500ad35fe2698b2a9afb13544964d7789a613345b34bfb97f62e526b6c105187534665958ab1227a257a0ecc1ed0a1905ae2c58110826705ac09981d8968346f458442679682099c2c4901f001e04442c991449713191c9824a1389d22e22133cd191426099c2c482771ac3398c9df83d499a333444fc858b13f533462cc8593170531ee1d683f694272d0413385890bfe4ba42fb843f0bb231ec5094199809a066263dc277075e4b5420f4b4184ce168c68c4ad98c76466a0f9c0ad016207cc14e4a5d89a613544ac4a0d941a29742e88a60941b174c2ea8b4092171134827489589aa257a1f9c3ad07e521fe59185d314a9099e1338d771215099e506887f04ce2252551c4d7021e4a4243fc87f141b197405d890b84ce1ad243fc26710fe099c9e18267001e16742c889eb0c8e46c43e291cb10f6249244ac87f2786334489e8894888b241c6f54361a2aa1f343c3864703c613541af83611f86143c223844523d90fa61f4890b1d4a0f94758430395463a6c1f190ee84cf162450683c5141a444c10b8267001e31ec6af859d0f8a472c56c426786062834889821726de0e5c32e80bb001e35842ce8cd10c82357c13387c50c16472c18f8ac906c62aa26b0c00f09a619046af82670f8a182c8e5831f19f3273c1b189ca99af2c4c4ac813d164d31ee4e9909f13c5314684f8a42860731443fe830316ad2b6658c91bd15ad0c0e506911326de314410b83970cba02ec0078cd10606427c22c8ad898a331442ce89f298a31ff4628430386062c32628c59d001e283432e80bb26de0e5c889821718f63142181ca510ba61ffc1814c7ba13e2732628c9ed136a245c2e984d70606043c4e54a0fa3964e5a506c00f04fe167467c4a09829605341be49d1876a155a48dc6450c862bc2466c3a9231d11a692984689123024421041b5809a01440da41ef83de)))) (q (q (ReplayFast.packedGroup 6 0x472c4768c91112a27cc43d891899230c1495387c322ae2f9c52e4c5f8f86455c5f34a5d965248544ae48ed86ae0eec18292a70f86455c5f38abe877744d430a861318d50d8695387c50c6614bc47687a707760d8434a43bba54e1f143c7894d0776117c6358a5d040923b62ea8c5f14a223b47194c5f8baa317c51e4c8588be31ae7298d830bb2507a62fc8ed1c6628fa626c4ed133912e62ec84b893370ff496346cf8d221b3a29dc10f064a14ec71349558a4a3232462c9d5148e22645784529821e231225cc58f0971140e29485028a5718f44cd44618a5625521e8c46107a130fe3198d1283df4eb40f742b78a3e0ada3d8c4d70f61309631b8c5e8017380c0054bfd861e277a5fdcc351b5209a46a945639a4a17642b14be7a41e23ca505ca0b0cc1162e2c589db1bf227aa4e1c9c30b162712004c1f100112f5e10785ca8ff717643fd46c18eb630ea08cc62702321b0207fc45f09b203fc69d4bc589c2006c0909420977f13845df40f781ee2fe2281c3170a0511fe32c847f0d662ff410846f38de614025d7c4f9220e43c487f8e9d07c2505a5d2c2451e19180e08786031c56197a3fbd0571d3a09a486340ff81fe130a382c7050fed073e4c1828f078e04420abc15b02ae073c09d4ba19266295443d8a42973b0fc42504b9b9d8202ea5ccc44d123d2e567b692a8971f494c7444b4589a626f227dc64509f52d062928586802b0e2c00a868c962b088c4bd4b13820a026a567c44f27f11ade35b8b370c9e2d1235bc6510ca62f9a04dc6b70135100620084d109ae2862566c58918c6099a1c7c38f0aa9259e325864917c51fbe3198966871f0e3c3f74a5d8a223542529c1750b95092e312824b0065273e4e7900c941b19143218be2941718044bd49cf8c4e3b124e4c4d3169122064408e34935f18cc67649a39cb2409c1f38c3e8d3f12b44be89830d3e03e24cdc4df1bbd208e4118e22820705c408149918cea46d24c3c52b0497092c4aa4983a52e2d2a415c82b07d64cfc75a45c18b822f4c268899a92fb2d241b18b0292f718cc85d4979881a136c7b9803292ab103c2e7424f88aa093a261d3b1098523ae33d88eb084925262e986609047208c79b494785c64c4246bd03507c240ba43fd3491f020f747c3485d805e0ef242cce8f21b20f8486945818bce160436548418bce313241ac5230aa9208e1f08f2e900b208c140810a8f831f0473c455fa49a0dea2aec55d0abe158487b455da106157484747eb9392334c4df4541a82e3f24853832d0a811f4e365810b0b611f0684183e1210d022675580891d691ece2e585cd0106189238cc719266e39c4131904c8e3341f45e290408df739c483483e120c5014e02983bc80d70b3c03542fb9cfe42641f090a080d7034c13182fb0e3201aa306d4171f6e0cb48454037807200dc00043e987d230922a8c7030df60f6437e430386061eca283c60d0aa2141c74d47b39d42440c1f090f48cc7168497b45c189ae133c4d54551a68e0f6474a45199cca3e7c73044efa62a197a04dcfcf20760ed426f87b3084a013400b8f47013602c4949919688032484267891c87db103464143cba3ce149c64642e1a13a0fb41708fd4831319dc8bc935507fa50d2084c16f0065041e3228660808b041c0228b0c820f041c02281090312080e2698b028313099c02283b50312047c10b84d5099a250c4ae81df9ada3e3a08fd03b1f9e366c08b811f191506261da811d1876133458341098212041c0228267254e1f149598d7d099a06242698db283130474584878f0b823dac0ef8aae8213041c02282670cee15440c48109254e1f3c39c87c5239619dc08e864119221f4c10b8b411561062695387c50f421e3c33b8a5d1bb235fa084d2a70f8a1e843c78677162e135428a8e471ed6368c4aa4107820e062402282671ea204242e9804514a1042695387cf0e721f343c387c30ede1f1495582030bba0f2c42c885d15562ab44a19171231a078c7918109072e324c1b9842d09de4dbc16880db156638944028d4c879717741e58b27242a256a1e5c5dd254e1f343c38cd70ffe3632101caa716262c5490a844d1b8e25520c4c107008a099c31892a70f8a1f3c8e587a70e7217445068b17156234645958dc71f46182c0828c9f063d041e1338045254e1f343c387c30ede1f2c3ce87c523961f047a885d3076a137c32e8107147a296452988410cc64dbc7f18645040624b452f8f6310fe078c7a28f230a320f2c98783c705a6143c2778497088e3892083c267008a4a9c3e687870f8a1b8c81d83b509be3d1c08387eb106a10040828117023e06246458aad2072366a200c8d708010626322903b09be041408b811f08f6322c6cd821720c2250c0f1818918d62aba41ac04515fd1fae1da8cea8f8301141338f510ba2283458b8b33254e1f343c387c1027a257a3e0c099023a0d6c1bb81db1b5907fe49f810f1519011602281ff158a191c133865f0f8a472c6e94277a72e249a0ffc647008a099c562830f263607fc13b87c1008a20d456281ff04ee266426982670c8e197c3e292ab1c66085c3f541ff808a2b1418788350c8e099c4a3865f26361f148e581ff1292043c5eb4949935e191c133865f0f8a472c4a48ac483ff191c1338ac5061e4c6c08288f512f22b14187864704ce197c3e1872b06621f148e586e30526) (q (ReplayFast.packedGroup 6 0x15e0908056962b17142f94b0b97262e7c5d88377174d2bfe0f18c9295f30ecc08c918e9423302c7e98c0b24c63d32044c089223928062748c4c82b333dc019822f02b1022604483e107ce445a4e1c5231bd526e63138e8b18d926c633a84db202d25fe6f891b322fd21de276887692ab1ef464548ff88223a0a44bc11f076a002c21248918bb6174c9e3488b89b6104442d487f8cb24dbc2cf9113264201543d248778c964d542db8f288c3f0e5c30f482b90564502435c5d91067147c72947f589c63ee2395c3a90772320a391c45522c917de0ba85f68ddf26c40878bda8dd70e5c67d46d7821e2882367ca8f021e2502078c5d501e11aee6759419072e0ff4500469f844a088c5214599899a4cd22cbc35b0ddd162e11290d68af73414872453d89a627ca245c4d30916088c29e448b968a089424545639a964dec1118a488a7b089c4e9446190fe20ca04ac3b1012a33ea222c359142110a61ce8376880317542004423889a341a205cd230e951006113897a874b1134327870c86ef19242bd4361889a0cd627691c4854f136415342d79b06394c032880b1a8a075457c42a788be130a02bc3b700ad0a7609a8b0a850b133443b427982fe1b32078c22701e10806205820081e318cc078416789a6059a125c52f1371085633989548127024c5e241f382ea349209fc0bf018217ca094c4df08c20e9c20782b508450206040886a81f7021407d80ff008a19cc297812901320d6c84e81f325c904a6011916e81f704a407d413386c627aa07dc52f026609fc04280450cba0d5407d841111c616c4181413381fe4e9c09f8085254e1f1402285250bce394c099413f810a011495387c50f1e03ec2979195072e04446c08ef881f702142978d8101f63d4447d813e826702142978d81026507ce27180951d7107ae14292b0837f189c312816f101505b6207803282cf13345cb413f899a2afa099c56326d223ec9ed4085810a04a613385970a5e09fc0b18cd081e31eac980897a81a740948ed4085810a03fc1ac8ae122d6029c08e8bbf082e028205ac0db01a63a6a042c0ff03e2143407f80b522d2021205ac1f101fd028e9dd80c4810b03fc1ac84e3027e021405a80bf051a06dc0608133025214bc119800901e2059c2fa85830e9e00c48cc92930d0a028c6968dfb1b3237bc6f0887301b201e416b842900c237920b3c0ff09c604fc29791e10b0e1d3c0189293077a107209fc6191e7103c607f835906fa06dc1b7817d09464ccc372816d027e282467f8cd91a4e30d40b386eb01e102d607f81330a5e02d41ac812922d6138c32e837d00120a742f691e104fe06fc0f5874f005a00c48ed83bd1a5e079a0f5d1510c32161a0dfc4091efe33948ee84a1032e054a099c0ff010a138c1ac865d0a5e06fc9998359025208cc1b7817d0012215c09981b70dca28242224133846602d4004829d1fbe215c09941bf8c82197c3e2878f03e607ac0df4133a2d6138c2048133098216c405b41f390f22b1447d8a7083d708941b093db1ea106fe3bc92ab01fe27dc25e89f2826745ac2048ce526660e940b78617042a00ca094c11b27c9021607f9169201a07cc0428009060204cc09488ff0b9104ce07f9169010a40340f9916b06ee075440584f881eb36fc68b85051b71021607f9169201a07cc00481eb01fe45a407a80091ca20bb404a8085201a07cc297823309c60d646ef861722d60df41bb81330496085413c8d8301fe138c71081bf254e1f149558779066a29ac25e8a66837f4a9c3e2878f1b0614bc07f84e31a5e05741538163037e342c46242a7a5561c4c297827f080217541534377a2d240340ba8ef5053903d607f916b1b0645a480681f309c60d646ef80091ca203d40f5c1eb02ea3bd463940f58a5e08cc07f84e306b20dbc0be8377111603d48ed8a09036e11166a98d791a4e30d401d86ba884f23ec53343618baa28fa198c4110889062e2ea8b1482d70d5c44840ff81fe165c297827f06c201140b1836102d603fe1b080ff06860d8432092a70f861f348ab87870662062c9734331a54e1f343c387c30e56455c3e291cb0c820d84319897f1ea212b47a28aff11b238cc1878331021a087429992f3169a23cc22d8df119be0dac44d86ce86871fd455b418b895a1a1c79140ff86c21974022852f09b6104447186410cbe1f143c786e30b16117c36b82050e46202c42d827f072e13940ae81d501ca196c28080ff084e1444210853d0a86021433b859904520874320865f0f861dbc3e286e309d604444c184ad05be4d9c0c5903f238a111c44d8897037a0d0a2cccab7031612b22c5c3610cba01148ca83970d3d100652293d914910d861b08589203e0d842cb85890a5e100463d827e88030d84200836104ce162420884db0bfe0c24124440184ce16642c4852f1a36270c200858a9123136c20891350c2a184c2608ce51ca6075444881748ac718cc3d34361a54e0d8464d83570ac61f2a64ec3570ac70c142b1436186c22b1495387c523962c3444a89fc99370d8464d92a70f8a18cc64e8a710ba24bd264ed2a70f8a18cc2ea92f499370d8495387c50f1e14bc14c8879158a23ec49f4c91812e0ec467d47fb91e61fec96343bb89aa0eea36bc41108be0eb4391880b03aa1b5a476c4cd09aa24e21ddc4cd12b90d861b08357077619cc57092a70f8a) (ReplayFast.packedGroup 6 0x471a04ac3e71cf1023e6588caf0d09004600881b9038900461018d770022023c96e40118022003c2de401180220a4c7cb8095017635846e64095850a16f400888fb07e5023e7cb816102d614f404781e902cd023e0b08f9702d6132c7b980110526261c20881fd11c616c404a8f7f052a320c312808f0e62394c0ba82d7026e0f020f4c0110b7a19049a9828482d716ac05d41618b1216942d483910a7a00440dc89c907e605ac14285131132058410541098372042208ac2f1043e19dc3e287cf0e26472c08a82aa837335dc7cb835900220a4c0dc81e9132208cc1c8834d1a810e4600882930916134c14e41b9837202147cb8d770cea0d64363828483d33e5c6bb867509962b620e1c67518cd06e62658f9706b235dc33a8c070b7905ae2698b6a82cf134c5b64011838605ac00881671f2e06e454f844927b905ae7cb816b02ce06e42658f73069a0d64222837b05fa1024a0c416b8372059c265839103d23dcc0b5439182ce3e5c0dc8a9f0386004404293dc83d3070c0b381e9010a16f20f4c1671f2e06e454f81c3072235fc13381e8850b134c5b441e98386059c7cb81b9153e0e440f89049020a23642698ae682cf070c2de81c3037207a47cb809902ce0d6c2658285042e42740118e0f089319dc22442858cee1a549ed92a722ba0a12224d3db120a166221fc10527790a1633b85470dd60a120f4c4d303d10e462698bd882cf059c2de434988ca50bc01941679f2e132c133834902ce026420884208693003c7cb80d301f60d8c6bf41fd82de119c40541e99f2e034c5b441c586c627220e1c6391f2e132c0e181c51c0219d46bb41c59f2e26449b441c39f2e0d6c0dcc4d314cd06ce26586770e1e1bd20b0c7970e5204569d0832506261ce496884d31ee104262698aca802b018403d80148093012429086750ce64d0405340498cf60424024854f2061012633981091c7e034c33a8621052615541d486f70db21b7c02f81b90d7e029c0208f7b0f5a1c0c34e81c500910426310867d02120d2416341098cf6153c21280d325aa19ec2a78293083a042408a92570dee159438487030dfa48dc36f842b03fa070c1c8410981a6042208ac1610d39042696a920e81a718ec1ad809901a645bc3fa80c111d5034ea04809909c60d6c0f48e6325c2361c08481b3060e08b4069843f2352115a084cceb0752138c6c3811515ba0562069c0d30892042254fca9f15bb16a422b4ad1813206a254fca9f060a4ac254fd40917c20ba480a4a7b86b6377a527c31f07fa4df24ddc45f111525fe31a8c0c912f137c44b492b8cea136c95248af8b56407a453c0bb0b562be244ec30500111f1e1ab852a88eb1dac23a477d89ce13343df920d0efa076c9f843df83b625fa1e7d14f272a1dfa175c0f901af03ec0c940718aea0bac922401389da412c3a54005887215ac03880d7002600145fb83ce82730f7c09c46cfa05639841f0903287bf1b3c1f183df1cbd1b3e81483eb1cb51af606887c70b0d154625184f884ff1b3c5274253a0ba43341508f24836b08cc6ac802f805e22ba0cac1b5046100be01788a7270a293a017ca37114e2a7a00fc253014e007c0178031032a1542129c27f0b1200c412986df0d7a24aa129c74f1912094a35ec5890c42186411d858284ff09fc018889d198e1af42d282570dbe24ae58089f1048a2d7a46bc0b111d522765b185a90d7909fe55c827f0cba02ec3398267160225a444e88d9042e043c08f8b56913b4a9c3e2889d1601011e58f888d008e234e6ba8b1890e714742d086550b0624ac1758f9c90a74aac8e588d30a77135c29d47a5801e23ea1e2c6590a3a14841e2918f0772160c3d288729033123c7e547418c6618dc56e4701893a1cb234fc70b1589188e117822d006500de01b806c8273235c73241038272040a2f6d2310bf1161e06880728a4f018403d843124bd13fe3b089008497092c27f8ad1043e29ea281c1e314f50a76544933915cd08565cf80938126094432c8214850b1a546474251810a011210ac0930c7a085433a845f0a724a146a4804504a20a146464251842a4a140498539008a117c6a486290a4e1a4c14e42158ab209443138511042a1a4c05083970a060c1c10b8f05254d140e04985030baa452a281d1191ed6150c9cc8ac4842b138478c92bd072e0d6c429821519710a161d3937884a30a141288503014d09462708d87050a3524297809301f6094431e862d191a0c3418c87411b92041495387c50f1e472c1908ac519ce21e47a884cd0ac5140e33e9379082e1c04253447f8d3e26ea128c63d00621ae412880a7252617b42c342858126138431e852f0c4618ac9c08d8701f631b412882852356161a142d38109c2361c63686230c7a506423f82330a05085614288fb120a2062049c0fb0a4a40342f388e30d96394c20780930e622d0431e8d490429024e29286730a5a0d6c0498d28968318745a04b9f801e03ea5cbce991d3e12ac72243c997da2cf41228a308747099c7a8417b8b3e1602094c22d09be04a43ad88e8808f113432484d309da1d2c20592ad0fce1fa43f692ab0ee61e1c65b84930a16011c0bd83c907452e4e2fa8e68968b18dc80e4a118f8a1f0c3bc91570ff524061ec8e3c900348bc908848f086e39dc400485d839e1bf2424c01b10b9205642491a88243240450883e11029))) (q (ReplayFast.packedGroup 6 0x1baa37bc66f0deb187461146eb8cde18648e08c670ffd1b7e558810f12bd1b662d885e70fa5007e00f91988d8f087c54946bf8cee1a5227fc09b020a13fc19246bd9ff23a6a150c2a112691ade744866904c919e633c87ef0e52356a359cac504ce21e2013c02d004e344442444018a26100213cc2790fe51ac67138105060e085c6f646ad801e197a355c513112a08942c792c28d47043c23ac225064a057c23a87268d43104401e8d828d3b1e3c1128c328d33117c16b46678cce0c0a346c6450cbe1f343c38dad273a13b40de85e30bc24fbc28443e58a3e218214ac657238604240089229093e27c44fc89f3073a0ddc4fd4109821245842b441098b524b7424e85a9021233e431b864b09da00446b992ab052a11348c68397231e144430d92f327ea0c3c4f889eb263a0f943a4429593c60d8c50141098b5a16e41b785a913e215a4276864b052a276c1e38353093a19b408489d30c363ea4470467d98e20c0a14ac6370c9613b42dc85690b520d4c24e866d203e004430e861b1ae6463c2a9844523964aac3bc839725b608c43de918d0052100c4de8891143e0a5416b83fd229e2862312c8df2569119e0e881f48207119c08146038c8a42422fccf15173517c68068a5289df40ec27745eda07635d21e0c6410d6d000e2f88002832b328c33e867b034a065495083c1046d0e3e31d838e8b7b0d6493445b78ba21eba0b5d21516ad011e5ae80470b1216a40b58b2512ae4a9c90a87c50f862c648e5877922ae047c10b854b0a9e0c7c19281df0c16041458e87fb0135011e5ae85b70b7a15a45ac84ed1642300c0238b23005617b485740478bb6011a2f6c5d9008d16f658889e1164a02ec1aa8641008a255c6958581164220bc2c980211ec6098c75045b7911a16dc59280bb12ae485446945b786a64eac3368b591632004430d8d731a3a463a2ccc0e30465161e1828b8f03590e461c88d2a8aff153c20d81a88acb20bc38b81ac8abb00443d5455b8c7245ba2a3c5a51a3514f62c7889922da1c2a246c16b111202ea102c48d0175065e22f8c3b19f608140cb880a82b314840ac4527801e4a9a28dcf790cd23e4227fc217023d13be26f88e8892316942f3857f1ca217e2246c51f21810cc626f912d09f2117c16b88e7037e0cc2245c7ff0649115e087897e889322ac40744459c3a154a218c5d30745100e5968a1d15d24e5c54543f3964e285c571939715090f460f3814f0a0d0f0615c83a180924a921c9cb63254e1f0c8ab939f16b50e462f6810a87173d9c6fe435f818202b405f81d1180203f218ac64911210b965c58a2b078e2852165c25f184d0aae9aa85b708750a860f18a76852f22844e589b5044e27a2145c02f1a810a163439058842700bc82d420b87a234c2101c4d70c0507f632584ed089a18d48728c4915221efc9e381bd01b21dd421782df008612520f2c1e510ce324a0f4c44f1421071613393648373117c0fe8c851a9218920c7d2db02150616122802082eb195c8dc4167934a0f1c4c74161981e34dc63c40eb8c4e153424440cf8c8613bc2b740c99d2e3a8a062cc03208902962cf901e812b18dc052407393aa088c523406d97fa0c82010ce790f82001c7b08039004242148418431210e0354655403f82ea2eea01ecd0d09f100de2e286b28043421c8418021210239e45dd86ab0ec2035401089012101008684480071ec2105c7899083210e00840678185030640247eb8e790f8200dc35081451f4e20040c7908a8043001c7b0803f1cf21f0439780c90fb1001e8449083029640240a08fa7037639e402d908701b202541eb842b0516123c845802107e200f47eb8077000e1ac492f82d120f201b46348f1280db39e402d814b201205047d381bb210e036404a828b091e422c01083f1007a3f5c03b842b07ae001c92f82cb01d642341cb848d0922127c0dc8d671ad605842c386a1242248bc3a9806d207a00ec0398417210901ce008838b10e2363c2ad83150e1a1e7c3f88a2080db0f5c2c386a1245e1d4c0dd92d502fa0d7c35e4007a11a39e46b592590d4a1cbc03680731e26001c7278e690f6e1574172800a807b423473c809507ae33cc0ea9085007a1a9439780731e26393c734819725a900f641381670ebe149c16580c508821f74847402182823e9c0a59009210e39e4145848f211610ac06c80951ace42041fb803d17760e1c66185890d421a8c352922f038a3f5c0108cf308390716145848d092206ec02d80d900ee03ac3a9868f062a146c19487a882c3002c7344095a11202540a59008812b39e40b09081210e0254840908717761aac3b080d11c7a420a0b0d0890372052c80481411f4e39e40689083210e1f04215828b091e422c0e28053071a13e484284a302c21a320e2c4a10b5246a401584410cc64ba20dcd089210e1204840809508d639e401e8bbb0d461cfc1d0908282cf35140b3417589fe1aaa0b3d0832116059c84280ad015e02c48438505201231d478980751cf2016c07090790f8205d414982a1052e40f483a8699211e13cc1c94175815a02bc05890870a0a402463a8f131cf210b43e080c719021ed20b3d0870a0a40240709079015a02bc0588c751e2639e421687c10716059c3da86b10d5a496439d821309ce100a0b3d0870f82031c057829305420a5c81e90751a3e16cc3ae41618e76) (q (ReplayFast.packedGroup 6 0x2fcc8ed438183a60e0401b81d307020efc7ef85fa877f0e040e9807700ea171c1df84791e010efe1c085c703a601dc03a83bf1dfa11e65ca85fa877f0e042e381d300ee01d428285fb109e4aa48d38ef2870301dc03c8fe10c721c545da807700f23f7428287d71f990dee1a88fda854f18e40ce86e083a7026403a807b06f62ffc2cb81d31dda0a9c79a88b1091e3caa1bdc09906f601d403c8c610ab50dee1538597013201d47bd83810cae19544618717077e0cc40e9837a8703165c7bd863907020efc9008479059619cc3dc43bf854e026403b80751e050e062cb8faf06b61b521bdc8b100ea1a1c799848f1de10a9e2cb84f881db13740d880ed03a20a9a198cf171e8615ac79842cb9f5e3fd48ed42499136070e1b1888282e705cc46788b7000e127424f835303861dec3b98767115222c4451844f09ce1d4448688bd0cc6230a0e1c07700f633d48a788f682e7233c0e189b10c724ccc26d8411049202b46ab81728387070c03d8079101a218c46484d50c6e368445e85b90b52220c32685691162407c46184ed1122210a155c8a70021088e95387c30ede4e7416f877f0c0650940c4c3bf0ead041e5cf86410cbe1f0c8ab87c50f42175433088fb020e088c266821510ca2afc56181b908be06245624107820e03fc3d289448403030c1004223802217546ce410782fa03fc00785d511f60aac111800f09aa041c4ea42ab82fa03fc00785d509aa282a142d2e3059108de9b5823682db020c0b64281847a3372064c2cb0191062e289858f0315094e64a8c970d09001e1a980068477087c478421b89be3264242415f8c9e194c4f54157877a013c1644155873a1a8a039c15500e62bba0aac2250d8d03c61bd8184800f001c33880f10b520554577851313aa470455682450b1219bc30d8c2d01c608cc5238073118a14f43c68ac50eb2305c2ec85cb0e2e41020aac6710b5e16a4078800702aa16240ab89f1103a27641e385bd01c6245427688771366135456285d5066231244e941578ce216bc2d480f1000e1624337861b0c3a30b48e085bd01c608cc0ab815f0a26086c1228a3d128622842ea84d512f5086e8208f8908fd057e5588b5d048a3e220abc37b0d06162411d82810e2e095c12c85cb005a02fc56290b50556130c9d740f18ce216a42d780070b1203c45ae815f0436038c0ab421b843628920afc6710b5203c4337861d0c36038c0ab8a2509da0b5c9db41578ce216a411980072382055c37e829682af19c42d485af01e2001c8e086fd16ba0e0459940f18cde18740af81570ce216a42d7800702aa162430d8c2d2382094c0718233050a03c4112849514aa29641c0c3c720c50a161c08637061e162407889f50b5e27c428980e30fc60b5c4e04253850a19bc338858902aa001c2d7861d02be055c129858901e2038c4df8877138d0e062c480e301e226d2142d1c1185a19bc338858902aa001c2d7861d02be055c1298619044a125407890d7166a10a45308cb3165d094e4f8858b01e2038c541421b90ee28d20afc6710b5e16a40af92fb16b9057e0038513072e0554338858902be19c42d792fb13e102f68938813227d001e33885a90cde1874003815704a605546168671238202f414982330b12186c30e80f117c62cfc51984ed043e025482c85d309f20b5c5f841578996120c00840bd985a02f407189c4817b30b48e080bd01c6297a05ec25302ae08940aa87e50fce3f64393876b043632dc0038c2d0e96038c1198a8b017a0a1210dcc2d16e9055e129800702aa30b45f184ed220e13e47088ea7144d02f670884f8800f094c3388c2d000e16a411980bd153a27141129056817b19c42d4839704a605542c48c2d238202f412980070ce216a4119821f20ad02f64f58a33061e089c10d400786ae19bc30c8c2d238218e41bd8381090e055c80b89b122de49dc27c8a1301e6214400380bd13d5055e24383810ce216bc8e0884902ad121e2d48670870319bc30c8cb2800f001c82c825f1d3d094e6168ac282ab05546168253090e2ba41c086710b1216bc2d489db15be2bec1ce85bd12a2135c8c687690f2621340718a4c890f094c2de8155185a0ffe5b5810f12e50e060aa8105185a0e0437b8bca870330b40aa8af1021e16f44d042538cde041437a41558cde041430e8c230dd605548e08671185a0ffc0be8253004209144f9425385021c5c417825710ae0dec00e802d07020d5c41b87b30f92176c1298a6687ff055433781050c3a30b433891c10b7a1c24140871704ae215c1bd801d005a0e041ff8357106e1ecc24289351332176c24347098b7a0554375866f020a18740108245184624721bdc85706f51bf661691c1048a008441788570fed055623586eb0cde19c42c4861b0c3a30b48e0801102aa1bf44ea82450b5e16a45ac8aef073a1c241558ac50e1a0a045ef470da14e0b5c27c470995de13949d789af0ba2360c56246fd821e055437586710dfa16f42d4899e8dfb30b48e084950b7a247a24ac245044a0084417905682ab19c42d781550dd61134338849513e216a46128b5c892b0414235801109da1c241b0415588d60044276844d0dd619bc082863f0c3630b40aa85d90bb62b1437e84950e131dcc3c2850b03b6056a37ec32d2112494c2e5415589da1d2c95687ed024a1e1c8c481548dd70414337861d1846) (ReplayFast.packedGroup 6 0x11a425081e713e2505c27c8c448173270c2d580490b52167c0fa84c303ce02e44f841f58c76310a05cc7191fde17ea03ec5ab056e14f4048807d01a601242d4859f0b1202941cb872b0a920ed420d841707420af42fd84c30bb204fc37981f5098a02e45d7863b06760bd41c740b980220e4c42c86cf06e2054c5a480b9087e2c2a1d0c41b07410ade024863b013a106c15b86848a7b16a4279c0a509e3011407c44c3823e1282219c5f508650e4e1c98b58814b3ec480f80a51a49074e51881d313ad02961ab83a10afe02941e8850c814b038c45789f1060a02942cf82e924a60d5c31d80a70a1a1a140a7857f0de21c62174c2e91e5a2c52052c4c3060a18ec457901f06ae0b1402485fb014a1a1420c8c37027e4a640d6854f0aca13c2023c047155113c6182836f01c614340a7814307a21502261c357125512fe5628a4d0ba619741d1887d002213544538950892b4e2c008848689130c3c24487b1124a24f42988727272d12265458403143a221c8e58b8b0b5235ca243c22704b5120608489e4889304244ea43c58212285a1d5d2850d810a4614881e6866724fc1018a8c80df01bc069887e81673614533406fa31621fc889822d0a3a3a4c03785a30166149c3e291cb0c761964955800f0cba0c7c192860b061a11242fe89930b3e4dbc25084f9072e450c2378f9480df21fc05985270f8a472c28e8d9b042e40ec31d8659045a26e4037867b274618b2037c51d1b3608b403782170166149c3e291cb001e26e41998ca30b3e4dbc6b28e0909021eec311406f8cba01ba199c51d0c7619641d5862d0c560c34465848881671b6c2cf80b30b461974250800f069a4422059c65d0b461284007859f2212168c32e84a10022147432c85270f9a1e1c0078553088a0f1470480d3045a160c07b83370666054c8f281db016611949d7850a88ff149c6f387c4884f109c5b4447994ca11fc23c8a7288ff14bc11988f106a248a453493cd14dd11e61ce846b00221164534445d88ba2992213c427157511765b18b5d0f4a2ae2228c9ff13f2041c4db40f78c7603da01bc03718a910d601b868c808700dc02141fd806e07f21dfc0371ec90e0601b873c801b00dc006437b806e3642194c03706510cc601b88da804b00dc0124323806e47ca173c0371a990b2e01b868e855300dc37f42a7806e4b62152c03723d90a460a68506851b043c46f83228513241c61d4231a7ce18e42d4866d203e4ccc30e861b1e2a11143de823125b608d426d885b08124ba213ac49d000d096e2ea832e84933f549e5829084870c9433b87250f2601da108ca871272043c40341dd96260c920e1c96f03862d9a0e9ca19242a24820e1c10f1f1d067e2e2841e833b1b5c4ee405980b20c920cbd10d0ac243ca0c6c85b0c4e173a0b9d25317ae095a03bc58f221d01d695387c322ae1f143bc92ab019e01d403b40cf89e21784275407b89aa0774279850a80f3017c02d827480ef00dc92f807715ca1fec22d845d0d2101de01b846f08a611449054075a54e1f0c8ab87c52556090c2f180cf11e6181c2378ae4806f00dc03a87c50a4e01dc40f836302e501de03a87c5038501d6431818d0e26074c03a807900ee210c37c88bd0a3e08446cd4077831a074c03b821700f622f41da809c80f706340cf8077806e11ac3bc91cb0f1e074c03b807b064a0c7c8de81050c12182c3028883033a003c45e854322be0e5c33b8197096a22da0cfc225104906364548249033e074c208886328320632124c24904b6210c10b871302e601d403c82a505e2084440d425b90861c4c0b9807500f2096c43684351061096e0e9851f0bf2063443141d383a600dc13388c90f4634520e9c8c9006e099c3d1803702e60dbc02281d31186096c30086090d5a1f148e588bd2226085c18f886284b7074c461807b00f2170c2ec88bd006e05cc1b780450b3e1fe20e9c07b00f23c3a0e1c0370c82149c0e9417382e600dc2938173006e070c320817303a700dc32f88b50b12099c2c088c2838700dc8aa881e82e7226c3e281c302e6074c12d8249917a1c4c03a807910861be42ea89090551074e45e88a9006e02143d08d151192003c0e993330c2a184c635803683a700dc042818d1012135c6fa834d01c620f20c6c6e300ee01d40c641738f8a1e8401b819f117a345446481730109067e3bc807700f6067c45441738ce6474c2958037001e1c4c03a807906ae210c37c85d502e63d420e1c63b0f8a1de4371807700f601d443181d310c6472c38986e3006e197403b807500f2210c1088825043e0aa419285d3020a23247e7840703850846421877923961c4c03b807b00ea01e410b82a9063e19dc2e9860b119212d48fb8411116d074e25988b704b64ccc0e1c18d1151067e67a88b6833b13bc454418d831a20320b9c87509a2202201bc173006e343c373878b027a22c20b9c173113500de40688cf02e6092401b835100ee01ec03a8db51e3e0a9c7f340378492074c0ce8731006e10f417388be833b226c01b8cf3038601dc03c837a806f01e401b8211070201d478d819f1b2e0672108c4ed116100de1c081d30c7201d49518731006e0a2414682cb017e05bc25f82110cae195409d88c3077e0cc43438f331de2123c4c143bf83a60b2c26e92a3033b067460342898b8e0e040e98037109e17ec144802d1a6e))))) (q (q (q (ReplayFast.packedGroup 6 0x65e5b1816b16b213b4660857682d72d8c00f816b14c9064600f817108b9061623686b082f3113c274861f010d05c6271811b86b6026453d81710046184c84e82850b7e07bc08d8cc882e30bfc0f5416b820e2d7200fc01f02e22ae41498b6302f21ef405d8185137605aa0c2cb630a4e1f148e589f12742182c28f8a1116b505e605d851f16c6366c0b5c16b12d105c6532815781762d8c0528b59168e25a468084ed09aa15da00fc6e902ae007c56480a51485007e5b1851f02e2366c10b81570a5e011c719801f014a0a3a00fc58913e2160400f417182ae14bc0238b63017605c40bc82171a5600a45218933242a29fa0bccb6318a2029484f8ac882e314bc1b1804682af055c5b1852f008e191c2c489f10cbe1f148e593971571055e5b18157052614bc023851f02b62b5c47f915503d22b6a0adc51f188e154a0abc52f008e147c6cd821710c216247198ab88297087c4f8413f89ae115a065c881072a032a09ac00f1b8d04b60078ce71ea104a6101893d126e243449941218466084a084cac50ba626cc081c267158a12fc4498a3c81fb174c9d08ac481df26dc2e98ac5124e12dc50f40df8c8e190c9e08b890406258205cd35702ad02de8d887c5239602dc14b829910f623d414e40b7a13e2c22045c0111ea101264ba85d3125d00ae33a863b06ba46ba00fc5930b3a2a02005d1610b5a007c2d4800b005601242b48814803f0d4c005823109f1002e00f8007016e05142dc85a923ba4eac02493a906a619b430d8f150f7a463c30c8c6701e6022c180800b042e08c42b48c0300420684500819716ea262c4a8848912c102de00f85a927520d4c33682310b7215a460180070a5e02da00fc5a925ba022c0248c0f0b5215a497485a9003e12742b485ad18c60e5c05c8982803f16a42b485ad01160124607801f0cd6186c8c7839701de037c25d889701722d62077c08b009216a42b4847281973e1c71683eb1f1902e6008828f12fa0ddc08840b78cce1834023408b8b5217fa024c0d30092147c014861b0cda02e405b855719ee1474126866b014a0ed42ff82ed22c2053c0e0808a816f01242a686210a3e18ec314861b016e46a48d580290bfe0aec20f40b78092188431d91af0092147c3138683016e1304024851d0a3e00a49a291a8809300a42a989890c7644d406580d3014a00a42a9918f22c2012433d841b082a17fc9188c370b5a03bc07e84bb051d03f6333828e81df154c8d485ad0cd619b407b814f10e604fc90384ad02420a3a024c049180d032e0148860817302dc31d913509f102de0148a75222602dc974408b82121204224808b078a1cd448f408b8212281203ec1d518dd00a6045807d0052153c05c80bd855a0ad40cf85fa817301f402480290a9618ec2e58c370bea1a1420c82c4811700a42a78683057e109203ec08b0b520294014821700fa034c2a7822d045e16ac2cf85890172136c20683ab1ee625e464180110942119405e8f8f026a23f40f38b59086a2b7a05ec4a10022136c0828103017a1394260840921c2328463a8424817b149c3e687870a16076c87040b98116167c014821700fa149c3e291cb01a61f0c8ab87790a9e162405c801108fe02f418f83250386182c3e484e911e616d425740bd8a4e1f0c8ab8ac5275e4d5456140b989f208b410b852f207613bc4dc8903020a3e3c0a5875b029a4ebc1c28e9f2042439c87980d10535022e2d4859f171616ac2c48b63171a21dc5bc407d8b520294278807d014a167c088407d814a00a403e85a901a6085c2c48f4b0b3e20bc1aa8021011604a44a98b0304062a92045ce33048a273203ec0d30052153c03180a50b3e20bc2d483550042085c5c583c90082022c03e830f161d022e0148f4b025101f603e818512ca0a34598407d92520a345104041956a09144ee40298b56022c018859f0b5201f408f84c3106a02e406580a50bea0e5c29181f7005a00a406985890a5e0104163868308422fe405e80c11ad210240a9815b056e0cdc09d40bd852603bc17f82ed002231dc0db942d03b618440e880bd17162dd495386411f861f345c88531169103be7a091311d8e44fc1f088c6817b23f405e8f5f1f2238c4000803b01dd02f685e85db0bc609f456286ef0e221ccc7a840418b56022c2cf85a900fa047c26188350172032c05285f505fe0e5c291802d0052034c02485890c760a4c92982af254a46bc20a824909f205e431f865b08860c9c63b8bf9036e506c27c82ed03b6184447e80fd188a505c50988230df60bec05e804104be0b6c3688ec681fb13e4008819113fe27cc10393af1f861b4c60d40cb85920b0c34182830bf6438c210408b80fa022c9ae8baa811716a403e811f0b56130c2cf88290022029406985890a5e0a4c1cb83a9077202e455084330d0607d41578d87084200cc15b840908ca31dc0db835f02e203f40eb88fd011650cc1aa87bb020a032c5ac8b630e3a2d5a065c8230df61b3c17d80410196097c16d8eb31d8e10e434b408b93e2208c37d86cf008207ec096808a856f0044949917d018235a490382b713fe27cc10386d30d92247a15bcc45282e284c36785050179081e4ff89f3159e4ef20fac07d017210cc2fd40b98b5616a405c84210822081c09885f5055e1f4a05cc683082a33a4164407d823e01f44e185ab0b52167c05c868309b6) (ReplayFast.packedGroup 6 0x1661080211b6237146a0825f0009007e0638639078201f4012808f0cfe18ec01d863d173a008c11983090bea03042c483d70d02051c0a688fd003e021432f87c50f9a472c95587790f0e01dc0b580a30dca02dc02340779a9e304469a8d091aba035403b401f8c7608cc31c802f003e34d41968cbc8077008c2fa803b069a36f2063c5a700f90306180808f8c7a004403e808f05c618e4012858907ae18ec01185a70bea08cc08c830b25523cec06380c1005e04b47a887d1044a055a060cd091a8230446a78c571aba0cdc02d872f197a1a940dd8328811f00941eb863b0c1e185c011823302320c9c13d80d118690096012808f05c6052c30786170bbd00961bc8c2103e20de41eb867f0c761a0431e80251a82380c119885110223194149834704a61c840c18cf0804b0de403e83d70cfe183c30b86810c7218f46de8b9d141205146d78db11b72094c6658345070e10ac06a80e7004a330c010855910ad023e01191a680fb0f5c047807d01c20fe4184814b064e008c00fc63b0c7208cc0178185182234240a68147003d01f6047863b0c26183c31c819100fa04340118233005e03046a381af1ca2160c0d0410d811e04320d0c6391716300c135407d811e064431c80230c7601f20c8c08f0c7233bc0868023181e316492e934b18122e2a086c0230219023e1eb867f0d0206d40db8327001e06846e181c10322053c0a68147187a34b4140808e838333bc2fb41b79fd606dc31e863b01f6004422c8b72836f18f431d80fb0bd62f220dac63b0c7a02bc05680b101c235141fb8011072e06d432080fb23621f1495581b703822f2450d8cd30b2617649a58bd4838318ec22c847715de04140878c2f133d06de0708e36836b003c71b41af8d020d340c282fd03da0df20d0c34d1b8501f653e807d034218ec01186390c7a06bc5f28af3179a4aec54a41af8c7a004431c863b004629f431793d0834318f400886390c5e4f444d2407d8c7618e4011802f04660c240f88ac7034206bc03e833f1aa90686082863d002218e431d8a7d1689030606080b10bed06461338e0681e318ec31c82ea81a3349c6bc8d5301a20b6c07841858c7618e4119828a82d719fc31d86810c7a0a5c14e816b22fe1b0c6f884bd19c105ae31d8a2d15ea4e5c54b41578c7629b44fc821f1581052e01181198c720d5431d82331a82092c1b18296821b18ec31c81b481e307e412f8c7f194d01de16e81bd006d00ee31d82331be6354c6bc8c351c160354217829704be00ec16e836b06f5011e31d8ac0803f32f411e8c86800f001c0239229003d001e0038b5e808f007c023857d051d011e0038b21008e0d8c5c8404780ee2d740038b21008e001c5db8adf003e03c44c592bb021e2a0431289b1177903c6003801f0c724ccc5de84e909f20d4c6e08c66808f09d400f4007800e011c00f800b16ba27c42c78ab9003e27c40058b5d0b162d82049c55901e1001e003810d16b6007c4d88092821b2ae400f800b0126001c3399017060a27c45ae863922de137c5ab801f01260d5c2278c25160225a41a7810f07be0e0a003c007021a2d1a003c9f10232024c2ac8b47003e001c18281ad24a61ada08cc9f1003e002c5ae8673012618e455c822522de4a3400f811906a21ba208cc36f20b235142338d01200104364f8801f0016214408c8217003e002c5ae87410c92024c023868306b60ae41598b59157225a444f814b09ea11540ab91cb1e8a04320abc7e71a650436289878f0ef2214c3f292f311f212bc086831107120e020a5cb5b0822063208cc01f0ce6024c31c916f12d214ac5ab81e316b2417c0878ab8812727c403b8b5d0126290c023818a812727c400f800b008e2d742c7840114c901de005801e808f2ae40238677003e002c5ae8a6513e201dc3c691570f32329400f84cb0cee18e47008a7b0cea2d845ad84a522f1011e0238ab9003e002c5ae89f10b1e1254580404793e2007c023800b16b9011e33b86ab1571007e0498b5d02ae011c00f80d30655007e0498b5d01762d8c00f826701262d740ab8011008e026c81d8f47020a26e47c7816b1205011e00f809316ba055c0088b63008e149c3e292b32396061408c836d013604140a583248233004433b82670c62317481d83b50232366c10b81df16b506160ab801101262d7419584cd076a118c56d4047803e024c5ae815716c6099c02386470cbe1f148e580bb00220cac9b8809a82af2d8c00f815701262d741338631030a149c3e280bb23961e9c0c885d31266211c521921514fe1b6c1e9843516b106465ae8ac51506263490a89f11772087c0ee418596c6007c5ae82670176011c32386610cbe1f148e581850ba62b149cb89f0830b290c5d091bd256a233453f416b842e130a0abc09302ae2d72049c01f16c618c412885270f861f3495991570f0e05ac3d58c4f0ba223bc049898d16b213b43a58dad00f6142440b82df03c20b9a049c251158a149c3e292ab23961e3c133809901262ee496981851b25024e477826701262d6421a8bc282d72d8c00f82510a5e11745b1801f04a2149c3e2826716b219140b581a1158905ae3d0878f0b6e329200fc01f16ba2d8c07d801f032205ac0db896916c6149c3e68787168e078c6d68b58836f2d8c5ae832b03433d5c4f8419785a20efa0b5c16b032e132c008863d197d)) (q (ReplayFast.packedGroup 6 0xea033c00500cd01f66818df1096605fc4ca4071800e01c42c8859513fd01c62c48d2b042e001c5c5800f0b3a27ac84f89da807700ec0388b4c8097141c003403b809616f401d4071957e0d8c038804b160e4e2c04992dd0b120044112848709f20d44297807d046608e482c407d800a00ec02584e300e22c1c9c5809325ba1624008858b14f62dfa038c07d0097012c047803b170201c4022840701462ea2047cb8101f601c65c0808f020e01c404785d3170200ec23f88b905562dea047c03b14d6023c0698b7a811f00ec53580711702149c3e287a10f1e003c32085b680e301c45358b8100762dfc203810716f501c601d807116362dfa038c07116f600445c085270f8a4aac8e5878f001e190401d8abf16ce1ac417c81350c16316a038c0d30075012e002803b06b2459c0258b8100e2021429387c50f421e3c0078641007616dc5bf404b800a2e04038808500760d648b385270f8a1e3c007852f0ac621e402586b280e32dec246803a80cf0d648b34047873a001a01dc03b008e01c4557404780ce002c01d8af5129a195c9c5922923722b9457b8aed0852001a01dc03b00ce002c04789a7008e028e1b18b38808f002c0f1938b179e011c04ac10f20bd023e033808f0cae4e2c91492dd237200442c48007012602545b3839d0d460ddc4d44095978e05544ce4093852a288a047c03b06c62c1a038c363007700ec5a6406780762d345c0896f1ea6078c6af87cd0f0e36b45b8405b805217b2025ca990f4a2fa201dc05b00ce012c5c0807114d600ec0258b810f4a2dea038ca49020e2bd2033c03b00962e0429387c30ede003c037803f00ce074c03881c3043e2a1c11c812880e3012c5c0803b0a4e1f34576807115c9019e00384f9076a019c9d7808880cf0ed426f804b170200ec03785270f861dbc3e291cb16fa3f8c19a8b70809700ec1a793e304ea001c033827527c6001c01d834f09f24f9c0258bc71f2a2f441e390f2809700ec13a93e3000e01f400893430b120d3c1ce804b0d4627da03ec00b16f5016e7d8803b80762afc02d86a700fa023c4d58b3d17d617045e9830f012a2a6c049830f000e2bf442985d10f362fbc0b18d25146212e45c54095821e17541138c7c81270e74551408f80fa00ec55f80ff134e48545e7407d807601f407f8b7a80fb00ec55f805b167a2fac03e835717d61a9c5189383011e14ac5f7408f912a467c2e887aa80fb016c54d8b3d2706175404a8a308077016c5c08641157e016c35380a500fa099c047830f1c6608ac9538211043e00ec3e2408f84ce0eec52d8949167501f6052805b00fa0ed4566822b160d01f66af87c5255601f42c48a5d061e38cc108821f03a501f6631815b072e257425b8b2880ef318c20a8e8280e314c4742800680b74f8c003827506a6016c033caed15ca004400593e715ea10a457b405b8016016c0338bdd167230544d3406784ea002c5e7405b84ea00441a993e3000e016c59493e717a216342008a8706ae024c50c405b84ea00441a993e3000e0e74025826d1546089418789e6809726741bb93e71351011e0058bdc807f16ac6e683d50b460ebc290851f0332073201dc921138228e451740238b6610c200fc52d06b9001600f80050bf61104011860f0c2e1a0427b86f306fe075c1a580f08047008c1eb801f09ca001434085ff0bf616242d380710bb220e492982c1007630446a78d3d1a8e48f469c8d4100b610ac1668337197a071c173403b8c7618e4275802e803f007c00285ff0046011c6d2803b19aa33641f88ccf007e333201dc03b028e051407a403b9be600ec6de4047803e30140258c34804718e431e8023000e18e431e84a101d1007e00285fb0bfe007c038804700ce18e45bc40678c762dcc092860f0c2e0d2c07d4047800a17fc2fd863b003e08cc1498071008e37dc61c8dab1bba35ec16783e10856098c120404780ba072424780051baa367c6148d6f008e10b416782630549007e00285fb0bb217fc31d86810c7201dc03e801f0aea494c160808f005e019c2478d9f04d230a2047cd55091e351a03ec07d0c7227fa03ec0050bfe16242fd85d9024a01f4047863d0c82197c3e5879d014628742898067091e15b2051c0050bfe1624092807d0bf6176404780050bfe162431e86410cbe1f1495585fb0bb219fc34086390022041c3f5918d05820e5c174841c811f18ec31c808e80fb00142fd85d90bfe162431d86390bce169c2ba800700fa023e9ce8a3680fb18e431e807d144228ec008842280fb183c30b834b04a101de00285fb0bfe18ec31c863d00ee179c2d38575000e007c5128a2b142e28a41ce8641038901de31c80050bfe162431d863d00ee289451589d5142e080c48f88fb213a26fa03bc0050bfe18e431d85b100ba1a0400f9253058201dc1f8807d1822353c6aa8d3d1a72351c6a18da5039210b43769259025d01f631d807280ef00145fd4047800a369406d8c1c8077050c70240258dbe2caa00fc01f004a30441318d34804b09a412e401f800a307469e825f1ac5001601280050c7218f400f8005000e18e431e83e1094237ca012c0050c7218f4011c4a11869007e2508dda800b001433f8d86800b1a04012808f255e01f400280c10b4e0962002c08f00fa0f5c31d80230bea08cc00f834d0009007e03e863b004608cc2fa83d7003e) (q (ReplayFast.packedGroup 6 0x55c074416b83b607c41b98011169645c45a440b38fca028e11289fc80ab05ac05980fb001e0214297865d10ca028c26d841102f2238c061801b012e3244445818d19f6001c2d8844b24a6015445283b70cba128456a89d28187136c33983ed08ca202c16b86a11976186c06181190695028e07d80b30076149c3e687870f861dbc8ab88f305be028c2928a1108aa2af2051c03b11e64ebc48d80a31be2337c0de80d9006e0174030849910dd05e6143823482d702140b880b2820f2c6c04240b381f6003c29387c50f1e2b147b583970d66085c3d085d1010a145428b8a411289028e01d8ac3284a2af2050c4df20050216083817914e214bc4788a3f016602140bc85270f8a003c3f289b7020a1a741cb80a10146299c0388c85030e001a051c10f03d224bc051803a814302cc04285270f8a4aac8e5800f0c4e45a4050892f02d6299a032c0650ff600ea0bcc64102f200ec05980850a4e1744959863118b905e60598085001e149c3e2878f10f2174429780a3195a0a6207fc4c1007502ce05980ff0a4e041c531892f03c613543e687871b5a29a2059c0b3020e06240bc81850c6200443d34179820e085405980fb0a4e1f0c8ab92b3030a18c40c4817918ba00ea0c4c5d114e105e622f87a10c621e9c53881b314dd02ce0c28779255606240388011020e299c0bc803b232a0e5c0594189820e16cc07d800f000e211423c8a670372061e01d822314d106163e2852701f505ee3e1876f22ae1f143bc939f09ea0b7c0bd418391da00ec0bb84eb05be05ec49b8f2314f105ee22a877f238a06248a6417789d200ea0b5c53b09ae14a20adc00712d64f644b8400980122b420abc67b0ce62a840d281b0801319ec1ac81f100120aec0ca81b080f30d6403c4155899a1f143e187790f4e455c8a785b50e95052e16982dd04e5050e0f383f5000d04d61658742825f01c4008412d807619d4074412998760496508803a800b001483d4119800a0b52086c005128d042600282e0820700141e540fd800a0bd207ac005191903c6002888e81df001418d40e9800a45ba06fc0050d71036e002820c81ab001410440d1800a1a12063c0050c59024e9aa89728113036c2934079800a377a03bc005195101c61d6849b07e9017e1da8291000d00ae05b865d0112004405d802b04ce13cc95387cb0f3a01c428e805f158a3d442e9807680bf099c95387cb0f3a1f148e5801100f2080c02f8a1f0f1226f203cc2671ea201e44b18277066501e62e98079122501ee26d803a80e302dc32e808900e2167c00384a1097501c605b865d005613cc1338089017618c4320865f0f8a1f2c3ce807b0aaa085c0388ac5097e024c0638a392466040a063c0bb0e16250a049c9b314722452038c2670c82197c3e291cb0c6201c48de80c713d901c613386410cbe1f2c3ce8071066601e402fd21500bd01c613386410cbe1f148e580110c624e5c19280711ea2043c2e9896280f702dc044802b0cba02ec1cb865d09e6099c320865f0f961e743e292ab239600447a880ef00be4ed4237860b01fa01dc087833300f324f4385892c80ef19742798ac52466042202fc7cb0f3a1f148e582670c62100c038805f0d3d01c659789591472295a02fc7cb0f3a1f148e58267048a3abc9cb843b03fd00ae05b865d00560294014817b06aa01c40e790f4805702dc32e8089017601e4031803b0056167c2c480df0cbe147c0f48077016e00ac2cf8079013a197404480bb00c600ec003858901be197c3e687870f86455c3e5879d0f8a1de48e5851f0022100c479881719be28446f885e30bb20f641f386070fa6362c2b892db25be0ff402f80351c3e16142594077816e00ac2cf80790cba022405d80630076162406f865f0f86455c3e287792556472c03b80870bb2362c1fe914f07e501e605b8089000e004432e80bb0a3e00ac2c4859f01be197c3e592c50f9a1e1c1cb80d50f8a4aac01d80872396100c31892b318ba1de43e1915701d201e403a80770bb2362c20b83fd0a9e20142598a111be2182c4c2894b01a206045d2407994ae2914425809280eb00ec151821f0432088403c894b1be201ec0f0807481d300ec043882d13a6278c049c0931d5d035605b802b0a3e153c40285890cba022400880071ca62e742fa87190df621644db82a31ea101de479803a8057001405b86730cba02ec00380d50bb200ac2ff80770cf900ae320802b236200ec06dc7c322ae23ca06ac51f088a063c6954089816e03a406d859f01aa147c6cd854f0c82162432e80bb000e137c031865b01e20284225865f0f8a1de404492df053d022627c803b186e0ff41e8808908c2268c500817f030e12d2078c0050f7a477c7a58673033611ec0f340e9816e035432e80bb01d2137c04d938f053d03a602280b701b6167c9898cb481b7001405b8d650cba035405d89d125061ef41f280db0c4e188430d819b0135036e43080b681ab02dc32e84f300520f92068c01115561b4c55640c7936a28e448b40c18f9a1e1c0f484e91e46247205bc0fb011f023c0c940a3800a4cca049c4cd09d223cc66f8df106d60da440b844706620aa40bb92270d5e12cc25885b508b61012047c0850126023c051830f016e02145b940b7800e1974536888708a1028e0428b08811f00141ab808f1abe1f343c38cc481270214560408fa26a) (ReplayFast.packedGroup 6 0x14601185e70bf5011601185e7121e00ec01b83170d96149c3e191571d0e2f9a01bc0230a4a196433980c70896149c6908124806b0e2c011c037008a01bc01b80c10046022c01a8037014a00ec02285270f8a472c01180370136047c0828217064a022456285db097d01261d98dd700a22552011c023008b00d401b80a5005700ac02e916907a9008e0118037006a029429387c50022011431880490f4d011632e848c804700d401b80a50a4e1f34008865d158a008c522883f008a00fc0038531148d011605d8add019500d601b80450a4e1f3405980eb012603ec02d8abb128a217c55b80350a622af207dcac50ba628fa049c037016603ac07d80290bda00dc07580450a4e1f0c8ab810712ea01bc04984ed12d9041e0598677008a149c3e68787242a2d240f18dad16c903ee07d804984ce01241018a670ba62db207dc0450a4e1f148e584fe81d700dc060cadd0cba02ec42a80c10197373496685210f7a148c73180328183034c01b40b3808a11fc0228527256618c40088c5d011600ea051c0710055022e01b807108be017c6e54037806e022c00a89708117022c133801501662902045c015170a022c051803b0cea099c060835709b60342060d2a70f9a1e1c00a8b73002a13b47918b4e8147099c95380150c6205545b9408b802a25c401bc037016e001c045801504ce028c10b84e301820044266803b16e619d422f8b8510ee08dc06f8b828183005405b85270f9a1e1c3e291cb15820c94082904903b602f66d68b728147022c00a8307020a2b04969811d16d100de0458015006e01c404c830709c606a42128105008a0e5c29387c525564ed45b4403781160204051812d0a4e1f343c387c322ae1f2c962821707ae099c00a88f31be2337c0a581bd01b222ec01b40a3913a0112045c0a3002a099c059808a814700540518071011d028e00a86310a4e4acc0518539007602cc62e40a38a4e005405180b3970a174c53640a38f8a020431887a7012f00545368ac1002a04545a74085801e0172040c01513f227342ee8085010200ac29387c52396025c10b8325020a0c7c30580a189be0ed404d80eb0251025e08f80818bba0202042c5dd00e202064e68919242a27ca02ec03f0055015661d803a8013002448840358f9e1ce43e6878703c63c8c57f8373085a072c0cb401582ae001c02a80fb0a4e1f0c3b787c50f42472c3c7800f010a0a4c01a84db010219dc1cc8695042e08a400a85151ed60e5c28b809718760a247f1810507fa0c84302831305b2017403084971159025e0088080802b03ec0078055002a020433b80a30d2902060508081002a2dda040c055010217449d24081802a015407d85270f8a02cc07d85270f8a4aac0ab80071dfe00d400a8055001e04145b680a318760e5c72a403580aa025c1128035010a03ec00785270f8a005404080bd13fa02862e880a0817b00ec2688918814311fc07d409781f6003c29387c500aa005401d8157000e1e3c43c86bf02f62dda040c4df06b602640409421084a00b41cb8aa1042e3952040c09909be1e3c08287e5084a0e5c7b580a2806b03ec29387c52556055c003803b27b200543d0878f001e02145b685d10c8216dc4c983a2802b021407d8055002a149c3e2800f042e39541cb80bd02ae03ec2978055002a149c3e2800f042e39541cb865d0db2005e1f48006802b055c297865d002a00d400b86d90bfd005e32e808502ae005401a852f050e05ac04084df0822103c098875b012e105c00b4035810a03ec08384df0ce6361c01a86cb11c614941588287081e02846944035810a03ec0ab800700aa149c3e28779001e14bc32e85b107d20c0c1cb80351caa12ec01d84f9029a053c41580cb02722804509831d02fe091c25484b2802b0614042801502e20302061c35b01a103060ab800705da03ec29387cf0e721f1495580850a5e00d401d93d916920dcc0f1815a806b19cc26d841102f2273c47180c30036063415780d0802b06140ab805501f6149c3e1800f010a1974318909d0102004406092cf030e128c208817901861904250801b006a1984837912f2272222c10e8533002a112c189879e830f055c003805501f6149c3e292ab00764f640c4818713e6494c132418981f6149c3e292ab02ae001c01d93d900aa08944f940c182ae001c02a80fb0a4e1f143bc92ab239614bc32e85b111c614941fe841100764f645a48fbf044a03020c2c67302ae0214297865d06ae0c140d480d1083205ae62985fe82af055c042818500aa03ec29387c5001e05ac72a8397232a062401d8c5f0a4d062615881878076149c3e191570f8a1de48e588f3063e1764305899b0b9905ae0388055044a05ac4f94157830e055c038805501f6149c3e2878f001e21e43e487e4830f055c038805501f6149c3e292b30c6208940c385d10ab9061e50f8853124d061604280fb1f62061402a80fb0a4e1f143bc91cb001e1a0c26d803b030e39541cb8a4f083d061e0ab807100aa03ec29387cf0e72021410b822505920bb40b5891d24e62d220b5c0fb0a4e055c02a822502d5061607d800f0a4e1f1402a8425072e1a740ab807113e605ae3e288531231055e02a80fb0a4e1f143c7800f010a055c183821719d60e5c6194157810a01c402a80fb0a4e1f1404c835b0f9e1ce495581050fca085c84e82ed02d6)))) (q (q (ReplayFast.packedGroup 6 0x9bc01d416983c6015a042c085172e04548798fe5095643b20b3c4f516e9058e0818338812f4c9404b87d482b701ec07c841c821338bc7c981091f0d056679781151c45048609090ee82af03ec470415580ae043c0314083810600ea060c0fb0efd02160aa90f880f30304042407580f201d410f803682ab44042558fe881ff03ac07f414b8c6619e209cc031063d04c600780eb090904b60968015020e27a2096c9eb02062cfa094c3d70799001e1f78006824b0f64003412187ba001a08ac3e1000d042e1f3800682130f8c00341078b2a001a081c59b000d03f61ed800681f70f1c003403b898e00ea07cc411007503b626e803a81d7136401d40e58cea00ea06cc00b114d035e26981fc81ab137c10540b989a6102a053d01b0cd240aa052c4bb000d028606a823680630c3c032402b805602840a1402b812200ac1ab8305014a02e40188bf50bf617bc2ff40a1812200ac250409181c614341ab8149029e086a015c02b004602440ec876503e5024618285fb0056008c05291e3012202840cf402b80560c147968357014a143407180a701a2053c1fa841b01430ec42b9402b860a17ec05085b308260294006835717660c142ff858901c632743928071035a085c1a6802b00f902862d3901e813301c401b400980b60d6c9648009001a3cfc04c80a0813b05bc01d4099813213841ad80230ba2023c06b87e70e96027432c80d9007619d422f874701da037c0848d4926f205bc27e834881b3138408e877c81af01c4003809906b617443c787a7099a00ec33a845f0e8e03b46a49379190605bc1cb81031ed61634059400d801a2e1a020c00d0081033e0068a068197003409040c7801a0cfa060c00d033902f6006827e8177003417240b7801a059a059c00d171500be006802e814700343ef40a1801a03e204ec00d226d025e00693628127003459b408f801a2de2045c00d15e502260068b54810b00344944081801a250203ec00d158d01e60068aea80eb0034547406f801a29ca032c00d161d018e0068b6e80bb00344684057801a25da022c00d13fd010e0068a94807f00345154037801a288201ac5390075008e0068b8c802b1634003400f88be00ea006c00d001e05c4011400f806e00d400a8b83001e00fc01b8081002a22d43e28a0f1581003e01b800f002a2c2201fc037002a29b201bc65d001a101c011400f801a008c32e8407002a008c00684e300f200dc293800f006a02045c188bb012e109c5b985270f9a003c2988434806f003401b80230cba08141198056806f008c006865d040a003c0388037250a06fc34c4037802a00d4320865d0b62001c01d901909f21334899933f2325003601180370a3e0f5401b800d005200dc00680a50102001c2ce8023006e0f9401a92a70f9a1e1c3e292ab00223d2c006815901ca147c63183970ce6197402e864109422d2489791090d160d5407e81e31ec63c8c7e5850f05e60bbc0e5842d10320c8a01bc037006a020400a8043007e2f8c599859311b2028c028403f801a00fc2b38cd2808700fc02180230f8e0032021c015006e25c429387c5255600545b480151e0e2dca01fc0d70a4e1f343c3800f002a00d4506800d0526008c2d9803f175a260446e8ba30992033c26a84ed19a61ccc6d6936705be0cc201fc527002a25c43e68787002a13540f180bc806f00dc00a8ac0806f008c0068029006e334c55e40378bb20e42006c015001a2b0401b8023001a00d4040851f254e1f143e587cd25564b143c3803f013a366c1cb8011008a3d44021805d15c62ba403a886b19a50176043846f0076112c16b4045804600fc13080070cba130c37d4043801a008c01f82610a3e001c6cd8037006a4a9c3e1876f149a29141b08a46807f00dc95387c322ae008c8fb84110076147c47985d90216213c9164037801a00d40408015001e164c02e8afa801b00d40408015001a00dc01f8593135a48545ea403f810200fc10f8037001a005400892a71c663e3c3e287cb0f9a472c96287872742182c02281bd00a2334c27684fb0296205c9b380d9008501464cf810f1791011601b8011002a003405e403f806e003401a8081002a2a7449d8a890b26080a01bc00d006a005432e8071000e1ad42d880b7006e2a7449d8a93078e43d4897834d029e140c8174037801a08cc038865d006a16c435a80150102087c03880071706419c1e38b72801b0034040821f0046017429387c523960c7c30583250f86455c3bc8035007e147c32e803709422844032803b24a623fc208883323ee17d438c4037820a008c28f80a11b3500ae8de848a801b0034011851f0056149c3e291cb0ef200dc6cd84df076a47dc0318fe302ee0ff401d88ed095d00de006802b0a4e1f3401f8007010a00dc49a8531126d00de1018a66801b0214011851f0b660f5400392a70f8a1f0c3e687790ede1e1c00683b500c6060a006c035254e1f343c380230b66020400a8011006e2a2c49a8a7710960a843218f231ec63d44287836505e600342eb4037806a4a9c3e787390f9a1e1c01185b3002a485449e893110063d4406781e50d360d941b382a6806b00dc01a80150046058c0474037806a149c3e291cb006e008c36585e7121e00ec0228319062e238c0b683fd061a18ac3e687870ef2005402882ad00de0c84560406f802a0414183816900f9) (q (ReplayFast.packedGroup 6 0x5d40014039965e162c555402f80060d4c01c89f5000600e4017801127c600c401e8041143a002c0718a1b137a00542004041800600e4017801127c60104028800b00ad014600180510ca600e49f18031008200f43b1876d0ede1ca443d892509da016e07d886880a3000c028803927c600c4020803d005e016c4f189eb122e057c27680fb11823c1a02dc0030016000c9a18589007200bc00893e30062010401e805b089a015c3b1876f008613b402e8493090e03ec519405d8072038c4db405b800600c49a18589007a00e40178011143a286c07184011379015e02b803c80a327d401cc0030016000c01c93e30062010401e802f0b32017402f805b072e212482980f31eb2014407d89ad04da2f5202dc0030b324f8c02d405f847600f202dc05f20a100e600193e300620104017836f00b6018c1198851183e0d5c18288111eea3a542af90c3007201ac0104063800600f411293e320a6415408a8e6a80b70e5c02d405f9cd6042c82a405d8062161a02dc00327c6012a02cc04708e9014601e802f00a1015e8c68f07008e248a024c9bd0baa286a022c54901ed010e324864b16e901062de8002807f192c020403d800616f401e803f0afa000a01fc03f00060d4c071403f800600fc017804300162b9a021c003007e010c1cb800b15de253c57d8a4b12ce03ec26b844d0c6a13b443483150ee21dcc56292ab0ef21e14238827902b5010e001803f09a6002c5778afb12ce01062768156807f000c017801106a64f9c01e803f008e010402187fd0e8a405c56280e5089e1c1a021c047008646343b48793009213b40224049808e2734081884c808b29343258156808727545ba818b148d01060018353007a00fc023807b0aa2010427490e68083000c01f803d008e01ec04387630eee1da43c9855106a64f9c297802f183e105420d81a9118a1b340ae8084807f000c017894b09aa0d4c9f38ae901c629140c589d2807b4f8c00140359c5204547bb4031a7ce000a017c275000500ae29a8e408053096412b80bf005a04ea00ec24502cd006e2d2800280331cb4001400d8b5e000a004c01d0032006c06a40078016000e003800300b600a2003c0030056001c014807116961b6c00680b309ea154407d8008804701fc0414007800e00360018029207603ac072802b01b201da003c003005240ec03880070db603642a884e90166002405b80bb05e2078c1b987e10e6d00260018029076a01c488b8eb5021644a2003c0290086192c27a8003207601c436d80d90166020409e87850ee60152001c009011e015c017800709d2000c22a864b1e1604f2003c07d00560024014807109be000c0068633018e015c044808f02d204f41b1864b0eaa1e0c3c2878b0ba20d9c8e5874d0ee61ce40118f450932124c41d837301f2238c7f1831f0d6a0e5c04f8006801301f40188009005200d401e85e9040100d60148071001200c401780030aa213a4879803511ca187442086b50b6244ca01ac17d005211ac08e8f8b029e051c75a902d1f8200e40dd80e702261b149178363025500c60048b1b005100260148023001200342e88515000618cc014808f00de033c0638031001e4de41cb8cdb0a8a09c441d403198ba1dcc3bf402f80560222001c003005e00a4270811b001100be006800300fa00ac03785d5044e022401880350052023c07d80b300ba0d8c03284cd01ca003c9bc8d4901be0e9c01780330d2602743dd4035865e03f40a54003805201c4006800302060112001c02900e200ac0518089011e03ec05980350046238c0b48003018e0ff4127403580fa00342c580448007000c01e402f801e22cc07a402b80b200ac01486db001a175479f802f0046238c03383fd01f2028c04784e90e4500be014809100561b6c017800d00e200d4022810321ad00d601480a3099a00d201ec4df001e03e401e80f9007d00de075816a805700ac01b802900c64a0c020804900be00a2031c037023e00a2020c029006e01047e7405581f6049a020c063005200dc020854f00aa13a42d5821715ba028c05991f707fa372c22584af0ef6467c3b9807502720d3402540758182022a031c029006e010456e809a808300dc6098028807f003c07f4037801a02cc014846b006e163c04c86b4806f00dc0148091020d00de01b8029012201c4059800d0a2600bc29f87970e5208cc2d880b3018a419c02080fb237a024a01bc02901220d3403885b10d6a032a018c071005305b40318359007e01f40b6803700c60d3401880110dba00ac01487ab233e0c7c10b802f0bf2144404b403f81ca03b4068403780fa004401b8063005600a401f821f00ea01e405e93c501a501e6031802b005e004436e802915ba4f44021403f807e00440148155168900fe00886dd00c600a41ac857b011d00de01b803f089a018c36e802900220cf42bd835900f1035e07c842080c702240318029011e0d8c06b416d80c61b7403e80a300521eac3b38155196e023a069c0d7008500a60698029020f00342ea806e81a700a400685d1004600ac0b6806328321aec07c40298052008c2e9810701a601ba083c10702db01f4047806300ae043c65b92ab01121e0c09e41078052008c2e98059805601ba014c0630052101c047807d02aa0164037821f008900a601483fb071612840598045020e44bc07d808e82d7) (ReplayFast.packedGroup 6 0x172c3d986270011005e01088211a2200b400f809f004234441db80170a5a1ecc06785fa800300546b880050062023401280210bb200d44f1882113d2011c1ba80330016014c1de804f00820a4c0b88705007e0002019c5590bb2307c119885100860a4c29680330ad61c140268f26806b001401a80b6808720bc071909280830a5c01dc05d20d100d62ec8375000a002c1cb83bd0092010402788f9015a1e54267844f25d900c600280bd000e001400a803102ca01fa018c035000a00c201acd71006a00342ed80151ae2001458680070466156441780210bb214b467191f1189623540714035800a35c401280150bb6028c0108559006a39b438b825704b203ec107803b017e17c459a403d807a266201ace670ad639b2018c2250091005600a8327009100561b1802f002a309419380bc802b0054010802f061e112c018808f09be12142418105072e4c0c47c8076802b0d8c017830f0c9200d4021808f00c6011c00a8513089a0e9433b8c3e808700bc01a801500c603ec02a912e806b176404e4031889a018a017c007064e02da014c01d0199001604d8004804b025c002402180fa001200ec1490009005e0388055015200ec688400b800a050c03e8016800b00c402b8021003a04dc04c84a7009600940058551087a01ec3798421000a02ca005c05700160082012c01d004204dc28080570017051400e8057013200bc0058003004a045462040258a0a43ca010c0570132012c00e8057013200bc2538055012600840a8804509c603440d3801d00ae0264017809300aa129c0108151008a4b841c680070785008600e802500420c5c315809302323fbc2dd4025803a024c1a24021803a015c0a28340803b015c04c80310086015c01480cb0282015400380bd003a008401280ed018608cc0328e88804300d4005401d817a00c40218057005200848ee814502820154003855100b606ac0128f7d003a017a02dc04b082e0212021c0310086138c2538007018608cc41c805b017a01965c980ae80b73a2405e404380ae0154003801100620304062805f00ce010c975805186c6018a021c0431582011c23b87630ede01441b184ed00b6022a02fc05f002201940968095155a250c04081e320bd025602c80b100db2ccc03f81e30129017e008806913f2011c23b876d0e5201b402f40c5818200c40088105018a0094034803f0192043c4e640c9923e2494491865301f6011c2bc403f9d96272a012c021007e03240328025025a011c8748c1f1cd100fe008858901920194012804701ae036401f8aac81b3011c087869d12b61dc407d864b1215035e559810f12c1032612283ff1585031612c80c502a1030604c80568163267c975895e815f008406480b480af015c00590f1022a3a7203cc07909ea031a056c07b01ad00ee052803b000e02b201dc0c1007502b64428142807702b40588501005a04ec01d8153020a01bc03c85050007162406f81150005020e0ac81811fee0454725403b814a050c01d8007110900ee003803a80f344ec7618115225900ee06e88d715c200ec611861d00f2026c00c80dd25fa02bc05880e10bf617cc07c83fd01b20f3c063403b82860e5c0828149034601e4049803b017901ce01e899680a703bc029406f8016029c037814d014a025c073809b0e063aec041911b00e611f4075906904d2097c86c810d214103ae2a780f0810701bc005814d072e050a039c07320d209a412f90d921421d3c42b808311090116091804500a5039e005809b0179038e0208047016d029e04c800d07f1000e053800281bf1464001402fa5ba000a00fc02f003d036601781ce81ab151c00140d38922000a067c02f02c1032e017885c818f00bc4c140c5805e3282060d38b000502f60179144817700bc25640b7805e064a05ac02f022102ce0178c0e81574fd400140a3a372000a04fd39b000502768db800281370d440014099893e000a04bc6650005024e32b800281231954001408f805e2d22045c02f15a502260178b52810f00bc5d640838b42000a040c02f154d01fe0178b1680fb19a400140798cde000a03bc02f13dd01d60178b5080df000c037849f1f2100ae29b802a80df000c037851b1f2501ce2a78c1e80df1624084406b807a2652034c03d1239019e01783631691019601e895880c700bc5a5405f805e33e2024c02f0685002e001932f0006002c001804921fe127460f804a8093000c005905500c63a6c032804913aa289411389be8093000c87f849d002236dc02f84e50a121f6c3c18049255604848c64065805e41540318e9b0d7a01cc1348021218a0b8c1858d4500bd018e82a8063218a0a4c0018e9b00d21aa438d8269016a4f9c60c82f721660b3c929802080c7018c7908dbb000a012a031c00305264f9c17f800321fe127474d87050d7a008412a88850095017e276910080bb0454831403b800619540178589095a064c0888c310075015e9a7800280ab1274001403b80061c040178ab700e22af427684d5027a0d8c3c187850f020d943bc877322ae1d2c01d85db158500ee2ec84df158a015400780f9007617342e492530c52186c2f28aa480ab192c8a6805501561dfa028c02f280100f601e8041805e25f201ec9f3005e000c5b2803d1692002c91484ed1e461e0c3c291cb0ee62da455d8225063e2dac07d883a807b))) (q (ReplayFast.packedGroup 4 0x4043801b000600540008087000a01fc326830f0122023c31b80ab0016018c008844d09da35cc3a580b900264bcc3f48125178100060038017000200145844017805e00060018001011e0d8c0018005160500060028003003a005c3ff80150032005c2c78b050002028c0978619090e03a45284001800219242c78513008e03ec34e9390803b005400c801f0b1e08943f2851318620034192839b073e1c7c393876b0c9200848b8801c804318dc18984530f3d007e1128242803b1f9c3cd80010d1215b42b7843700c208fc09a81288033001405e40178a26005400b844d00a1005e0008651061e18dc97983630fce1d2c0314015800a0122007c003002100360818058800700140018055003a04c42a8802900f1000e0388055014a003401284df018e0054072800f004604c4077810501d602f408e81170eb600dc05d80db082e005c080806f0106000a00bc4ed188900562a88078801b137c241800f0aa2031c2738ec32242042c89d400b8016006c6b8400b800202d2004caa50032015400d80910146034c4ef8011044a040c01c90d7008e2cd434e8d72800335c400680070bb600540028b0d1ae2156400a80050062023401285d902e6000426f80d1002e002411980a1056630aa004c08d0042137c0688719001600ec0138297055e) (q (ReplayFast.packedGroup 3 0x1c0008005016d0006000800b06c60022000c005001605940028003002a002c006822502060d8c00780150002096c86b8a5f02e22d0a006c005002d000e0068971000a000c006806b00160d8c0368014801b002c0098003002200040398015000a005c006836301ad005e00081328027000c06a80150022004c01e85d102c601a2009c0030022035400a80470026005c00c8927021e00ac09f40198006011c00880150ba204fc5cc925a802f000c0088791002a249c551830f000a27b2009c003008e004408186a30b1625d2005c0130122028c0058013002a01dc06a810301123eac004c0050011004e00080748017) (ReplayFast.packedGroup 0 0x14e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37640 : (runProg 6 (evenMask 217) (s37640,get4 s37640 0) p37640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6637 := (m.poolC false [34, 43] [57] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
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
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h31 h44 h48 h63 h64 h68 h76 h84 h90 h93 h99 h102 h104 h107 h120 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u95 := (R u31 Z1553 31)
  have u38 := (R u102 Z1924 102)
  have u112 := (R u48 Z2454 48)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37640 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4050 u84 84),(R Z7401 u28 28),(R u1 Z4 1)⟩,⟨(R u1 Z827 1),(R Z5115 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1888,(R Z5958 u68 68),Z1888,Z1888⟩,⟨(R u57 Z2939 57),(R Z6688 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4314 u29 29) u93 93),(R Z7589 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1049 u29 29),Z5253,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2177,Z6108,Z2177,Z2177⟩,⟨(R u126 Z3206 126),(R Z6815 u68 68),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4598 u107 107),(R (R Z7760 u28 28) u104 104),(R u65 Z431 65)⟩,⟨(R u120 Z1217 120),(R (R Z5419 u29 29) u93 93),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z6280 u44 44),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3506,Z6929,Z3506,Z3506⟩⟩,⟨⟨Z654,Z4985,Z654,Z654⟩,⟨(R (R Z1657 u95 95) u128 128),(R (R Z5564 u29 29) u93 93),(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,⟨(R Z2662 u99 99),Z6448,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3758,(R Z7147 u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4132 u84 84),(R Z7450 u28 28),(R u65 Z25 65)⟩,⟨Z876,(R Z5155 u84 84),Z876,Z876⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R Z5990 u28 28) u68 68),(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u121 Z2958 121),(R (R Z6726 u68 68) u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4374 u29 29) u93 93),(R (R Z7623 u44 44) u104 104),(R u7 Z314 7)⟩,⟨Z1088,Z5305,Z1088,Z1088⟩,⟨(R (R Z2289 u107 107) u112 112),Z6146,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3351,(R (R Z6846 u28 28) u68 68),Z3351,Z3351⟩⟩,⟨⟨Z484,(R Z4913 u84 84),(R Z7812 u44 44),Z484⟩,⟨(R (R Z1311 u28 28) u30 30),Z5449,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 Z2541 121),Z6328,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3564,(R (R Z6996 u28 28) u104 104),Z3564,Z3564⟩⟩,⟨⟨Z689,(R Z5024 u107 107),Z689,Z689⟩,⟨(R Z1734 u38 38),(R Z5617 u107 107),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2694,(R Z6508 u99 99),Z2694,Z2694⟩,⟨Z3803,(R Z7197 u104 104),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4195,(R Z7497 u44 44),(R u1 Z41 1)⟩,⟨Z922,(R Z5195 u90 90),Z922,Z922⟩,⟨(R u71 Z2023 71),(R Z6026 u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z6760 u44 44) u68 68),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4402 u29 29) u93 93),(R Z7684 u44 44),(R u71 Z331 71)⟩,⟨(R Z1124 u118 118),(R (R (R Z5334 u29 29) u90 90) u93 93),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2342,Z6182,Z2342,Z2342⟩,⟨Z3388,(R (R Z6877 u68 68) u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z576 76),Z4935,(R Z7846 u104 104),(R u76 Z576 76)⟩,⟨(R Z1388 u95 95),Z5495,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2583,(R Z6362 u28 28),Z2583,Z2583⟩,⟨Z3642,(R Z7033 u44 44),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z716 7),(R Z5065 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1768,Z5696,Z1768,Z1768⟩,⟨(R Z2744 u61 61),(R Z6560 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3854,(R Z7275 u99 99),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4258 u29 29) u90 90) u93 93),(R (R Z7547 u99 99) u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨Z974,Z5218,Z974,Z974⟩,⟨(R u121 Z2117 121),Z6056,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z6789 u44 44) u68 68),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),Z4454,(R Z7729 u44 44),(R u71 Z368 71)⟩,⟨(R u71 Z1158 71),(R Z5361 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u126 Z2393 126),Z6230,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3447,Z6895,Z3447,Z3447⟩⟩,⟨⟨Z606,Z4961,Z606,Z606⟩,⟨(R u31 Z1559 31),(R (R Z5528 u29 29) u93 93),(R u31 Z1559 31),(R u31 Z1559 31)⟩,⟨Z2623,Z6404,Z2623,Z2623⟩,⟨Z3696,(R Z7097 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u48 Z773 48),(R Z5090 u84 84),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1825,(R Z5794 u107 107),Z1825,Z1825⟩,⟨(R u63 Z2842 63),(R Z6646 u99 99),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3879,Z7340,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4059 u90 90),(R Z7413 u28 28),(R u1 Z12 1)⟩,⟨(R u65 Z847 65),(R Z5122 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1899 102),(R Z5966 u68 68),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z2946 57),(R Z6696 u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z269 u38 38),Z4319,(R (R Z7593 u28 28) u44 44),(R Z269 u38 38)⟩,⟨(R Z1070 u93 93),Z5271,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2187,Z6116,Z2187,Z2187⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z6829 u28 28) u68 68),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z447,Z4674,(R (R Z7764 u28 28) u44 44),Z447⟩,⟨(R u120 Z1228 120),(R (R Z5425 u29 29) u93 93),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R u48 (R Z2475 u44 44) 48) u64 64),Z6294,(R (R u48 (R Z2475 u44 44) 48) u64 64),(R (R u48 (R Z2475 u44 44) 48) u64 64)⟩,⟨Z3519,(R Z6941 u104 104),Z3519,Z3519⟩⟩,⟨⟨(R Z675 u30 30),Z4996,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u1 Z1666 1),(R (R Z5577 u29 29) u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2666,(R Z6466 u99 99),Z2666,Z2666⟩,⟨Z3763,(R (R Z7154 u44 44) u99 99),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4142 u84 84),(R (R Z7469 u99 99) u104 104),(R u65 Z29 65)⟩,⟨Z884,(R (R Z5161 u84 84) u107 107),Z884,Z884⟩,⟨(R u7 Z1981 7),(R (R Z6002 u68 68) u99 99),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),(R (R Z6738 u28 28) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4383 u29 29) u93 93),(R Z7628 u44 44),(R u71 Z318 71)⟩,⟨(R Z1101 u30 30),(R Z5315 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2306,(R Z6154 u44 44),Z2306,Z2306⟩,⟨Z3357,(R (R Z6859 u44 44) u68 68),Z3357,Z3357⟩⟩,⟨⟨Z512,(R Z4919 u84 84),(R (R Z7824 u99 99) u104 104),Z512⟩,⟨(R u31 Z1352 31),Z5465,(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨(R u121 Z2548 121),Z6338,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3570,(R Z7011 u104 104),Z3570,Z3570⟩⟩,⟨⟨Z696,Z5031,Z696,Z696⟩,⟨(R u102 Z1744 102),Z5626,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u120 Z2703 120),(R Z6518 u44 44),(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3811,(R Z7222 u104 104),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4206,(R Z7512 u28 28),(R u1 Z45 1)⟩,⟨Z935,(R Z5200 u90 90),Z935,Z935⟩,⟨(R (R Z2053 u38 38) u56 56),Z6032,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z6774 u68 68) u104 104),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4407 u29 29) u93 93),(R Z7694 u28 28),(R u7 Z335 7)⟩,⟨(R Z1128 u118 118),(R Z5340 u90 90),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2347,Z6192,Z2347,Z2347⟩,⟨Z3415,(R Z6881 u68 68),Z3415,Z3415⟩⟩,⟨⟨(R u76 Z584 76),(R Z4940 u90 90),Z7852,(R u76 Z584 76)⟩,⟨(R Z1392 u95 95),(R (R Z5511 u29 29) u93 93),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2589,(R Z6376 u99 99),Z2589,Z2589⟩,⟨Z3649,(R Z7058 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u7 Z723 7),(R Z5071 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1779,(R Z5755 u107 107),Z1779,Z1779⟩,⟨(R Z2766 u118 118),(R Z6610 u104 104),(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z3861,(R Z7287 u44 44),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z160,(R Z4266 u90 90),(R (R Z7557 u44 44) u104 104),Z160⟩,⟨Z982,(R (R (R Z5226 u29 29) u93 93) u107 107),Z982,Z982⟩,⟨(R Z2131 u107 107),Z6072,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3117,(R Z6795 u68 68),Z3117,Z3117⟩⟩,⟨⟨(R u1 Z392 1),Z4482,(R Z7746 u28 28),(R u1 Z392 1)⟩,⟨(R u71 Z1171 71),(R Z5377 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u63 (R u48 Z2404 48) 63),Z6240,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3469,Z6899,Z3469,Z3469⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4967 u29 29) u93 93),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u63 (R u31 Z1571 31) 63),(R (R Z5545 u29 29) u93 93),(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨Z2631,(R Z6410 u28 28),Z2631,Z2631⟩,⟨Z3712,Z7104,Z3712,Z3712⟩⟩,⟨⟨(R u76 Z785 76),(R Z5096 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1834,Z5824,Z1834,Z1834⟩,⟨(R u120 Z2854 120),(R Z6654 u104 104),(R u120 Z2854 120),(R u120 Z2854 120)⟩,⟨Z3883,(R (R Z7357 u28 28) u104 104),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4074,Z7421,(R u1 Z16 1)⟩,⟨(R u65 Z854 65),(R Z5132 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1905 102),(R Z5974 u68 68),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z2950 121),Z6708,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4334 u107 107),(R Z7607 u104 104),(R u102 Z289 102)⟩,⟨(R Z1075 u93 93),(R Z5277 u107 107),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2209,Z6124,Z2209,Z2209⟩,⟨Z3321,(R Z6836 u68 68),Z3321,Z3321⟩⟩,⟨⟨Z460,Z4714,(R Z7768 u28 28),Z460⟩,⟨(R u57 Z1244 57),Z5431,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2507,Z6302,Z2507,Z2507⟩,⟨Z3525,(R Z6955 u44 44),Z3525,Z3525⟩⟩,⟨⟨Z679,(R Z5012 u107 107),Z679,Z679⟩,⟨(R u65 Z1695 65),Z5593,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2674,(R Z6476 u104 104),Z2674,Z2674⟩,⟨Z3778,(R (R Z7163 u44 44) u104 104),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4151 u84 84),(R Z7474 u104 104),(R u65 Z33 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5170 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),(R (R Z6010 u68 68) u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6744 u44 44) u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4387 u29 29) u93 93) u107 107),(R Z7639 u44 44),(R u71 Z322 71)⟩,⟨Z1105,(R Z5321 u90 90),Z1105,Z1105⟩,⟨(R Z2318 u61 61),Z6164,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3375,(R (R (R Z6864 u68 68) u99 99) u104 104),Z3375,Z3375⟩⟩,⟨⟨Z519,Z4924,(R (R Z7829 u44 44) u99 99),Z519⟩,⟨(R Z1365 u28 28),Z5471,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2563,Z6346,Z2563,Z2563⟩,⟨Z3611,(R Z7019 u99 99),Z3611,Z3611⟩⟩,⟨⟨Z702,Z5052,Z702,Z702⟩,⟨(R u102 Z1751 102),Z5645,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2716 u84 84),(R (R Z6542 u28 28) u99 99),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3823,(R (R Z7250 u28 28) u99 99),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4234,(R Z7523 u28 28),(R u65 Z69 65)⟩,⟨Z958,(R (R Z5208 u29 29) u93 93),Z958,Z958⟩,⟨(R u57 Z2091 57),Z6040,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3033 57),(R Z6780 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4416 u29 29) u93 93),(R (R Z7713 u99 99) u104 104),(R u7 Z339 7)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z5346 u90 90),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R u62 Z2358 62),(R Z6208 u99 99),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3425,Z6886,Z3425,Z3425⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z4947 u90 90),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨(R u76 Z1430 76),(R (R Z5516 u29 29) u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2607 u118 118),(R Z6384 u104 104),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3661,(R Z7072 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5076 u84 84) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1789,Z5763,Z1789,Z1789⟩,⟨(R u62 Z2777 62),Z6628,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3866,(R Z7300 u99 99),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4278 u90 90) u107 107),(R Z7563 u44 44),(R Z165 u12 12)⟩,⟨(R Z991 u28 28),(R (R Z5231 u29 29) u93 93),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R Z2159 u44 44),(R Z6084 u104 104),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3123 u128 128),(R (R Z6802 u44 44) u68 68),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u1 Z405 1),Z4498,(R (R (R Z7750 u28 28) u44 44) u99 99),(R u1 Z405 1)⟩,⟨Z1193,(R (R Z5385 u90 90) u107 107),Z1193,Z1193⟩,⟨(R u63 (R u48 Z2409 48) 63),(R Z6254 u28 28),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3488,Z6916,Z3488,Z3488⟩⟩,⟨⟨Z638,(R (R Z4973 u29 29) u93 93),Z638,Z638⟩,⟨(R u31 Z1614 31),(R (R (R Z5551 u29 29) u93 93) u107 107),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2637,(R Z6424 u99 99),Z2637,Z2637⟩,⟨Z3718,(R Z7123 u104 104),Z3718,Z3718⟩⟩,⟨⟨(R u76 Z796 76),(R (R (R Z5103 u29 29) u84 84) u93 93),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1858,Z5853,Z1858,Z1858⟩,⟨Z2863,Z6672,Z2863,Z2863⟩,⟨(R Z3903 u84 84),(R Z7370 u99 99),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4124 u84 84),(R Z7439 u104 104),(R u65 Z20 65)⟩,⟨Z865,(R Z5149 u84 84),Z865,Z865⟩,⟨(R u102 Z1959 102),(R Z5982 u68 68),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u121 Z2954 121),(R Z6719 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4370 u29 29) u93 93),(R (R Z7614 u44 44) u99 99),(R u102 Z293 102)⟩,⟨Z1080,Z5288,Z1080,Z1080⟩,⟨(R Z2214 u44 44),Z6138,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3326,(R (R Z6842 u28 28) u68 68),Z3326,Z3326⟩⟩,⟨⟨Z473,(R (R (R Z4907 u29 29) u84 84) u93 93),(R Z7801 u99 99),Z473⟩,⟨(R u121 Z1277 121),Z5444,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2518 57),Z6318,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3547,(R Z6978 u44 44),Z3547,Z3547⟩⟩,⟨⟨Z684,Z5017,Z684,Z684⟩,⟨Z1715,Z5611,Z1715,Z1715⟩,⟨Z2681,Z6486,Z2681,Z2681⟩,⟨Z3784,Z7170,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4182 u84 84),(R Z7485 u44 44),(R u1 Z37 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5185 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),(R Z6018 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6754 u28 28) u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4392 u29 29) u93 93),(R Z7651 u28 28),(R u71 Z327 71)⟩,⟨Z1113,(R (R (R Z5328 u29 29) u90 90) u93 93),Z1113,Z1113⟩,⟨Z2332,Z6174,Z2332,Z2332⟩,⟨Z3382,(R (R Z6869 u68 68) u104 104),Z3382,Z3382⟩⟩,⟨⟨Z531,Z4929,(R Z7838 u44 44),Z531⟩,⟨Z1376,Z5482,Z1376,Z1376⟩,⟨Z2576,Z6354,Z2576,Z2576⟩,⟨Z3619,(R Z7028 u104 104),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z707 7),(R Z5060 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u102 Z1757 102),Z5668,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2735,(R (R Z6550 u28 28) u104 104),Z2735,Z2735⟩,⟨Z3833,(R Z7256 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z88,(R Z4253 u90 90),(R Z7528 u28 28),Z88⟩,⟨(R Z968 u84 84),(R Z5213 u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u57 Z2099 57),Z6048,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3059 121),(R Z6785 u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4434 u107 107),(R (R Z7723 u44 44) u104 104),(R u7 Z343 7)⟩,⟨(R u7 Z1145 7),(R (R Z5354 u90 90) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u126 Z2380 126),(R Z6218 u44 44),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3441,Z6890,Z3441,Z3441⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z4956,(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R u126 Z1542 126),(R (R (R Z5523 u29 29) u93 93) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2613,Z6394,Z2613,Z2613⟩,⟨Z3670,(R Z7085 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R Z754 u95 95),(R (R Z5082 u84 84) u90 90),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1819,Z5777,Z1819,Z1819⟩,⟨Z2825,(R (R Z6637 u44 44) u99 99),Z2825,Z2825⟩,⟨Z3875,(R Z7325 u99 99),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4290 u90 90),(R Z7578 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,(R Z5238 u107 107),Z1023,Z1023⟩,⟨Z2164,Z6094,Z2164,Z2164⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R Z6808 u28 28) u68 68),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4566,(R (R Z7754 u28 28) u104 104),(R u65 Z422 65)⟩,⟨(R Z1206 u56 56),(R Z5395 u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R Z6268 u99 99),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3500,(R Z6925 u99 99),Z3500,Z3500⟩⟩,⟨⟨(R Z650 u93 93),Z4979,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1649,(R (R (R Z5557 u29 29) u93 93) u107 107),Z1649,Z1649⟩,⟨Z2652,(R Z6434 u44 44),Z2652,Z2652⟩,⟨Z3735,(R (R Z7132 u28 28) u104 104),Z3735,Z3735⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5109 u29 29) u84 84) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1869 u68 68) u99 99) u104 104),Z5922,(R (R (R Z1869 u68 68) u99 99) u104 104),(R (R (R Z1869 u68 68) u99 99) u104 104)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z6680 u104 104),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,⟨Z3927,(R Z7380 u99 99),Z3927,Z3927⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4053,(R Z7404 u99 99),(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R Z5117 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1893 u38 38),(R Z5960 u68 68),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z2940 57),(R Z6689 u44 44),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4315 u29 29) u93 93),(R (R Z7590 u28 28) u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1050,Z5254,Z1050,Z1050⟩,⟨Z2183,Z6110,Z2183,Z2183⟩,⟨(R u126 Z3209 126),(R Z6816 u68 68),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z436,(R Z4602 u107 107),(R (R Z7761 u28 28) u104 104),Z436⟩,⟨Z1222,(R (R Z5421 u29 29) u93 93),Z1222,Z1222⟩,⟨(R (R Z2453 u107 107) u127 127),Z6284,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3512,Z6931,Z3512,Z3512⟩⟩,⟨⟨Z657,Z4986,Z657,Z657⟩,⟨(R Z1658 u128 128),(R (R Z5572 u29 29) u93 93),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2663 u99 99),Z6452,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3759,Z7149,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4134 u29 29) u84 84) u93 93),(R Z7452 u28 28),(R u65 Z26 65)⟩,⟨Z877,(R (R Z5157 u84 84) u107 107),Z877,Z877⟩,⟨(R (R u102 Z1975 102) u118 118),(R (R Z5992 u28 28) u68 68),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u121 Z2959 121),(R (R Z6727 u44 44) u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4375 u29 29) u93 93),(R Z7624 u104 104),(R u7 Z315 7)⟩,⟨Z1089,Z5308,Z1089,Z1089⟩,⟨Z2295,Z6148,Z2295,Z2295⟩,⟨Z3352,(R (R Z6847 u28 28) u68 68),Z3352,Z3352⟩⟩,⟨⟨(R Z491 u90 90),(R Z4915 u84 84),(R Z7813 u44 44),(R Z491 u90 90)⟩,⟨(R Z1312 u28 28),Z5450,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u121 Z2542 121),(R Z6330 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3566,(R (R Z6997 u28 28) u44 44),Z3566,Z3566⟩⟩,⟨⟨Z690,(R Z5025 u107 107),Z690,Z690⟩,⟨(R Z1735 u38 38),(R Z5619 u107 107),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2695,Z6512,Z2695,Z2695⟩,⟨Z3805,(R Z7208 u99 99),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4199 u29 29) u93 93),Z7498,(R u1 Z42 1)⟩,⟨Z924,(R Z5196 u90 90),Z924,Z924⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z6028 u68 68),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u57 Z3020 57),(R Z6764 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4403 u29 29) u93 93),(R Z7689 u28 28),(R u71 Z332 71)⟩,⟨(R Z1125 u118 118),(R (R (R Z5335 u29 29) u90 90) u93 93),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2344,Z6184,Z2344,Z2344⟩,⟨Z3390,(R (R Z6878 u44 44) u68 68),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z578 76),(R Z4937 u90 90),(R Z7849 u44 44),(R u76 Z578 76)⟩,⟨(R Z1389 u95 95),Z5499,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2584,Z6370,Z2584,Z2584⟩,⟨Z3644,Z7035,Z3644,Z3644⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z5067 u84 84),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1770,Z5698,Z1770,Z1770⟩,⟨(R Z2745 u61 61),(R Z6562 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3858,(R Z7278 u104 104),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4259 u29 29) u90 90) u93 93),(R (R Z7548 u44 44) u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,(R (R Z5222 u29 29) u93 93),Z976,Z976⟩,⟨(R u121 Z2119 121),Z6060,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6790 u68 68),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z4462,(R (R Z7741 u28 28) u99 99),(R (R Z386 u68 68) u104 104)⟩,⟨(R u71 Z1161 71),(R (R Z5373 u90 90) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6232,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3452,(R Z6896 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R Z620 u29 29),Z4962,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u63 (R u31 Z1560 31) 63),(R (R Z5530 u29 29) u93 93),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨Z2625,Z6406,Z2625,Z2625⟩,⟨Z3707,(R Z7100 u99 99),Z3707,Z3707⟩⟩,⟨⟨(R u48 Z774 48),(R Z5092 u84 84),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1828,(R Z5802 u107 107),Z1828,Z1828⟩,⟨(R u63 Z2843 63),(R Z6648 u99 99),(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z3880,(R Z7346 u99 99),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4066 u29 29) u93 93),(R Z7416 u99 99),(R u1 Z13 1)⟩,⟨(R u65 Z849 65),(R Z5123 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1900 102),(R Z5968 u68 68),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u57 Z2947 57),(R Z6698 u44 44),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z270 u38 38),Z4322,(R Z7594 u28 28),(R Z270 u38 38)⟩,⟨Z1072,Z5272,Z1072,Z1072⟩,⟨Z2188,Z6118,Z2188,Z2188⟩,⟨Z3317,(R Z6831 u68 68),Z3317,Z3317⟩⟩,⟨⟨Z450,Z4686,(R (R Z7765 u28 28) u44 44),Z450⟩,⟨(R Z1229 u84 84),(R (R Z5426 u29 29) u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R u48 (R Z2477 u44 44) 48) u64 64),Z6296,(R (R u48 (R Z2477 u44 44) 48) u64 64),(R (R u48 (R Z2477 u44 44) 48) u64 64)⟩,⟨Z3521,(R Z6942 u44 44),Z3521,Z3521⟩⟩,⟨⟨(R Z676 u30 30),Z4997,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u1 Z1672 1),(R (R Z5579 u29 29) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2668,(R Z6468 u99 99),Z2668,Z2668⟩,⟨Z3764,(R Z7155 u99 99),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4144 u84 84),(R (R Z7470 u44 44) u99 99),(R u65 Z30 65)⟩,⟨Z887,(R (R Z5163 u84 84) u107 107),Z887,Z887⟩,⟨(R u7 Z1984 7),(R (R Z6004 u68 68) u99 99),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),(R Z6740 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4384 u29 29) u93 93),(R Z7629 u44 44),(R u71 Z319 71)⟩,⟨(R Z1102 u30 30),(R Z5317 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2310,Z6158,Z2310,Z2310⟩,⟨Z3359,(R Z6860 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R Z514 u12 12),(R Z4921 u90 90),(R (R Z7825 u99 99) u104 104),(R Z514 u12 12)⟩,⟨Z1355,Z5467,Z1355,Z1355⟩,⟨(R u121 Z2550 121),Z6340,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3572,(R Z7016 u99 99),Z3572,Z3572⟩⟩,⟨⟨Z699,Z5034,Z699,Z699⟩,⟨Z1746,Z5630,Z1746,Z1746⟩,⟨(R u120 Z2704 120),Z6522,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3817,Z7224,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4213,(R Z7517 u104 104),(R u65 Z66 65)⟩,⟨Z938,(R Z5202 u90 90),Z938,Z938⟩,⟨Z2083,Z6034,Z2083,Z2083⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z6775 u44 44) u68 68),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4408 u29 29) u93 93),(R Z7695 u28 28),(R u7 Z336 7)⟩,⟨Z1129,(R Z5342 u90 90),Z1129,Z1129⟩,⟨Z2348,(R Z6194 u28 28),Z2348,Z2348⟩,⟨Z3417,(R Z6882 u68 68),Z3417,Z3417⟩⟩,⟨⟨(R u76 Z585 76),(R Z4942 u90 90),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1393 u95 95),(R (R (R Z5512 u29 29) u93 93) u107 107),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2590,Z6378,Z2590,Z2590⟩,⟨Z3651,(R Z7061 u99 99),Z3651,Z3651⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R (R Z5073 u84 84) u90 90),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1782,(R Z5756 u107 107),Z1782,Z1782⟩,⟨(R Z2767 u118 118),(R Z6612 u104 104),(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z3862,(R Z7288 u44 44),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4274 u90 90),(R Z7559 u104 104),(R Z162 u12 12)⟩,⟨Z983,(R (R Z5227 u29 29) u93 93),Z983,Z983⟩,⟨Z2136,(R Z6074 u99 99),Z2136,Z2136⟩,⟨(R Z3118 u128 128),(R (R Z6796 u28 28) u68 68),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4490,(R Z7747 u28 28),(R u1 Z398 1)⟩,⟨(R u71 Z1174 71),(R Z5380 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u48 Z2406 48),Z6244,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3470,Z6900,Z3470,Z3470⟩⟩,⟨⟨Z626,(R (R Z4969 u29 29) u93 93),Z626,Z626⟩,⟨(R u63 (R u31 Z1572 31) 63),(R (R Z5546 u29 29) u93 93),(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,⟨Z2632,(R Z6412 u28 28),Z2632,Z2632⟩,⟨Z3713,Z7105,Z3713,Z3713⟩⟩,⟨⟨Z787,(R Z5097 u84 84),Z787,Z787⟩,⟨Z1837,Z5826,Z1837,Z1837⟩,⟨(R u120 Z2855 120),(R Z6656 u104 104),(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨Z3884,(R (R Z7358 u28 28) u44 44),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4098,(R Z7427 u99 99),(R u1 Z17 1)⟩,⟨(R u65 Z856 65),(R Z5133 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1923,(R Z5976 u68 68),Z1923,Z1923⟩,⟨(R u121 Z2951 121),(R Z6713 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z290,Z4350,(R Z7608 u44 44),Z290⟩,⟨Z1076,(R Z5279 u107 107),Z1076,Z1076⟩,⟨(R Z2210 u44 44),Z6128,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3322,(R Z6837 u68 68),Z3322,Z3322⟩⟩,⟨⟨(R Z462 u12 12),(R Z4904 u84 84),(R (R Z7798 u99 99) u104 104),(R Z462 u12 12)⟩,⟨(R u57 Z1245 57),Z5433,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2509 57),Z6304,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3528,(R Z6961 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z680,Z5013,Z680,Z680⟩,⟨(R u65 Z1703 65),Z5596,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2675,(R Z6478 u44 44),Z2675,Z2675⟩,⟨Z3780,(R Z7165 u104 104),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4154 u84 84) u107 107),(R (R Z7479 u44 44) u104 104),(R u65 Z34 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5178 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),(R (R Z6012 u68 68) u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6745 u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4388 u29 29) u93 93) u107 107),(R (R Z7647 u28 28) u104 104),(R u71 Z324 71)⟩,⟨Z1107,(R Z5322 u90 90),Z1107,Z1107⟩,⟨(R Z2319 u61 61),Z6166,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3376,(R (R (R Z6865 u44 44) u68 68) u99 99),Z3376,Z3376⟩⟩,⟨⟨(R u76 Z520 76),Z4925,(R Z7830 u99 99),(R u76 Z520 76)⟩,⟨Z1369,(R Z5475 u107 107),Z1369,Z1369⟩,⟨Z2567,Z6348,Z2567,Z2567⟩,⟨Z3613,(R Z7021 u99 99),Z3613,Z3613⟩⟩,⟨⟨Z703,(R (R Z5057 u84 84) u90 90),Z703,Z703⟩,⟨Z1752,Z5648,Z1752,Z1752⟩,⟨Z2719,(R Z6546 u28 28),Z2719,Z2719⟩,⟨Z3824,(R (R Z7252 u28 28) u104 104),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4236,(R (R Z7524 u28 28) u99 99),(R u65 Z70 65)⟩,⟨(R Z964 u84 84),Z5209,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u57 Z2093 57),Z6042,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3034 57),(R Z6781 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4422,(R (R Z7714 u44 44) u99 99),(R u7 Z340 7)⟩,⟨(R u7 Z1139 7),(R Z5347 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u62 (R u48 Z2360 48) 62),Z6212,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3427,Z6887,Z3427,Z3427⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R (R Z4952 u29 29) u93 93),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R u76 Z1439 76),(R (R Z5517 u29 29) u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2608 u118 118),(R Z6386 u44 44),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3663,(R Z7075 u99 99),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5078 u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1790,Z5766,Z1790,Z1790⟩,⟨(R u62 Z2781 62),(R Z6632 u99 99),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3868,(R Z7302 u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4282 u90 90),Z7564,(R Z166 u12 12)⟩,⟨(R Z992 u28 28),(R (R Z5233 u29 29) u93 93),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z2160 u44 44),(R Z6086 u44 44),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6803 u68 68),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4506,(R (R Z7751 u28 28) u99 99),(R u65 Z415 65)⟩,⟨Z1199,(R (R Z5388 u90 90) u107 107),Z1199,Z1199⟩,⟨(R u63 (R u48 Z2411 48) 63),(R Z6256 u28 28),(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3489,Z6917,Z3489,Z3489⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4974 u29 29) u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5553 u29 29) u93 93) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2643,Z6428,Z2643,Z2643⟩,⟨Z3719,(R Z7124 u44 44),Z3719,Z3719⟩⟩,⟨⟨Z798,(R (R (R Z5105 u29 29) u84 84) u93 93),Z798,Z798⟩,⟨(R (R Z1865 u99 99) u104 104),Z5855,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨(R Z2877 u127 127),(R (R Z6674 u44 44) u104 104),(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨(R Z3911 u90 90),(R Z7377 u99 99),(R Z3911 u90 90),(R Z3911 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4127 u84 84) u90 90),(R (R Z7446 u28 28) u99 99),(R u65 Z21 65)⟩,⟨Z866,(R Z5151 u84 84),Z866,Z866⟩,⟨(R u102 Z1968 102),(R Z5984 u68 68),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u121 Z2955 121),(R (R Z6721 u28 28) u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z294,(R (R Z4371 u29 29) u93 93),(R Z7615 u99 99),Z294⟩,⟨Z1082,Z5290,Z1082,Z1082⟩,⟨(R u76 Z2283 76),Z6140,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3327,(R (R (R Z6843 u28 28) u68 68) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u76 Z477 76),(R Z4909 u84 84),(R (R Z7808 u44 44) u104 104),(R u76 Z477 76)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5445 u107 107),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u57 Z2522 57),Z6320,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3550,Z6979,Z3550,Z3550⟩⟩,⟨⟨Z685,Z5019,Z685,Z685⟩,⟨Z1720,Z5612,Z1720,Z1720⟩,⟨Z2682,Z6488,Z2682,Z2682⟩,⟨Z3786,(R Z7181 u99 99),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4190 u90 90),Z7490,(R u1 Z38 1)⟩,⟨Z917,(R Z5188 u84 84),Z917,Z917⟩,⟨(R u7 Z1997 7),(R Z6020 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6756 u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4397 u29 29) u93 93),(R (R Z7668 u99 99) u104 104),(R u71 Z328 71)⟩,⟨Z1114,(R (R (R Z5330 u29 29) u90 90) u93 93),Z1114,Z1114⟩,⟨Z2334,Z6176,Z2334,Z2334⟩,⟨Z3384,(R (R (R Z6874 u44 44) u68 68) u104 104),Z3384,Z3384⟩⟩,⟨⟨(R Z545 u107 107),Z4931,(R (R Z7843 u44 44) u104 104),(R Z545 u107 107)⟩,⟨Z1377,Z5484,Z1377,Z1377⟩,⟨Z2579,Z6356,Z2579,Z2579⟩,⟨Z3620,(R Z7029 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z710 7),(R Z5061 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1758,Z5670,Z1758,Z1758⟩,⟨Z2738,(R (R Z6552 u28 28) u104 104),Z2738,Z2738⟩,⟨Z3835,(R Z7267 u104 104),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4254 u90 90),(R Z7529 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z969,Z5214,Z969,Z969⟩,⟨(R u57 Z2100 57),Z6050,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3069 u107 107) u127 127),(R (R Z6786 u68 68) u99 99),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z344 7),Z4438,(R Z7725 u104 104),(R u7 Z344 7)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z5355 u90 90),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6224,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3443,(R Z6891 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R Z4957 u107 107),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R u126 Z1546 126),(R (R Z5524 u29 29) u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2616,Z6396,Z2616,Z2616⟩,⟨Z3689,(R Z7088 u99 99),Z3689,Z3689⟩⟩,⟨⟨Z758,(R (R Z5083 u84 84) u90 90),Z758,Z758⟩,⟨Z1821,Z5784,Z1821,Z1821⟩,⟨(R u63 Z2836 63),(R (R Z6638 u44 44) u99 99),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3876,(R Z7333 u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4294 u90 90),(R Z7583 u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1044 u29 29),Z5241,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2166,Z6098,Z2166,Z2166⟩,⟨(R u126 Z3198 126),(R Z6810 u68 68),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4570,(R (R Z7755 u28 28) u44 44),(R u65 Z424 65)⟩,⟨(R Z1207 u56 56),(R Z5403 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R Z2449 u107 107) u112 112),Z6272,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3501,Z6926,Z3501,Z3501⟩⟩,⟨⟨(R Z651 u93 93),Z4981,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1654 u95 95) u128 128),(R (R Z5560 u29 29) u93 93),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,⟨Z2657,Z6438,Z2657,Z2657⟩,⟨Z3737,(R (R Z7133 u28 28) u44 44),Z3737,Z3737⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5110 u29 29) u84 84) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1870 u68 68) u104 104),Z5942,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R Z6682 u104 104),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩,⟨(R Z3939 u107 107),(R (R Z7388 u44 44) u104 104),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4054,(R Z7406 u104 104),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R (R Z5118 u84 84) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1894 u38 38),(R Z5962 u68 68),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z2941 57),(R Z6690 u44 44),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z247,(R (R Z4316 u29 29) u93 93),(R Z7591 u28 28),Z247⟩,⟨Z1053,(R Z5268 u107 107),Z1053,Z1053⟩,⟨Z2185,Z6112,Z2185,Z2185⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R Z6824 u68 68) u104 104),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨Z440,(R Z4614 u107 107),(R (R Z7762 u28 28) u104 104),Z440⟩,⟨(R u120 Z1223 120),(R (R (R Z5422 u29 29) u93 93) u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u48 Z2463 48),Z6288,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3515,(R Z6936 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z663,Z4987,Z663,Z663⟩,⟨Z1659,(R (R Z5573 u29 29) u93 93),Z1659,Z1659⟩,⟨(R Z2664 u99 99),(R Z6454 u28 28),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3760,(R Z7152 u99 99),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4135 u29 29) u84 84) u93 93),(R Z7461 u99 99),(R u65 Z27 65)⟩,⟨Z879,(R (R Z5159 u84 84) u107 107),Z879,Z879⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R Z5998 u68 68),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u121 Z2960 121),(R Z6732 u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4376 u29 29) u93 93),(R Z7625 u104 104),(R u7 Z316 7)⟩,⟨(R Z1097 u30 30),(R (R (R Z5313 u29 29) u90 90) u93 93),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2297,(R Z6150 u104 104),Z2297,Z2297⟩,⟨Z3353,(R (R Z6856 u68 68) u99 99),Z3353,Z3353⟩⟩,⟨⟨Z493,(R Z4916 u84 84),(R Z7814 u44 44),Z493⟩,⟨(R (R Z1314 u28 28) u30 30),Z5452,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u121 Z2544 121),(R Z6332 u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3568,(R Z7000 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z692,(R Z5027 u107 107),Z692,Z692⟩,⟨(R u102 Z1739 102),(R Z5621 u107 107),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u120 Z2697 120),(R Z6514 u104 104),(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3806,(R Z7210 u104 104),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4200 u29 29) u93 93),Z7499,(R u1 Z43 1)⟩,⟨Z926,(R Z5198 u90 90),Z926,Z926⟩,⟨(R u48 Z2035 48),Z6029,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u57 Z3021 57),(R (R Z6769 u28 28) u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4404 u29 29) u93 93),(R (R Z7692 u28 28) u104 104),(R u71 Z333 71)⟩,⟨(R Z1126 u118 118),(R (R (R Z5336 u29 29) u90 90) u93 93),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2345,Z6186,Z2345,Z2345⟩,⟨Z3412,(R (R Z6879 u44 44) u68 68),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z579 76),(R (R (R Z4938 u29 29) u90 90) u93 93),(R Z7850 u44 44),(R u76 Z579 76)⟩,⟨(R Z1390 u95 95),Z5501,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2585,Z6372,Z2585,Z2585⟩,⟨Z3645,(R Z7046 u99 99),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z720 7),(R Z5068 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1771,Z5700,Z1771,Z1771⟩,⟨Z2761,(R Z6566 u28 28),Z2761,Z2761⟩,⟨Z3859,(R (R Z7283 u44 44) u104 104),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4260 u29 29) u90 90) u93 93),(R Z7549 u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨Z977,(R (R Z5223 u29 29) u93 93),Z977,Z977⟩,⟨(R u121 Z2126 121),(R Z6062 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3106,(R Z6791 u68 68),Z3106,Z3106⟩⟩,⟨⟨Z387,Z4474,(R (R Z7743 u28 28) u104 104),Z387⟩,⟨(R u71 Z1165 71),(R Z5374 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2401,Z6236,Z2401,Z2401⟩,⟨Z3456,(R Z6897 u44 44),Z3456,Z3456⟩⟩,⟨⟨Z621,Z4964,Z621,Z621⟩,⟨(R u63 (R u31 Z1562 31) 63),(R (R (R Z5542 u29 29) u93 93) u107 107),(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨Z2626,Z6408,Z2626,Z2626⟩,⟨Z3708,(R Z7102 u104 104),Z3708,Z3708⟩⟩,⟨⟨(R u48 Z778 48),(R (R Z5093 u84 84) u107 107),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1830,(R Z5805 u107 107),Z1830,Z1830⟩,⟨(R Z2848 u56 56),(R Z6650 u99 99),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3881,(R (R Z7355 u28 28) u99 99),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4067 u29 29) u93 93),(R Z7418 u104 104),(R u1 Z14 1)⟩,⟨(R u65 Z851 65),(R Z5128 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1902 102),(R Z5970 u68 68),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6702,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z287,Z4324,(R Z7595 u28 28),Z287⟩,⟨(R Z1073 u93 93),Z5273,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2204,Z6120,Z2204,Z2204⟩,⟨Z3318,(R (R Z6834 u68 68) u104 104),Z3318,Z3318⟩⟩,⟨⟨Z457,Z4694,(R Z7766 u28 28),Z457⟩,⟨Z1235,(R (R Z5427 u29 29) u93 93),Z1235,Z1235⟩,⟨(R (R u48 (R Z2479 u44 44) 48) u64 64),Z6298,(R (R u48 (R Z2479 u44 44) 48) u64 64),(R (R u48 (R Z2479 u44 44) 48) u64 64)⟩,⟨Z3522,Z6946,Z3522,Z3522⟩⟩,⟨⟨(R Z677 u30 30),Z4998,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1692 65),(R (R Z5582 u29 29) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2669,Z6472,Z2669,Z2669⟩,⟨Z3775,(R Z7156 u99 99),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4149 u84 84),(R Z7471 u99 99),(R u65 Z31 65)⟩,⟨Z897,(R Z5166 u84 84),Z897,Z897⟩,⟨(R u7 Z1986 7),(R Z6006 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2964 121),(R (R Z6741 u68 68) u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4385 u29 29) u93 93) u107 107),Z7630,(R u71 Z320 71)⟩,⟨Z1103,(R (R Z5318 u90 90) u107 107),Z1103,Z1103⟩,⟨Z2313,Z6160,Z2313,Z2313⟩,⟨Z3372,(R Z6861 u68 68),Z3372,Z3372⟩⟩,⟨⟨(R Z515 u12 12),Z4922,(R (R Z7827 u44 44) u99 99),(R Z515 u12 12)⟩,⟨(R u31 Z1358 31),Z5468,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u121 Z2551 121),Z6342,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3609,(R (R Z7017 u99 99) u104 104),Z3609,Z3609⟩⟩,⟨⟨Z700,Z5042,Z700,Z700⟩,⟨(R u102 Z1749 102),Z5638,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2706,Z6524,Z2706,Z2706⟩,⟨Z3818,Z7225,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4214,(R Z7518 u44 44),(R u65 Z67 65)⟩,⟨Z940,(R Z5203 u90 90),Z940,Z940⟩,⟨(R u57 Z2086 57),Z6036,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6776 u68 68),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4414 u29 29) u93 93),(R Z7696 u28 28),(R u7 Z337 7)⟩,⟨(R u7 Z1132 7),(R (R Z5343 u90 90) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u62 (R u48 Z2351 48) 62),Z6202,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3422,Z6884,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z588 76),(R Z4944 u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u76 Z1426 76),(R (R Z5513 u29 29) u93 93),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2596,Z6380,Z2596,Z2596⟩,⟨Z3654,(R Z7063 u104 104),Z3654,Z3654⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R (R Z5074 u29 29) u84 84) u90 90) u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1787,(R Z5759 u107 107),Z1787,Z1787⟩,⟨(R Z2769 u118 118),(R Z6614 u44 44),(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z3863,Z7295,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4275 u90 90),(R Z7561 u44 44),(R Z163 u12 12)⟩,⟨Z986,(R (R Z5229 u29 29) u93 93),Z986,Z986⟩,⟨Z2145,(R Z6076 u99 99),Z2145,Z2145⟩,⟨(R Z3119 u128 128),(R (R Z6799 u68 68) u99 99),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u1 Z402 1),Z4494,(R (R Z7748 u28 28) u99 99),(R u1 Z402 1)⟩,⟨Z1182,(R (R Z5382 u90 90) u107 107),Z1182,Z1182⟩,⟨(R u63 (R u48 Z2407 48) 63),Z6248,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3471,Z6911,Z3471,Z3471⟩⟩,⟨⟨Z629,(R (R (R Z4970 u29 29) u93 93) u107 107),Z629,Z629⟩,⟨(R u31 (R Z1574 u29 29) 31),(R (R Z5547 u29 29) u93 93),(R u31 (R Z1574 u29 29) 31),(R u31 (R Z1574 u29 29) 31)⟩,⟨Z2634,Z6420,Z2634,Z2634⟩,⟨Z3715,(R Z7114 u44 44),Z3715,Z3715⟩⟩,⟨⟨(R u76 Z790 76),(R Z5098 u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1839 u44 44),Z5830,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u120 Z2857 120),Z6664,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3885,(R Z7359 u28 28),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4106,(R Z7430 u44 44),(R u1 Z18 1)⟩,⟨Z859,(R Z5136 u84 84),Z859,Z859⟩,⟨(R u102 Z1955 102),(R Z5978 u68 68),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u121 Z2952 121),(R Z6715 u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u102 Z291 102),Z4362,Z7609,(R u102 Z291 102)⟩,⟨Z1077,(R Z5283 u107 107),Z1077,Z1077⟩,⟨(R Z2212 u44 44),(R Z6130 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3323,(R (R Z6840 u28 28) u68 68),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4905 u84 84) u90 90),(R (R Z7799 u44 44) u99 99),(R u76 Z467 76)⟩,⟨(R u57 Z1250 57),(R Z5434 u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2512 57),Z6308,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3534,(R Z6966 u104 104),Z3534,Z3534⟩⟩,⟨⟨Z681,Z5015,Z681,Z681⟩,⟨(R u65 Z1704 65),(R Z5608 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2676,Z6482,Z2676,Z2676⟩,⟨Z3782,(R Z7166 u104 104),Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z35,(R Z4166 u84 84),(R Z7481 u104 104),Z35⟩,⟨(R Z913 u84 84),(R Z5179 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1993 7),(R (R Z6014 u44 44) u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6746 u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4390 u29 29) u93 93),(R (R Z7648 u28 28) u44 44),(R u71 Z325 71)⟩,⟨Z1108,(R Z5325 u90 90),Z1108,Z1108⟩,⟨(R Z2320 u61 61),Z6168,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3378,(R (R Z6866 u68 68) u99 99),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z522 76),Z4927,(R Z7831 u99 99),(R u76 Z522 76)⟩,⟨Z1370,(R Z5477 u107 107),Z1370,Z1370⟩,⟨Z2572,Z6350,Z2572,Z2572⟩,⟨Z3616,Z7024,Z3616,Z3616⟩⟩,⟨⟨Z704,(R Z5058 u84 84),Z704,Z704⟩,⟨(R u102 Z1755 102),Z5666,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2722,(R Z6548 u28 28),Z2722,Z2722⟩,⟨Z3825,(R (R Z7253 u28 28) u44 44),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4240,(R (R Z7526 u28 28) u104 104),(R u65 Z71 65)⟩,⟨(R Z966 u84 84),Z5210,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u57 Z2095 57),Z6044,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3046 121),(R Z6782 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4430,(R Z7715 u99 99),(R u7 Z341 7)⟩,⟨(R u7 Z1141 7),(R Z5348 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u62 (R u48 Z2364 48) 62),(R Z6214 u104 104),(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3428,Z6888,Z3428,Z3428⟩⟩,⟨⟨(R u76 Z595 76),Z4953,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5519 u29 29) u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2611 u118 118),Z6390,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3665,(R Z7077 u104 104),Z3665,Z3665⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1791,Z5774,Z1791,Z1791⟩,⟨(R u62 Z2790 62),(R (R Z6634 u99 99) u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3873,(R Z7303 u44 44),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4283 u90 90),(R Z7568 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z995 u28 28),Z5235,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z2161,Z6090,Z2161,Z2161⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6804 u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4554 u107 107),(R (R Z7752 u28 28) u99 99),(R u65 Z418 65)⟩,⟨Z1203,(R Z5391 u90 90),Z1203,Z1203⟩,⟨(R u63 Z2413 63),Z6264,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3491,Z6920,Z3491,Z3491⟩⟩,⟨⟨Z647,(R (R Z4975 u29 29) u93 93),Z647,Z647⟩,⟨Z1643,(R (R (R Z5554 u29 29) u93 93) u107 107),Z1643,Z1643⟩,⟨Z2646,(R Z6430 u104 104),Z2646,Z2646⟩,⟨Z3722,(R Z7129 u28 28),Z3722,Z3722⟩⟩,⟨⟨(R Z808 u112 112),(R (R (R (R Z5106 u29 29) u84 84) u93 93) u107 107),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R (R (R Z1866 u68 68) u99 99) u104 104),Z5858,(R (R (R Z1866 u68 68) u99 99) u104 104),(R (R (R Z1866 u68 68) u99 99) u104 104)⟩,⟨(R u120 Z2911 120),(R (R Z6676 u44 44) u104 104),(R u120 Z2911 120),(R u120 Z2911 120)⟩,⟨Z3915,(R (R Z7378 u99 99) u104 104),Z3915,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4128 u84 84) u90 90),(R (R Z7448 u28 28) u104 104),(R u65 Z22 65)⟩,⟨Z873,(R Z5152 u84 84),Z873,Z873⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R Z5986 u68 68),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u121 Z2956 121),(R Z6723 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4372 u29 29) u93 93),(R Z7616 u99 99),(R u7 Z302 7)⟩,⟨Z1083,Z5298,Z1083,Z1083⟩,⟨(R u76 Z2284 76),(R Z6142 u99 99),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3328,(R (R (R Z6844 u28 28) u44 44) u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z479 76),(R Z4911 u84 84),(R Z7809 u104 104),(R u76 Z479 76)⟩,⟨Z1296,Z5446,Z1296,Z1296⟩,⟨(R u121 Z2535 121),(R Z6322 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3551,(R Z6988 u44 44),Z3551,Z3551⟩⟩,⟨⟨Z686,(R Z5021 u107 107),Z686,Z686⟩,⟨Z1726,Z5613,Z1726,Z1726⟩,⟨Z2686,Z6492,Z2686,Z2686⟩,⟨Z3789,(R Z7183 u104 104),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4191 u90 90),(R Z7491 u28 28),(R u1 Z39 1)⟩,⟨Z919,(R Z5193 u90 90),Z919,Z919⟩,⟨(R u71 Z2018 71),(R Z6022 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6757 u68 68) u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4399 u29 29) u93 93),(R Z7682 u44 44),(R u71 Z329 71)⟩,⟨Z1116,(R (R (R (R Z5331 u29 29) u90 90) u93 93) u107 107),Z1116,Z1116⟩,⟨Z2336,Z6178,Z2336,Z2336⟩,⟨Z3385,(R (R Z6875 u68 68) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z573 76),Z4932,(R (R Z7844 u44 44) u104 104),(R u76 Z573 76)⟩,⟨Z1381,Z5486,Z1381,Z1381⟩,⟨Z2581,Z6358,Z2581,Z2581⟩,⟨Z3632,(R Z7031 u44 44),Z3632,Z3632⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z5063 u84 84),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1762,Z5682,Z1762,Z1762⟩,⟨(R Z2740 u61 61),(R (R Z6554 u28 28) u44 44),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3839,(R (R Z7273 u99 99) u104 104),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4255 u90 90),(R Z7530 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z971,Z5216,Z971,Z971⟩,⟨(R u57 Z2102 57),Z6052,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3071,(R Z6787 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z362 71),Z4445,(R Z7727 u44 44),(R u71 Z362 71)⟩,⟨(R u7 Z1148 7),(R Z5357 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 Z2384 126),Z6226,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3445,Z6893,Z3445,Z3445⟩⟩,⟨⟨Z599,Z4958,Z599,Z599⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5526 u29 29) u93 93),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2619,Z6398,Z2619,Z2619⟩,⟨Z3690,(R Z7090 u104 104),Z3690,Z3690⟩⟩,⟨⟨(R u48 Z762 48),(R (R Z5086 u84 84) u90 90),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1822,(R Z5790 u107 107),Z1822,Z1822⟩,⟨Z2837,(R Z6642 u99 99),Z2837,Z2837⟩,⟨Z3877,(R Z7338 u104 104),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4296 u90 90),(R Z7584 u44 44),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1046,Z5245,Z1046,Z1046⟩,⟨Z2171,Z6100,Z2171,Z2171⟩,⟨(R u126 Z3199 126),(R (R Z6813 u68 68) u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4582,(R Z7756 u28 28),(R u65 Z428 65)⟩,⟨Z1210,(R Z5406 u90 90),Z1210,Z1210⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z6276 u104 104),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨Z3503,(R Z6927 u104 104),Z3503,Z3503⟩⟩,⟨⟨Z652,(R Z4982 u107 107),Z652,Z652⟩,⟨(R (R Z1655 u95 95) u128 128),(R (R Z5561 u29 29) u93 93),(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩,⟨(R Z2660 u99 99),Z6440,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3739,(R Z7134 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5111 u29 29) u84 84) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,(R Z5954 u68 68),Z1871,Z1871⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),(R Z6684 u104 104),(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩,⟨Z3955,(R Z7392 u44 44),Z3955,Z3955⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4058 u90 90),Z7409,(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R Z5121 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1897,(R Z5964 u68 68),Z1897,Z1897⟩,⟨(R u57 Z2945 57),(R Z6694 u44 44),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z268,Z4318,(R (R Z7592 u28 28) u104 104),Z268⟩,⟨Z1056,Z5269,Z1056,Z1056⟩,⟨Z2186,Z6114,Z2186,Z2186⟩,⟨(R u63 (R u31 Z3231 31) 63),(R (R Z6825 u44 44) u68 68),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨Z446,Z4642,(R (R Z7763 u28 28) u44 44),Z446⟩,⟨(R u120 Z1224 120),(R (R Z5423 u29 29) u93 93),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u48 Z2469 48),Z6292,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3517,(R Z6939 u99 99),Z3517,Z3517⟩⟩,⟨⟨Z665,Z4992,Z665,Z665⟩,⟨(R u1 Z1663 1),(R (R Z5575 u29 29) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2665 u99 99),(R Z6456 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3762,(R (R Z7153 u99 99) u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4136 u29 29) u84 84) u93 93),(R Z7463 u104 104),(R u65 Z28 65)⟩,⟨Z882,(R (R Z5160 u84 84) u107 107),Z882,Z882⟩,⟨Z1977,(R Z6000 u68 68),Z1977,Z1977⟩,⟨(R u121 Z2961 121),(R Z6733 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4382 u29 29) u93 93),(R Z7627 u44 44),(R u7 Z317 7)⟩,⟨(R Z1100 u30 30),(R Z5314 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2304,(R Z6152 u104 104),Z2304,Z2304⟩,⟨Z3355,(R (R Z6858 u68 68) u104 104),Z3355,Z3355⟩⟩,⟨⟨Z509,(R Z4917 u84 84),(R (R (R Z7823 u44 44) u99 99) u104 104),Z509⟩,⟨Z1341,(R Z5464 u107 107),Z1341,Z1341⟩,⟨(R u121 Z2547 121),(R Z6334 u44 44),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3569,(R Z7009 u99 99),Z3569,Z3569⟩⟩,⟨⟨Z695,Z5030,Z695,Z695⟩,⟨(R u102 Z1743 102),(R Z5623 u107 107),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u120 Z2698 120),(R Z6516 u104 104),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3810,(R Z7217 u28 28),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4205,(R Z7508 u44 44),(R u1 Z44 1)⟩,⟨Z928,(R (R Z5199 u90 90) u107 107),Z928,Z928⟩,⟨(R u48 Z2048 48),Z6030,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u57 Z3022 57),(R Z6771 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z334,(R (R Z4406 u29 29) u93 93),(R (R Z7693 u28 28) u44 44),Z334⟩,⟨(R Z1127 u118 118),(R (R (R Z5338 u29 29) u90 90) u93 93),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2346,Z6188,Z2346,Z2346⟩,⟨Z3413,(R (R Z6880 u44 44) u68 68),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z582 76),(R Z4939 u90 90),(R Z7851 u44 44),(R u76 Z582 76)⟩,⟨Z1391,(R (R Z5509 u29 29) u93 93),Z1391,Z1391⟩,⟨Z2586,(R Z6374 u99 99),Z2586,Z2586⟩,⟨Z3647,(R Z7048 u104 104),Z3647,Z3647⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R Z5069 u84 84),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1773,(R Z5753 u107 107),Z1773,Z1773⟩,⟨Z2764,(R Z6602 u99 99),Z2764,Z2764⟩,⟨Z3860,(R Z7285 u104 104),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z157,(R Z4262 u90 90),(R Z7550 u99 99),Z157⟩,⟨Z980,(R (R Z5225 u29 29) u93 93),Z980,Z980⟩,⟨(R u121 Z2128 121),Z6070,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3107,(R Z6793 u68 68),Z3107,Z3107⟩⟩,⟨⟨(R u1 Z389 1),(R Z4478 u107 107),(R Z7745 u28 28),(R u1 Z389 1)⟩,⟨(R u71 Z1167 71),(R Z5376 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u48 Z2402 48),Z6238,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3458,Z6898,Z3458,Z3458⟩⟩,⟨⟨(R Z623 u29 29),(R (R Z4966 u29 29) u93 93),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u63 (R u31 Z1563 31) 63),(R (R Z5543 u29 29) u93 93),(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨Z2629,(R Z6409 u28 28),Z2629,Z2629⟩,⟨Z3710,(R Z7103 u44 44),Z3710,Z3710⟩⟩,⟨⟨(R Z779 u12 12),(R Z5094 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1831,(R Z5809 u107 107),Z1831,Z1831⟩,⟨(R u120 Z2852 120),(R Z6652 u99 99),(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z3882,(R Z7356 u28 28),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4068 u29 29) u93 93),Z7420,(R u1 Z15 1)⟩,⟨(R u65 Z853 65),(R (R Z5129 u84 84) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1903 102),(R Z5972 u68 68),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z2949 121),Z6704,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u102 Z288 102),Z4330,(R Z7596 u28 28),(R u102 Z288 102)⟩,⟨(R Z1074 u93 93),Z5275,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2207,Z6122,Z2207,Z2207⟩,⟨Z3319,(R (R Z6835 u44 44) u68 68),Z3319,Z3319⟩⟩,⟨⟨Z459,Z4702,(R Z7767 u28 28),Z459⟩,⟨(R u57 Z1239 57),(R (R Z5429 u29 29) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R u48 (R Z2480 u44 44) 48) u64 64),Z6300,(R (R u48 (R Z2480 u44 44) 48) u64 64),(R (R u48 (R Z2480 u44 44) 48) u64 64)⟩,⟨Z3524,(R Z6954 u104 104),Z3524,Z3524⟩⟩,⟨⟨(R Z678 u30 30),Z5000,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u65 Z1694 65),Z5588,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2670,(R Z6474 u104 104),Z2670,Z2670⟩,⟨Z3776,(R Z7158 u104 104),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4150 u84 84),(R Z7472 u99 99),(R u65 Z32 65)⟩,⟨Z909,(R Z5168 u84 84),Z909,Z909⟩,⟨(R u7 Z1987 7),(R Z6008 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2965,(R (R Z6743 u68 68) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4386 u29 29) u93 93) u107 107),Z7631,(R u71 Z321 71)⟩,⟨Z1104,(R Z5319 u90 90),Z1104,Z1104⟩,⟨(R Z2316 u61 61),Z6162,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3373,(R Z6862 u68 68),Z3373,Z3373⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4923 u29 29) u93 93),(R (R Z7828 u44 44) u99 99),(R Z518 u12 12)⟩,⟨(R u31 Z1359 31),Z5469,(R u31 Z1359 31),(R u31 Z1359 31)⟩,⟨Z2560,Z6344,Z2560,Z2560⟩,⟨Z3610,(R (R Z7018 u44 44) u99 99),Z3610,Z3610⟩⟩,⟨⟨Z701,Z5043,Z701,Z701⟩,⟨(R u102 Z1750 102),Z5639,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u120 Z2709 120),(R Z6538 u28 28),(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3821,(R Z7243 u104 104),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4218 u107 107),Z7520,(R u65 Z68 65)⟩,⟨Z943,(R Z5206 u90 90),Z943,Z943⟩,⟨(R u57 Z2089 57),Z6038,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3032 57),(R Z6779 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4415 u29 29) u93 93),(R Z7707 u104 104),(R u7 Z338 7)⟩,⟨(R u7 Z1135 7),(R Z5344 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u62 Z2354 62),(R Z6206 u99 99),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3424,Z6885,Z3424,Z3424⟩⟩,⟨⟨(R u76 Z591 76),(R Z4946 u90 90),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1427,(R (R Z5515 u29 29) u93 93),Z1427,Z1427⟩,⟨Z2602,(R Z6382 u104 104),Z2602,Z2602⟩,⟨Z3656,(R Z7064 u44 44),Z3656,Z3656⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5075 u84 84) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1788,Z5762,Z1788,Z1788⟩,⟨(R Z2770 u118 118),Z6620,(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z3864,(R Z7297 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4277 u90 90) u107 107),(R Z7562 u44 44),Z164⟩,⟨Z989,(R (R Z5230 u29 29) u93 93),Z989,Z989⟩,⟨(R Z2157 u44 44),(R Z6082 u104 104),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3120 u128 128),(R (R Z6801 u68 68) u104 104),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u1 Z404 1),Z4497,(R (R (R Z7749 u28 28) u99 99) u104 104),(R u1 Z404 1)⟩,⟨Z1187,(R (R Z5384 u90 90) u107 107),Z1187,Z1187⟩,⟨(R u48 Z2408 48),Z6252,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3472,(R Z6912 u104 104),Z3472,Z3472⟩⟩,⟨⟨Z632,(R (R Z4971 u29 29) u93 93),Z632,Z632⟩,⟨Z1606,(R (R Z5549 u29 29) u93 93),Z1606,Z1606⟩,⟨Z2635,(R Z6422 u99 99),Z2635,Z2635⟩,⟨Z3716,(R Z7121 u99 99),Z3716,Z3716⟩⟩,⟨⟨(R u76 Z795 76),(R (R (R Z5102 u29 29) u84 84) u93 93),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1842 u44 44),Z5833,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u120 Z2858 120),Z6666,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3899,(R Z7361 u28 28),Z3899,Z3899⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4114,(R Z7437 u99 99),(R u65 Z19 65)⟩,⟨Z864,(R (R Z5148 u84 84) u107 107),Z864,Z864⟩,⟨(R u102 Z1957 102),(R Z5980 u68 68),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2953 121),(R Z6716 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4369 u29 29) u93 93),(R (R Z7613 u99 99) u104 104),(R u102 Z292 102)⟩,⟨Z1079,Z5286,Z1079,Z1079⟩,⟨(R Z2213 u44 44),(R Z6132 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3324,(R (R (R Z6841 u28 28) u68 68) u99 99),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z470 76),(R Z4906 u84 84),(R Z7800 u99 99),(R u76 Z470 76)⟩,⟨(R u121 Z1276 121),Z5437,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2515 57),(R Z6310 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3545,Z6968,Z3545,Z3545⟩⟩,⟨⟨Z683,Z5016,Z683,Z683⟩,⟨Z1712,Z5609,Z1712,Z1712⟩,⟨Z2680,Z6484,Z2680,Z2680⟩,⟨Z3783,(R Z7167 u44 44),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4170 u84 84),(R Z7483 u44 44),(R u1 Z36 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5181 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),(R (R Z6016 u44 44) u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6749 u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4391 u29 29) u93 93),(R Z7649 u28 28),(R u71 Z326 71)⟩,⟨Z1110,(R (R (R Z5327 u29 29) u90 90) u93 93),Z1110,Z1110⟩,⟨Z2325,Z6172,Z2325,Z2325⟩,⟨Z3380,(R (R Z6867 u68 68) u99 99),Z3380,Z3380⟩⟩,⟨⟨(R u76 Z525 76),(R Z4928 u107 107),(R Z7837 u44 44),(R u76 Z525 76)⟩,⟨Z1375,(R Z5479 u107 107),Z1375,Z1375⟩,⟨Z2573,Z6352,Z2573,Z2573⟩,⟨Z3618,(R (R Z7027 u44 44) u104 104),Z3618,Z3618⟩⟩,⟨⟨Z705,(R (R (R Z5059 u29 29) u84 84) u93 93),Z705,Z705⟩,⟨(R u102 Z1756 102),Z5667,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2731,(R (R Z6549 u28 28) u104 104),Z2731,Z2731⟩,⟨Z3830,(R Z7254 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4246,(R (R Z7527 u28 28) u44 44),(R Z87 u68 68)⟩,⟨(R Z967 u84 84),Z5212,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u57 Z2097 57),Z6046,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3048 121),(R (R Z6783 u28 28) u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4431,(R Z7718 u104 104),(R u7 Z342 7)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R Z5353 u90 90),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R u62 Z2367 62),(R Z6216 u104 104),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3430,Z6889,Z3430,Z3430⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z4954,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R u126 Z1541 126),(R (R Z5522 u29 29) u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2612 u118 118),Z6392,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3668,(R Z7078 u44 44),Z3668,Z3668⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5080 u84 84) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1818,Z5775,Z1818,Z1818⟩,⟨(R (R Z2795 u38 38) u56 56),(R (R Z6636 u99 99) u104 104),(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,⟨Z3874,(R Z7322 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4284 u90 90),(R Z7574 u44 44),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z996 u28 28),Z5237,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z2162 u44 44),Z6092,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u62 Z3191 62),(R Z6807 u68 68),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4555 u107 107),(R (R Z7753 u28 28) u99 99),(R u65 Z421 65)⟩,⟨(R Z1205 u56 56),(R Z5392 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u63 Z2415 63),(R Z6266 u99 99),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3498,(R Z6922 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4977 u29 29) u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1644,(R (R (R Z5555 u29 29) u93 93) u107 107),Z1644,Z1644⟩,⟨Z2648,(R Z6432 u104 104),Z2648,Z2648⟩,⟨Z3733,(R (R Z7130 u28 28) u99 99),Z3733,Z3733⟩⟩,⟨⟨Z811,(R (R (R Z5107 u29 29) u84 84) u93 93),Z811,Z811⟩,⟨(R (R (R Z1867 u68 68) u99 99) u104 104),Z5898,(R (R (R Z1867 u68 68) u99 99) u104 104),(R (R (R Z1867 u68 68) u99 99) u104 104)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R Z6678 u104 104),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩,⟨Z3923,(R (R Z7379 u44 44) u99 99),Z3923,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4131 u84 84),(R (R Z7449 u28 28) u44 44),(R u65 Z23 65)⟩,⟨Z875,(R Z5153 u84 84),Z875,Z875⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z5988 u68 68),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u121 Z2957 121),(R (R Z6724 u68 68) u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4373 u29 29) u93 93),(R Z7618 u104 104),(R u7 Z305 7)⟩,⟨Z1086,Z5301,Z1086,Z1086⟩,⟨(R u76 Z2288 76),(R Z6144 u99 99),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3337,(R (R Z6845 u28 28) u68 68),Z3337,Z3337⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4912 u84 84) u107 107),(R Z7810 u104 104),(R u76 Z481 76)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5448,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 Z2538 121),(R Z6324 u99 99),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3563,(R Z6995 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z687,(R Z5023 u107 107),Z687,Z687⟩,⟨Z1732,Z5615,Z1732,Z1732⟩,⟨(R u120 Z2693 120),(R Z6506 u99 99),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3801,(R Z7195 u99 99),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4192 u90 90),(R Z7496 u104 104),(R u1 Z40 1)⟩,⟨Z921,(R (R (R Z5194 u29 29) u90 90) u93 93),Z921,Z921⟩,⟨(R u71 Z2019 71),(R Z6024 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3018,(R (R Z6759 u68 68) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4400 u29 29) u93 93),(R Z7683 u44 44),(R u71 Z330 71)⟩,⟨Z1119,(R (R (R Z5332 u29 29) u90 90) u93 93),Z1119,Z1119⟩,⟨Z2339,Z6180,Z2339,Z2339⟩,⟨Z3386,(R (R Z6876 u68 68) u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z575 76),Z4933,(R (R Z7845 u44 44) u104 104),(R u76 Z575 76)⟩,⟨Z1387,Z5494,Z1387,Z1387⟩,⟨Z2582,Z6360,Z2582,Z2582⟩,⟨Z3633,(R Z7032 u44 44),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5064 u84 84) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1767,Z5693,Z1767,Z1767⟩,⟨(R Z2741 u61 61),(R Z6558 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3840,(R (R Z7274 u44 44) u99 99),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4257 u29 29) u90 90) u93 93),(R Z7539 u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨Z973,Z5217,Z973,Z973⟩,⟨(R u121 Z2115 121),Z6054,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3092 u44 44) u64 64),(R (R Z6788 u68 68) u104 104),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4450,(R Z7728 u44 44),(R u71 Z363 71)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5358 u90 90),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6228,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3446,(R Z6894 u99 99),Z3446,Z3446⟩⟩,⟨⟨Z603,Z4960,Z603,Z603⟩,⟨(R u31 Z1558 31),(R (R Z5527 u29 29) u93 93),(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨Z2620,Z6400,Z2620,Z2620⟩,⟨Z3691,(R Z7091 u44 44),Z3691,Z3691⟩⟩,⟨⟨(R u48 Z768 48),(R (R (R Z5088 u29 29) u84 84) u93 93),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1824,(R Z5791 u107 107),Z1824,Z1824⟩,⟨(R u63 Z2839 63),(R Z6644 u99 99),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3878,(R Z7339 u44 44),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4306 u90 90),Z7586,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1047 u29 29),Z5248,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z2173,Z6104,Z2173,Z2173⟩,⟨(R u126 Z3205 126),(R (R Z6814 u44 44) u68 68),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4590 u107 107),(R (R (R Z7759 u28 28) u44 44) u104 104),(R u65 Z430 65)⟩,⟨(R u120 Z1212 120),(R (R Z5418 u29 29) u93 93),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6278 u44 44),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3505,(R Z6928 u44 44),Z3505,Z3505⟩⟩,⟨⟨Z653,Z4983,Z653,Z653⟩,⟨(R (R Z1656 u95 95) u128 128),(R (R Z5562 u29 29) u93 93),(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩,⟨Z2661,Z6446,Z2661,Z2661⟩,⟨Z3756,(R Z7145 u99 99),Z3756,Z3756⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5113 u29 29) u84 84) u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1885,(R Z5956 u68 68),Z1885,Z1885⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R Z6686 u104 104),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩,⟨Z3967,Z7398,Z3967,Z3967⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37640 ok37640)
