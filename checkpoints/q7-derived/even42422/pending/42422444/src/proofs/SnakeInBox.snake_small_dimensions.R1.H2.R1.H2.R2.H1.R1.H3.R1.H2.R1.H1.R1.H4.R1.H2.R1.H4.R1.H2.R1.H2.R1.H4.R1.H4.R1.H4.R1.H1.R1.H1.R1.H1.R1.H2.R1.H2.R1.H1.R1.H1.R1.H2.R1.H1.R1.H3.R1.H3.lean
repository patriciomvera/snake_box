import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s37863 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954848892238331932) (lf 8560199068592405823526) (lf 90117)) (node (lf 88859811120685952352403462) (lf 1035927976698888232) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14832738501) (lf 9150639008433912496192) (lf 14832738501) (lf 14832738501)) (node (lf 974947) (lf 1130511271360757822) (lf 974947) (lf 974947))) (node (node (lf 109960357789828) (lf 119852807651339) (lf 109960357789828) (lf 109960357789828)) (node (lf 1071961176731410598) (lf 954857684640104492) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 9003002018649834291348) (lf 128657893703776) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1007725) (lf 8559964864919107715080) (lf 1007725) (lf 1007725))) (node (node (lf 10134659219) (lf 1053962166686400519) (lf 10134659219) (lf 10134659219)) (node (lf 11585104749883086422042) (lf 100062269456436) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1576312102422429726) (lf 134699570216972) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3408169) (lf 675616912738271244) (lf 3408169) (lf 3408169))) (node (node (lf 15944730714125) (lf 8043618171436002656284) (lf 15944730714125) (lf 15944730714125)) (node (lf 918844288368394372) (lf 9150539923744552026166) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047258185) (lf 1130500274499485732) (lf 7047258185) (lf 7047258185)) (node (lf 3539285) (lf 6493992586751244533782) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597573) (lf 112155286634507) (lf 1071957878195994672) (lf 1597573)) (node (lf 57727649128485) (lf 1035933474257109032) (lf 57727649128485) (lf 57727649128485)) (node (lf 14966972619) (lf 1117002666804543560) (lf 14966972619) (lf 14966972619)) (node (lf 2023651) (lf 138002265882694) (lf 2023651) (lf 2023651))) (node (node (lf 95117487743109) (lf 1008906378532012043) (lf 95117487743109) (lf 95117487743109)) (node (lf 1466419) (lf 7084387488397454164012) (lf 1466419) (lf 1466419)) (node (lf 66526426865737) (lf 1130480481410842632) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162371) (lf 747672309632122888) (lf 3162371) (lf 3162371))) (node (node (lf 117108525670533) (lf 136348502524004) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115691372703) (lf 1008916274136809524) (lf 106115691372703) (lf 106115691372703)) (node (lf 17248821465) (lf 1130507970007253012) (lf 17248821465) (lf 17248821465)) (node (lf 3391797) (lf 972854491231895564) (lf 3391797) (lf 3391797))) (node (node (lf 4228112411) (lf 8634031075386093895708) (lf 4228112411) (lf 4228112411)) (node (lf 57729259986953) (lf 7527136375461634375738) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 138001058676774) (lf 1925227) (lf 1925227)) (node (lf 3506533) (lf 882787995034877974) (lf 3506533) (lf 3506533)))) (node (node (node (lf 4630585349) (lf 94567328546860) (lf 1071975470918910040) (lf 4630585349)) (node (lf 59926403964965) (lf 13690830888) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728595) (lf 1117004865827799116) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 1103512766159634536) (lf 2023543) (lf 2023543))) (node (node (lf 81605370723245044590002182) (lf 1116994971498381370) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638307581975) (lf 8043681230626878980140) (lf 34638307581975) (lf 34638307581975)) (node (lf 136903762026697) (lf 1103486371437723656) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326217) (lf 972878683709308936) (lf 3326217) (lf 3326217))) (node (node (lf 729111) (lf 16644137080) (lf 729111) (lf 729111)) (node (lf 106115624272048) (lf 123152013983796) (lf 106115624272048) (lf 106115624272048)) (node (lf 107598678076773038304280612) (lf 134702523662358) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309887) (lf 675621312663830548) (lf 3309887) (lf 3309887))) (node (node (lf 794689) (lf 128653330300956) (lf 794689) (lf 794689)) (node (lf 58829979639883) (lf 9150539925943575281722) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742821) (lf 138001863180330) (lf 7315742821) (lf 7315742821)) (node (lf 3252619) (lf 101166075953188) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1105927) (lf 1116987273641295879) (lf 1105927) (lf 1105927)) (node (lf 3288719403) (lf 1117015860944044072) (lf 3288719403) (lf 3288719403)) (node (lf 48933972254741) (lf 126458065109076) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303956185305) (lf 7231790284410349322248) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1187857) (lf 112159246549068) (lf 1187857) (lf 1187857)) (node (lf 135802505322647) (lf 119858310889516) (lf 135802505322647) (lf 135802505322647)) (node (lf 9224371956933029609626) (lf 1103463281961631756) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195163) (lf 5682263784414951669772) (lf 3195163) (lf 3195163))) (node (node (lf 87421711769747) (lf 7379472334386467536924) (lf 87421711769747) (lf 87421711769747)) (node (lf 1613893) (lf 9150422830154240180278) (lf 1613893) (lf 1613893)) (node (lf 135805726941351) (lf 101165405528090) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408201) (lf 828753600833699860) (lf 3408201) (lf 3408201))) (node (node (lf 55528894341157) (lf 105557411659816) (lf 55528894341157) (lf 55528894341157)) (node (lf 8634058124478226456714) (lf 112163071557696) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7449960495) (lf 1130525564072607792) (lf 7449960495) (lf 7449960495)) (node (lf 3539325) (lf 8781695104366632828964) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 548871) (lf 85770967482396) (lf 8781623047872106397734) (lf 548871)) (node (lf 819750800901554310) (lf 864793387331960872) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 130305886822541) (lf 8265060189303468556360) (lf 130305886822541) (lf 130305886822541)) (node (lf 1007699) (lf 1130522266477199422) (lf 1007699) (lf 1007699))) (node (node (lf 221195) (lf 6711312395) (lf 221195) (lf 221195)) (node (lf 3288703017) (lf 1035922479140732972) (lf 3288703017) (lf 3288703017)) (node (lf 16577667223) (lf 15435874404) (lf 16577667223) (lf 16577667223)) (node (lf 2056413) (lf 6125057697579801018376) (lf 2056413) (lf 2056413))) (node (node (lf 10403111059) (lf 14630871130) (lf 10403111059) (lf 10403111059)) (node (lf 137451504287898) (lf 1035930175722176564) (lf 137451504287898) (lf 137451504287898)) (node (lf 15101321423) (lf 1103509461450686476) (lf 15101321423) (lf 15101321423)) (node (lf 3195179) (lf 693631311247785996) (lf 3195179) (lf 3195179))) (node (node (lf 121506572230797) (lf 8043645193033766928412) (lf 121506572230797) (lf 121506572230797)) (node (lf 56630151028807) (lf 8486511180285328752694) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731139051561) (lf 1103489671851704356) (lf 57731139051561) (lf 57731139051561)) (node (lf 3440987) (lf 747680004334469142) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597575) (lf 9060515880) (lf 8560262124484747264048) (lf 1597575)) (node (lf 10920940888539839889416) (lf 918844280247222312) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 15101190349) (lf 9150639012831959007304) (lf 15101190349) (lf 15101190349)) (node (lf 2056403) (lf 134705744511046) (lf 2056403) (lf 2056403))) (node (node (lf 95118293049477) (lf 1035927979182309430) (lf 95118293049477) (lf 95118293049477)) (node (lf 12550856883) (lf 8633913990591875072044) (lf 12550856883) (lf 12550856883)) (node (lf 6510288969) (lf 1103464381204840456) (lf 6510288969) (lf 6510288969)) (node (lf 3227907) (lf 855758700152176648) (lf 3227907) (lf 3227907))) (node (node (lf 116558232961156) (lf 1138788) (lf 116558232961156) (lf 116558232961156)) (node (lf 864796144299327662) (lf 112156897542196) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 7181475939) (lf 1130514567077117972) (lf 7181475939) (lf 7181475939)) (node (lf 3522869) (lf 972878683977744396) (lf 3522869) (lf 3522869))) (node (node (lf 6375858207) (lf 9150566931048665137180) (lf 6375858207) (lf 6375858207)) (node (lf 14564270277) (lf 8633941019886220738618) (lf 14564270277) (lf 14564270277)) (node (lf 109412288176133265261609034) (lf 1130514568285077542) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3359083) (lf 999881586957139990) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4630683653) (lf 900814492534374444) (lf 7969903274725300846660) (lf 4630683653)) (node (lf 11068532859376786292748) (lf 1053958868151468072) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6107586579) (lf 126457528238156) (lf 6107586579) (lf 6107586579)) (node (lf 16712130791) (lf 5682227753418909384712) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433745) (lf 900825487650652224) (lf 1433745) (lf 1433745)) (node (lf 11437512780695877238806) (lf 8265060173910305767468) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909905947) (lf 134699301781512) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293453) (lf 882780298453483528) (lf 3293453) (lf 3293453))) (node (node (lf 5972860937) (lf 864776894657396764) (lf 5972860937) (lf 5972860937)) (node (lf 140750441873584) (lf 126450683117620) (lf 140750441873584) (lf 140750441873584)) (node (lf 1892455) (lf 1130511268676403222) (lf 1892455) (lf 1892455)) (node (lf 3473729) (lf 6125012668180596998164) (lf 3473729) (lf 3473729))) (node (node (lf 2885984291) (lf 837764092583575592) (lf 2885984291) (lf 2885984291)) (node (lf 99740291233317385855918090) (lf 119859250413626) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 893005) (lf 138003608223786) (lf 893005) (lf 893005)) (node (lf 3449251) (lf 792723699068698660) (lf 3449251) (lf 3449251)))) (node (node (node (lf 581639) (lf 11543085067) (lf 581639) (lf 581639)) (node (lf 3154468903) (lf 136347495727144) (lf 3154468903) (lf 3154468903)) (node (lf 12544308434414017740820) (lf 8634085152666482901082) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9445854497302812360920) (lf 8559955857719852957704) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 139273) (lf 13690830859) (lf 139273) (lf 139273)) (node (lf 9076653868811560468630) (lf 123156845821996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853205) (lf 1130488178260787212) (lf 14832853205) (lf 14832853205)) (node (lf 3440925) (lf 6493920523659648335884) (lf 3440925) (lf 3440925))) (node (node (lf 120407060603027) (lf 9150359765465805717532) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042054213) (lf 105565330604086) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108013067185963174) (lf 137999044624410) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3244363) (lf 882806691967041556) (lf 3244363) (lf 3244363))) (node (node (lf 11544076450) (lf 123151745187880) (lf 11544076450) (lf 11544076450)) (node (lf 42336231399437) (lf 8634058116775067467840) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407344877742) (lf 138001461477438) (lf 131407344877742) (lf 131407344877742)) (node (lf 774704907143184412) (lf 8560081975002093977638) (lf 774704907143184412) (lf 774704907143184412))))) (node (node (node (node (lf 286739) (lf 1053928083772227612) (lf 12348604458) (lf 286739)) (node (lf 8486322024707295297670) (lf 1053944574500093992) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989323) (lf 8634031099575349706824) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 1130534361105285182) (lf 679987) (lf 679987))) (node (node (lf 1269899) (lf 1105972) (lf 1269899) (lf 1269899)) (node (lf 91880723694654925561987088) (lf 6863008545114027376684) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1108007568621060246) (lf 128658296356966) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 2007277) (lf 7010501413119470108680) (lf 2007277) (lf 2007277))) (node (node (lf 14161240211) (lf 1117015861950873696) (lf 14161240211) (lf 14161240211)) (node (lf 96111964126363120197550110) (lf 918839882200645684) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1008928926708908190) (lf 1103472078591655956) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440941) (lf 7453178237092054122508) (lf 3440941) (lf 3440941))) (node (node (lf 990878240020267148) (lf 9150449837458353291292) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027736546106405347334) (lf 1053942375477182518) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 66527500509225) (lf 1103500666968145956) (lf 66527500509225) (lf 66527500509225)) (node (lf 3318163) (lf 792716001010860054) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 128649974317067) (lf 1044942878038360132) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 1117002666804314152) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15101173905) (lf 8486457149184428113996) (lf 15101173905) (lf 15101173905)) (node (lf 1728691) (lf 1130525565817438282) (lf 1728691) (lf 1728691))) (node (node (lf 6346382602072256233604) (lf 12214919222) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550824083) (lf 7822284272944942678060) (lf 12550824083) (lf 12550824083)) (node (lf 15101272277) (lf 1130493675550572552) (lf 15101272277) (lf 15101272277)) (node (lf 3350935) (lf 7010555456314998652936) (lf 3350935) (lf 3350935))) (node (node (lf 10256632915856606773254) (lf 15435874315) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 860289795624386718) (lf 1008922871206674484) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15504007331) (lf 1130534358286712852) (lf 15504007331) (lf 15504007331)) (node (lf 3359035) (lf 5682272796012252938260) (lf 3359035) (lf 3359035))) (node (node (lf 12819095703) (lf 9150593952646429409308) (lf 12819095703) (lf 12819095703)) (node (lf 128106595131529) (lf 8486403096093294919738) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407411962059) (lf 1103509463195516966) (lf 131407411962059) (lf 131407411962059)) (node (lf 3285391) (lf 828753601236353050) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074084997) (lf 981879282806915079) (lf 999917870841004102) (lf 11074084997)) (node (lf 130304007577741) (lf 119853479051304) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916691) (lf 119860995244116) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 5534689829625983565832) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695883) (lf 1008916276754251848) (lf 1695883) (lf 1695883)) (node (lf 105015777091735) (lf 9150503889449974857772) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765696388194831515674) (lf 1103500665089097736) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244303) (lf 909801896486158344) (lf 3244303) (lf 3244303))) (node (node (lf 50029725442067) (lf 1008892084880736284) (lf 50029725442067) (lf 50029725442067)) (node (lf 5033746499) (lf 1053968763756265524) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 1130525562327777302) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227973) (lf 7969687075554907602964) (lf 3227973) (lf 3227973))) (node (node (lf 15235063971) (lf 981879282806915112) (lf 15235063971) (lf 15235063971)) (node (lf 120410282221763) (lf 12483067962) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315497005) (lf 101166881923120) (lf 7315497005) (lf 7315497005)) (node (lf 3187075) (lf 8781442902787499622436) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 102263909990452) (lf 1122313) (lf 1122313)) (node (lf 7449468967) (lf 1117021358502264872) (lf 7449468967) (lf 7449468967)) (node (lf 121510599237829) (lf 8634112174264247173210) (lf 121510599237829) (lf 121510599237829)) (node (lf 9445854496202495295672) (lf 675614713715015688) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 11879456909) (lf 1117009264881107028) (lf 11879456909) (lf 11879456909)) (node (lf 136352328261814) (lf 126455380754476) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305037) (lf 134699569987596) (lf 15101305037) (lf 15101305037)) (node (lf 3293473) (lf 666609715362562060) (lf 3293473) (lf 3293473))) (node (node (lf 6862900449933387776138) (lf 1053928081825628188) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 117111478853827) (lf 918834386253217846) (lf 117111478853827) (lf 117111478853827)) (node (lf 7047274597) (lf 1130531060154433562) (lf 7047274597) (lf 7047274597)) (node (lf 3457357) (lf 7969849205141493235732) (lf 3457357) (lf 3457357))) (node (node (lf 11544076420) (lf 426024) (lf 11544076420) (lf 11544076420)) (node (lf 1495254455082844172) (lf 8634085138372831739968) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 1076488969238724782) (lf 138002266783818) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 819740903148535836) (lf 909828290939273254) (lf 819740903148535836) (lf 819740903148535836))))) (node (node (node (node (lf 1106053) (lf 94560953106443) (lf 855785096081817648) (lf 1106053)) (node (lf 26940786663433) (lf 954868679756480552) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449862223) (lf 119860189937736) (lf 7449862223) (lf 7449862223)) (node (lf 2007267) (lf 1130522266879852612) (lf 2007267) (lf 2007267))) (node (node (lf 80999653353768227677749252) (lf 918834388602028086) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105564995961004) (lf 819749696892747820) (lf 105564995961004) (lf 105564995961004)) (node (lf 1777753) (lf 16443179131) (lf 1777753) (lf 1777753)) (node (lf 17249018081) (lf 8781388844198808289288) (lf 17249018081) (lf 17249018081))) (node (node (lf 5704491029) (lf 126452897726564) (lf 5704491029) (lf 5704491029)) (node (lf 106115691405495) (lf 1116998268757737524) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101321437) (lf 137998641741844) (lf 15101321437) (lf 15101321437)) (node (lf 3178801) (lf 7969732107153134878732) (lf 3178801) (lf 3178801))) (node (node (lf 253975) (lf 918820092602056732) (lf 253975) (lf 253975)) (node (lf 57729259987013) (lf 126456051843126) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638249672) (lf 1130534359360454692) (lf 15638249672) (lf 15638249672)) (node (lf 3375461) (lf 101165136658454) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1089541) (lf 1105960) (lf 130854232637510) (lf 1089541)) (node (lf 1417261) (lf 1008918473160097832) (lf 1417261) (lf 1417261)) (node (lf 113263389507728) (lf 8486511192379956658252) (lf 113263389507728) (lf 113263389507728)) (node (lf 958549) (lf 1103512765085892696) (lf 958549) (lf 958549))) (node (node (lf 253969) (lf 981886982677020730) (lf 253969) (lf 253969)) (node (lf 11363716796102272647188) (lf 8486367059599694495788) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 16711950553) (lf 1103478674856214536) (lf 16711950553) (lf 16711950553)) (node (lf 3178761) (lf 855785093397463048) (lf 3178761) (lf 3178761))) (node (node (lf 188437) (lf 15704342535) (lf 188437) (lf 188437)) (node (lf 106115691389105) (lf 1117009263874179124) (lf 106115691389105) (lf 106115691389105)) (node (lf 59930430971973) (lf 1103473178237517846) (lf 59930430971973) (lf 59930430971973)) (node (lf 3506491) (lf 6493929535256949604372) (lf 3506491) (lf 3506491))) (node (node (lf 532509) (lf 1116978477548732444) (lf 532509) (lf 532509)) (node (lf 128107668906121) (lf 9150503897146556252218) (lf 128107668906121) (lf 128107668906121)) (node (lf 1126029664987136202) (lf 138000520839210) (lf 1126029664987136202) (lf 1126029664987136202)) (node (lf 3482023) (lf 7969741127546529169444) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221601413) (lf 94567060504620) (lf 13221601413) (lf 13221601413)) (node (lf 129754184654988) (lf 14630469672) (lf 129754184654988) (lf 129754184654988)) (node (lf 14698569923) (lf 1035944469373681748) (lf 14698569923) (lf 14698569923)) (node (lf 1693419988264583272) (lf 666607514460258312) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1433759) (lf 13422878792) (lf 1433759) (lf 1433759)) (node (lf 105015642841255) (lf 9150539918246993887276) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245001371) (lf 1130531058946473992) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211543) (lf 7969903241739952013320) (lf 3211543) (lf 3211543))) (node (node (lf 85231410240267290920763402) (lf 1116978477548240924) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235326147) (lf 16643981364) (lf 15235326147) (lf 15235326147)) (node (lf 135805726957799) (lf 1130493676758532122) (lf 135805726957799) (lf 135805726957799)) (node (lf 3227975) (lf 828752501322055700) (lf 3227975) (lf 3227975))) (node (node (lf 1351717) (lf 1053936877918584872) (lf 1351717) (lf 1351717)) (node (lf 129207314800843) (lf 136351925076026) (lf 129207314800843) (lf 129207314800843)) (node (lf 130307833036972) (lf 134701986136112) (lf 130307833036972) (lf 130307833036972)) (node (lf 3416479) (lf 972878685588357156) (lf 3416479) (lf 3416479)))) (node (node (node (lf 79791760605864921497911300) (lf 112155286732811) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040468655) (lf 837764092583641132) (lf 16040468655) (lf 16040468655)) (node (lf 9003002018649834406084) (lf 136354072559706) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1007675) (lf 675614715594063880) (lf 1007675) (lf 1007675))) (node (node (lf 1450129) (lf 14227767307) (lf 1450129) (lf 1450129)) (node (lf 1531963) (lf 837769590141796404) (lf 1531963) (lf 1531963)) (node (lf 14832738461) (lf 134702523580428) (lf 14832738461) (lf 14832738461)) (node (lf 3227943) (lf 8559955859918876213260) (lf 3227943) (lf 3227943))) (node (node (lf 8043618172539877081226) (lf 100066027552796) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 117111478853765) (lf 8265096208204882935862) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274569) (lf 134701180600356) (lf 7047274569) (lf 7047274569)) (node (lf 3391829) (lf 8560262109091584475156) (lf 3391829) (lf 3391829))) (node (node (lf 88858040197222780681601030) (lf 954863182198259752) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758980237) (lf 1116998268758032448) (lf 13758980237) (lf 13758980237)) (node (lf 1657385143260479536) (lf 134705745166440) (lf 1657385143260479536) (lf 1657385143260479536)) (node (lf 900805692213133323) (lf 1071957877524906022) (lf 900805692213133323) (lf 900805692213133323)))))) (node (node (node (node (node (lf 155653) (lf 981870486713761803) (lf 8781559997477323096102) (lf 155653)) (node (lf 100617059360931) (lf 1053942375476805672) (lf 100617059360931) (lf 100617059360931)) (node (lf 15906480325) (lf 128655746220096) (lf 15906480325) (lf 15906480325)) (node (lf 974931) (lf 138001460543550) (lf 974931) (lf 974931))) (node (node (lf 109960827576454) (lf 123154362794036) (lf 109960827576454) (lf 109960827576454)) (node (lf 1450033) (lf 981879282806980652) (lf 1450033) (lf 1450033)) (node (lf 14967054547) (lf 136354475212896) (lf 14967054547) (lf 14967054547)) (node (lf 208915397509228) (lf 6051225685288554807304) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 10403094675) (lf 1053962168901124186) (lf 10403094675) (lf 10403094675)) (node (lf 105015911276699) (lf 12214255668) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101321435) (lf 137998105100300) (lf 15101321435) (lf 15101321435)) (node (lf 3457321) (lf 6493929530858903093260) (lf 3457321) (lf 3457321))) (node (node (lf 1946329101) (lf 8633913981795782049820) (lf 1946329101) (lf 1946329101)) (node (lf 954873085387358340) (lf 116560447045686) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7047258153) (lf 134702523777060) (lf 7047258153) (lf 7047258153)) (node (lf 3178841) (lf 828752501456273430) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1138823) (lf 116553870016519) (lf 7969876242132420296752) (lf 1138823)) (node (lf 57727112224777) (lf 1053947873035026472) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040714443) (lf 13422592072) (lf 16040714443) (lf 16040714443)) (node (lf 2023635) (lf 134704670638150) (lf 2023635) (lf 2023635))) (node (node (lf 95118293082253) (lf 1008906381418037302) (lf 95118293082253) (lf 95118293082253)) (node (lf 3691421747) (lf 7379535393577343860780) (lf 3691421747) (lf 3691421747)) (node (lf 5973385289) (lf 1103463281693196296) (lf 5973385289) (lf 5973385289)) (node (lf 3187075) (lf 7969741112153366380552) (lf 3187075) (lf 3187075))) (node (node (lf 85771907383428) (lf 136348770959460) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015911309487) (lf 1053952271081603124) (lf 105015911309487) (lf 105015911309487)) (node (lf 1153045214564942040) (lf 882786899080019988) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3424565) (lf 828759097855049740) (lf 3424565) (lf 3424565))) (node (node (lf 6375596059) (lf 9150539909450900865052) (lf 6375596059) (lf 6375596059)) (node (lf 48933166948361) (lf 7822284280641524072506) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030211084331) (lf 1130507971215212582) (lf 61030211084331) (lf 61030211084331)) (node (lf 3539301) (lf 7969876227838769135638) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1409392645) (lf 819749699241558060) (lf 1071984267011932264) (lf 1409392645)) (node (lf 26941055082509) (lf 981901273039798312) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 13691027532) (lf 6107603027) (lf 6107603027)) (node (lf 8121147495) (lf 1130534363923857512) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187979) (lf 12483354682) (lf 1187979) (lf 1187979)) (node (lf 65425170161703) (lf 8265042159511796252716) (lf 65425170161703) (lf 65425170161703)) (node (lf 136904298930377) (lf 1130507969201946632) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178765) (lf 1044936277747367944) (lf 3178765) (lf 3178765))) (node (node (lf 5972877321) (lf 774704900767809564) (lf 5972877321) (lf 5972877321)) (node (lf 1153027620231119024) (lf 1053965465221333044) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 107598678058756990325784612) (lf 101165137092630) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3350935) (lf 7969669061156398088212) (lf 3350935) (lf 3350935))) (node (node (lf 10625756967207314882576) (lf 136349911810076) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 58829979607107) (lf 116560715481146) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315742797) (lf 16844898346) (lf 7315742797) (lf 7315742797)) (node (lf 3375481) (lf 972867685371428900) (lf 3375481) (lf 3375481)))) (node (node (node (lf 73735) (lf 1116987274648551468) (lf 73735) (lf 73735)) (node (lf 3288719399) (lf 15033172008) (lf 3288719399) (lf 3288719399)) (node (lf 12544308436063486623812) (lf 9150639019429028773972) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 141303956185273) (lf 666607516339306504) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1140957193) (lf 112159514984524) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925158) (lf 1008900881242652716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224362949183415074970) (lf 666609718919331852) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244315) (lf 6051198665889813790732) (lf 3244315) (lf 3244315))) (node (node (lf 102815008792731) (lf 8043555121041219354652) (lf 102815008792731) (lf 102815008792731)) (node (lf 55530505150531) (lf 102266795671606) (lf 55530505150531) (lf 55530505150531)) (node (lf 1108016365787996386) (lf 138001058578458) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3490121) (lf 7010510426915794632724) (lf 3490121) (lf 3490121))) (node (node (lf 55528894275589) (lf 112155286732840) (lf 55528894275589) (lf 55528894275589)) (node (lf 8634058123378647646346) (lf 8634031095177303195712) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407411994831) (lf 1103509463866605616) (lf 131407411994831) (lf 131407411994831)) (node (lf 3383707) (lf 101166210170918) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 155659) (lf 85771235917852) (lf 8781695105466144456742) (lf 155659)) (node (lf 1035923583015338118) (lf 918836583665713192) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854107422429315212) (lf 9150503904843137646664) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1007667) (lf 1130525565012131902) (lf 1007667) (lf 1007667))) (node (node (lf 352267) (lf 126452897726516) (lf 352267) (lf 352267)) (node (lf 4362477613) (lf 1053936877918650412) (lf 4362477613) (lf 4362477613)) (node (lf 14967005335) (lf 1117021358502264932) (lf 14967005335) (lf 14967005335)) (node (lf 2105589) (lf 738665108498317320) (lf 2105589) (lf 2105589))) (node (node (lf 12013723795) (lf 123154631262304) (lf 12013723795) (lf 12013723795)) (node (lf 1126004372998078618) (lf 1053944574500094004) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101321375) (lf 1130534357749841932) (lf 15101321375) (lf 15101321375)) (node (lf 3244331) (lf 828747003226963980) (lf 3244331) (lf 3244331))) (node (node (lf 86321998758028) (lf 864776897073512476) (lf 86321998758028) (lf 86321998758028)) (node (lf 12027628456416746422278) (lf 8634085132875273601078) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 8121032777) (lf 1130511269615927332) (lf 8121032777) (lf 8121032777)) (node (lf 3473755) (lf 6494001593950499291158) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1204363) (lf 9328951336) (lf 104465953243198) (lf 1204363)) (node (lf 10920940892388331913224) (lf 954873077803057192) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 15101190345) (lf 128656283091016) (lf 15101190345) (lf 15101190345)) (node (lf 2056371) (lf 138004279394374) (lf 2056371) (lf 2056371))) (node (node (lf 112710479093893) (lf 1053942377691824182) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282388643) (lf 9150422824656682041388) (lf 12282388643) (lf 12282388643)) (node (lf 8120967257) (lf 1130485978969063432) (lf 8120967257) (lf 8120967257)) (node (lf 3252619) (lf 74771488653320) (lf 3252619) (lf 3252619))) (node (node (lf 954848892909928580) (lf 1053968765970890854) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 864796144299327646) (lf 1035940071326974004) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7181492323) (lf 972858891627593748) (lf 7181492323) (lf 7181492323)) (node (lf 3359031) (lf 1044936278015803404) (lf 3359031) (lf 3359031))) (node (node (lf 10671579287) (lf 1008892085149630492) (lf 10671579287) (lf 10671579287)) (node (lf 15638012101) (lf 9150449853951027707962) (lf 15638012101) (lf 15638012101)) (node (lf 109412288176133265261609002) (lf 1103500667102363686) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3391851) (lf 1044917583901933590) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4630814725) (lf 900814492802809900) (lf 8191327254005001420868) (lf 4630814725)) (node (lf 11068532857727317475340) (lf 1117009263874179112) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1745107) (lf 9150639015030982262860) (lf 1745107) (lf 1745107)) (node (lf 2040055) (lf 7010393326728413020168) (lf 2040055) (lf 2040055))) (node (node (lf 1695889) (lf 12885426187) (lf 1695889) (lf 1695889)) (node (lf 101717107957927) (lf 918828888695078956) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909840411) (lf 137997836664840) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326221) (lf 7453367386077380771848) (lf 3326221) (lf 3326221))) (node (node (lf 729097) (lf 918820090991149084) (lf 729097) (lf 729097)) (node (lf 1597507) (lf 128649974808628) (lf 1597507) (lf 1597507)) (node (lf 61029942616135) (lf 137998776188950) (lf 61029942616135) (lf 61029942616135)) (node (lf 3522881) (lf 828747003763834900) (lf 3522881) (lf 3522881))) (node (node (lf 2886000675) (lf 864785690750451752) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385788735498) (lf 123157785346106) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 892973) (lf 134705744511018) (lf 892973) (lf 892973)) (node (lf 3473785) (lf 7453277329477995986980) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1122439) (lf 100064618266676) (lf 1122439) (lf 1122439)) (node (lf 4228243499) (lf 819240) (lf 4228243499) (lf 4228243499)) (node (lf 12544308436063486509076) (lf 1053962166686482522) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 9445854497302812360888) (lf 5682272789415183171592) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3288473609) (lf 981901273039798283) (lf 3288473609) (lf 3288473609)) (node (lf 136902151184567) (lf 1053936877919043628) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832853197) (lf 1103472078054785036) (lf 14832853197) (lf 14832853197)) (node (lf 3490077) (lf 828743704692031500) (lf 3490077) (lf 3490077))) (node (node (lf 120409073885339) (lf 94568469331996) (lf 120409073885339) (lf 120409073885339)) (node (lf 55531042086981) (lf 8633977046484216512566) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108016365787996326) (lf 1130514567479771162) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3260747) (lf 101165002440724) (lf 3260747) (lf 3260747))) (node (node (lf 94569074278532) (lf 6711312424) (lf 94569074278532) (lf 94569074278532)) (node (lf 1495254455082893380) (lf 119859653066816) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 1076488969238724782) (lf 134703329247300) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 85770967089180) (lf 855785095410728998) (lf 85770967089180) (lf 85770967089180))))) (node (node (node (node (lf 548883) (lf 1116978478555529244) (lf 118759604551722) (lf 548883)) (node (lf 26940786663461) (lf 1116994970222805032) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449731147) (lf 9150539933640156676168) (lf 7449731147) (lf 7449731147)) (node (lf 111830139851395718072385586) (lf 134703328313412) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1663115) (lf 425995) (lf 1663115) (lf 1663115)) (node (lf 106114751783085) (lf 7527091331768779194412) (lf 106114751783085) (lf 106114751783085)) (node (lf 135254427451542) (lf 136354877866086) (lf 135254427451542) (lf 135254427451542)) (node (lf 2007261) (lf 738665110377365512) (lf 2007261) (lf 2007261))) (node (node (lf 7748434236364146507923) (lf 1117015860944044043) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11732417495893935505438) (lf 105559827677236) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1843297) (lf 1130493676355878932) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 7969687071156861091852) (lf 3457325) (lf 3457325))) (node (node (lf 120956816359564) (lf 105563585773596) (lf 120956816359564) (lf 120956816359564)) (node (lf 12027736546106338197510) (lf 1116992771199893558) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136904835915977) (lf 1130525563267301412) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408225) (lf 828759098526138390) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597587) (lf 128652189450280) (lf 111063023042630) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 13422362664) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15101141137) (lf 9150539935839179931724) (lf 15101141137) (lf 15101141137)) (node (lf 9224480056518695862450) (lf 1103509465611436106) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7526974222789667537028) (lf 864793387331960839) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 837769598262853778) (lf 8043645201829859950636) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14564368585) (lf 1103473177297993736) (lf 14564368585) (lf 14564368585)) (node (lf 3449251) (lf 792708305905909768) (lf 3449251) (lf 3449251))) (node (node (lf 12282159251) (lf 15436177510) (lf 12282159251) (lf 12282159251)) (node (lf 1581121) (lf 116554944118836) (lf 1581121) (lf 1581121)) (node (lf 15772442819) (lf 1130488178931875862) (lf 15772442819) (lf 15772442819)) (node (lf 3391803) (lf 6051207677487115059220) (lf 3391803) (lf 3391803))) (node (node (lf 14966579351) (lf 123155772080156) (lf 14966579351) (lf 14966579351)) (node (lf 15638143177) (lf 109963645616186) (lf 15638143177) (lf 15638143177)) (node (lf 9224444023324234498250) (lf 1130531060959739942) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3408241) (lf 972878684917268506) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13221568645) (lf 981879286095626284) (lf 8781695125257353756746) (lf 13221568645)) (node (lf 130303739076749) (lf 1035947767908483112) (lf 130303739076749) (lf 130303739076749)) (node (lf 1794259) (lf 1008922871475208276) (lf 1794259) (lf 1794259)) (node (lf 2023607) (lf 5682263782215928414216) (lf 2023607) (lf 2023607))) (node (node (lf 1302663) (lf 1035937874786959432) (lf 1302663) (lf 1302663)) (node (lf 135802505339063) (lf 8265096202707324796972) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610379350219) (lf 1130522262853320712) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260687) (lf 972852292208869384) (lf 3260687) (lf 3260687))) (node (node (lf 50031738724379) (lf 85768618180636) (lf 50031738724379) (lf 50031738724379)) (node (lf 5570617411) (lf 15435874356) (lf 5570617411) (lf 5570617411)) (node (lf 108203214782563847118798886) (lf 1103509462121775126) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342661) (lf 6125057704176870785044) (lf 3342661) (lf 3342661))) (node (node (lf 12013854883) (lf 1008900880973791272) (lf 12013854883) (lf 12013854883)) (node (lf 129206375243971) (lf 8634112156672061128762) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906726093) (lf 138001058758704) (lf 15906726093) (lf 15906726093)) (node (lf 3219847) (lf 882806693040783396) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40134925950981) (lf 105562444922932) (lf 40134925950981) (lf 40134925950981)) (node (lf 7449600047) (lf 15704342568) (lf 7449600047) (lf 7449600047)) (node (lf 121510599237781) (lf 126458467762266) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056315) (lf 6493929528659879837704) (lf 2056315) (lf 2056315))) (node (node (lf 1187981) (lf 1117009265149542484) (lf 1187981) (lf 1187981)) (node (lf 16644513974) (lf 9150638997438796218412) (lf 16644513974) (lf 16644513974)) (node (lf 15101304989) (lf 137998104870924) (lf 15101304989) (lf 15101304989)) (node (lf 3195173) (lf 7453151215494289850380) (lf 3195173) (lf 3195173))) (node (node (lf 8043492070650799079562) (lf 1116978477548339228) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 117111747289283) (lf 8486421108292781178934) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500755045) (lf 1130534358689366042) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490125) (lf 7969876226739257507860) (lf 3490125) (lf 3490125))) (node (node (lf 30239724216359) (lf 837769590141796392) (lf 30239724216359) (lf 30239724216359)) (node (lf 13758980293) (lf 123158187999296) (lf 13758980293) (lf 13758980293)) (node (lf 7449944113) (lf 134704671424600) (lf 7449944113) (lf 7449944113)) (node (lf 819740903416971292) (lf 972878685722574886) (lf 819740903416971292) (lf 819740903416971292))))) (node (node (node (node (lf 1138821) (lf 94567328481320) (lf 101166881488944) (lf 1138821)) (node (lf 57727649128487) (lf 981890277923356712) (lf 57727649128487) (lf 57727649128487)) (node (lf 1695947) (lf 1008916274405441608) (lf 1695947) (lf 1695947)) (node (lf 2007251) (lf 1130525565414785092) (lf 2007251) (lf 2007251))) (node (node (lf 81000833945388945089052676) (lf 954863185621057590) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318457409680) (lf 8633895976193365557292) (lf 97318457409680) (lf 97318457409680)) (node (lf 53332287332425) (lf 138002266234954) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249018049) (lf 747672307753074696) (lf 17249018049) (lf 17249018049))) (node (node (lf 5704687637) (lf 126453166162020) (lf 5704687637) (lf 5704687637)) (node (lf 106115691405487) (lf 12885426228) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101321433) (lf 1130500273425743892) (lf 15101321433) (lf 15101321433)) (node (lf 3211569) (lf 828753600296828940) (lf 3211569) (lf 3211569))) (node (node (lf 516127) (lf 9150503880653881835548) (lf 516127) (lf 516127)) (node (lf 40136939708425) (lf 128655075131446) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355080093896) (lf 137999849701414) (lf 136355080093896) (lf 136355080093896)) (node (lf 3391845) (lf 972878684648833046) (lf 3391845) (lf 3391845)))) (node (node (node (lf 872488965) (lf 327691) (lf 1044946176573243466) (lf 872488965)) (node (lf 26941055131685) (lf 112156897542184) (lf 26941055131685) (lf 26941055131685)) (node (lf 123159128408208) (lf 123158993305676) (lf 123159128408208) (lf 123159128408208)) (node (lf 958517) (lf 1130534362850115672) (lf 958517) (lf 958517))) (node (node (lf 253959) (lf 1008908580441292858) (lf 253959) (lf 253959)) (node (lf 1387172460461588500) (lf 9150449846254446313516) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 16711885001) (lf 1130500272620437512) (lf 16711885001) (lf 16711885001)) (node (lf 3211529) (lf 882806691161735176) (lf 3211529) (lf 3211529))) (node (node (lf 1543675913) (lf 15704342539) (lf 1543675913) (lf 1543675913)) (node (lf 141300197744825) (lf 14227767348) (lf 141300197744825) (lf 141300197744825)) (node (lf 57731139018789) (lf 1130494776001740822) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522875) (lf 828744804740546580) (lf 3522875) (lf 3522875))) (node (node (lf 794653) (lf 10469802012) (lf 794653) (lf 794653)) (node (lf 1044953874296242312) (lf 112162668904506) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1126030764498763978) (lf 12349038634) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3359091) (lf 8560036937906308562980) (lf 3359091) (lf 3359091)))) (node (node (node (lf 11074183301) (lf 94564711235595) (lf 11074183301) (lf 11074183301)) (node (lf 129753983254668) (lf 123152013983784) (lf 129753983254668) (lf 129753983254668)) (node (lf 14698569875) (lf 1053958868151599188) (lf 14698569875) (lf 14698569875)) (node (lf 1693419988264583256) (lf 6493920521460625080328) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1695903) (lf 13422911560) (lf 1695903) (lf 1695903)) (node (lf 105015642841239) (lf 116559775957036) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410684874907) (lf 1103512759717183496) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227927) (lf 8560262102494514708488) (lf 3227927) (lf 3227927))) (node (node (lf 85232590831888008332066826) (lf 10469310492) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161633475) (lf 837769592960401462) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777063) (lf 1130494776270176282) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260743) (lf 7010501419716539875348) (lf 3260743) (lf 3260743))) (node (node (lf 29140078370853) (lf 1116987273641295912) (lf 29140078370853) (lf 29140078370853)) (node (lf 129207314768067) (lf 8633977051981774651456) (lf 129207314768067) (lf 129207314768067)) (node (lf 1957999) (lf 138000521019440) (lf 1957999) (lf 1957999)) (node (lf 3441021) (lf 1044936279626416164) (lf 3441021) (lf 3441021)))) (node (node (node (lf 79174032212100) (lf 116557292929076) (lf 79174032212100) (lf 79174032212100)) (node (lf 12819226791) (lf 864785690750517292) (lf 12819226791) (lf 12819226791)) (node (lf 9003002018649834406036) (lf 1035951066443448416) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056427) (lf 7453160220494521352200) (lf 2056427) (lf 2056427))) (node (node (lf 1204243) (lf 1008926169741606923) (lf 1204243) (lf 1204243)) (node (lf 34638576050203) (lf 918834384642424884) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826911) (lf 1130507969470382092) (lf 1826911) (lf 1826911)) (node (lf 3260711) (lf 8781316788803793485836) (lf 3260711) (lf 3260711))) (node (node (lf 1286173) (lf 7379535384781250838556) (lf 1286173) (lf 1286173)) (node (lf 117111747289221) (lf 954863183272247350) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274537) (lf 137999715483684) (lf 7047274537) (lf 7047274537)) (node (lf 3424597) (lf 828747003898052630) (lf 3424597) (lf 3424597))) (node (node (lf 88859811084653856798556166) (lf 981884780365135912) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121509793849541) (lf 12885721152) (lf 121509793849541) (lf 121509793849541)) (node (lf 202317522337840) (lf 127555697860712) (lf 202317522337840) (lf 202317522337840)) (node (lf 918820090991050763) (lf 7969876236634862157862) (lf 918820090991050763) (lf 918820090991050763)))))) (node (node (node (node (node (lf 286725) (lf 981870490002604060) (lf 8191327237512327004198) (lf 286725)) (node (lf 127005338427555) (lf 1116992771199516712) (lf 127005338427555) (lf 127005338427555)) (node (lf 13758931085) (lf 136352327729216) (lf 13758931085) (lf 13758931085)) (node (lf 974899) (lf 1130514569895690302) (lf 974899) (lf 974899))) (node (node (lf 1138699) (lf 123154631229492) (lf 1138699) (lf 1138699)) (node (lf 3288719401) (lf 1008900880973856812) (lf 3288719401) (lf 3288719401)) (node (lf 14564352151) (lf 1053968763756265572) (lf 14564352151) (lf 14564352151)) (node (lf 2105595) (lf 828747002958528520) (lf 2105595) (lf 2105595))) (node (node (lf 12013707411) (lf 1117012563684425818) (lf 12013707411) (lf 12013707411)) (node (lf 137451705688242) (lf 918836583665713204) (lf 137451705688242) (lf 137451705688242)) (node (lf 123710025195727) (lf 1130514566540247052) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522857) (lf 6051225687487578062860) (lf 3522857) (lf 3522857))) (node (node (lf 1279038238836817932) (lf 102265050841116) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 954875284410613892) (lf 119858981978166) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 66527500738633) (lf 138001058660388) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359067) (lf 7969732112650693017622) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1204359) (lf 116557292929064) (lf 999895880608301104) (lf 1204359)) (node (lf 57727649128457) (lf 1116998268757737512) (lf 57727649128457) (lf 57727649128457)) (node (lf 16040845519) (lf 9150620998433449492552) (lf 16040845519) (lf 16040845519)) (node (lf 2023603) (lf 138003205521478) (lf 2023603) (lf 2023603))) (node (node (lf 112710479126669) (lf 100064618643510) (lf 112710479126669) (lf 112710479126669)) (node (lf 3959857203) (lf 8043618180232095678508) (lf 3959857203) (lf 3959857203)) (node (lf 8120901717) (lf 666607519896076296) (lf 8120901717) (lf 8120901717)) (node (lf 3195139) (lf 8560036922513145774088) (lf 3195139) (lf 3195139))) (node (node (lf 954848892909928580) (lf 1106020) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015911309471) (lf 13422362676) (lf 105015911309471) (lf 105015911309471)) (node (lf 1859683) (lf 1130511268542185492) (lf 1859683) (lf 1859683)) (node (lf 3473717) (lf 7969786150348663422988) (lf 3473717) (lf 3473717))) (node (node (lf 4228112407) (lf 116558702215196) (lf 4228112407) (lf 4228112407)) (node (lf 57729259970569) (lf 8043645209526441345082) (lf 57729259970569) (lf 57729259970569)) (node (lf 61030076801067) (lf 1130511269750145062) (lf 61030076801067) (lf 61030076801067)) (node (lf 3359079) (lf 8560172038198548529174) (lf 3359079) (lf 3359079)))) (node (node (node (lf 2483134469) (lf 819749699509993516) (lf 8781695118660283990078) (lf 2483134469)) (node (lf 59926403915789) (lf 116554944118824) (lf 59926403915789) (lf 59926403915789)) (node (lf 5704933395) (lf 8634112166567665778764) (lf 5704933395) (lf 5704933395)) (node (lf 8121147447) (lf 5460866824533992112136) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187975) (lf 12482723851) (lf 1187975) (lf 1187975)) (node (lf 11437512784544503578662) (lf 8633977040986658373676) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1117015867454554312) (lf 1103489669972656136) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3195149) (lf 1071957875511640072) (lf 3195149) (lf 3195149))) (node (node (lf 172041) (lf 85765396955164) (lf 172041) (lf 172041)) (node (lf 140750441922744) (lf 1117015860944044084) (lf 140750441922744) (lf 140750441922744)) (node (lf 107598678076771388835266596) (lf 138001058545686) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408193) (lf 8559964871516177481748) (lf 3408193) (lf 3408193))) (node (node (lf 1335331) (lf 94561490010152) (lf 1335331) (lf 1335331)) (node (lf 99739700883462732043010058) (lf 8486484160886587736122) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742765) (lf 138002265882666) (lf 7315742765) (lf 7315742765)) (node (lf 3408249) (lf 828759099465662500) (lf 3408249) (lf 3408249)))) (node (node (node (lf 188423) (lf 1116987274916986924) (lf 188423) (lf 188423)) (node (lf 4228259887) (lf 126450683117608) (lf 4228259887) (lf 4228259887)) (node (lf 12544308436063486623764) (lf 128657088397396) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 141303956054201) (lf 7969660047360073564168) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 139277) (lf 1053954470104891403) (lf 139277) (lf 139277)) (node (lf 9076653869361651925142) (lf 8634085127377715462188) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956382669815962) (lf 1130484879725854732) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277083) (lf 6124985642184786214924) (lf 3277083) (lf 3277083))) (node (node (lf 120407194837147) (lf 774704904525938716) (lf 120407194837147) (lf 120407194837147)) (node (lf 46734412161093) (lf 7379562420672666271798) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870068535266394278) (lf 1130507970409906202) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162443) (lf 747678906701889556) (lf 3162443) (lf 3162443))) (node (node (lf 88255274378863047984037892) (lf 116553870114856) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8634058124478159274122) (lf 9150539929242110165056) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411994799) (lf 1130534360165761072) (lf 131407411994799) (lf 131407411994799)) (node (lf 774704906874748956) (lf 828759099599880230) (lf 774704906874748956) (lf 774704906874748956))))) (node (node (node (node (lf 286731) (lf 1035913685531148316) (lf 101166881308714) (lf 286731)) (node (lf 1035927981061849222) (lf 954865381221548072) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695823) (lf 112163608428616) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 1103509464806129726) (lf 811091) (lf 811091))) (node (node (lf 614411) (lf 136348502523956) (lf 614411) (lf 614411)) (node (lf 3288702993) (lf 1116987273641361452) (lf 3288702993) (lf 3288702993)) (node (lf 135254830153938) (lf 15704342628) (lf 135254830153938) (lf 135254830153938)) (node (lf 2105581) (lf 6493992579054663139336) (lf 2105581) (lf 2105581))) (node (node (lf 14161207443) (lf 1053965467167572064) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 1116994970222805044) (lf 1564735) (lf 1564735)) (node (lf 14967070927) (lf 1130485979774369812) (lf 14967070927) (lf 14967070927)) (node (lf 3260715) (lf 7231817308207136849932) (lf 3260715) (lf 3260715))) (node (node (lf 120956816408724) (lf 8486367050803601473564) (lf 120956816408724) (lf 120956816408724)) (node (lf 98531217785703672605851654) (lf 123157516910646) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121032745) (lf 134701180829732) (lf 8121032745) (lf 8121032745)) (node (lf 3539291) (lf 828753600967917590) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1335435) (lf 126452897726504) (lf 972881985465417790) (lf 1335435)) (node (lf 58827831877675) (lf 109957874253864) (lf 58827831877675) (lf 58827831877675)) (node (lf 15101173961) (lf 136352864600136) (lf 15101173961) (lf 15101173961)) (node (lf 1859795) (lf 138004682096710) (lf 1859795) (lf 1859795))) (node (node (lf 112711552835717) (lf 1116992772206690358) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388627) (lf 102266124582956) (lf 12282388627) (lf 12282388627)) (node (lf 8120901705) (lf 1130488177992351752) (lf 8120901705) (lf 8120901705)) (node (lf 3285391) (lf 972852292208640008) (lf 3285391) (lf 3285391))) (node (node (lf 116558702747780) (lf 1117019160754192486) (lf 116558702747780) (lf 116558702747780)) (node (lf 864796144299262110) (lf 1117004865827602484) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15772475619) (lf 1103509461987557396) (lf 15772475619) (lf 15772475619)) (node (lf 3408183) (lf 7969876222341210996748) (lf 3408183) (lf 3408183))) (node (node (lf 12819095707) (lf 8486511165991677591580) (lf 12819095707) (lf 12819095707)) (node (lf 13490495625) (lf 105565599039546) (lf 13490495625) (lf 13490495625)) (node (lf 109412288167125515646877738) (lf 1130522264866586662) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3441003) (lf 8191327228716233981974) (lf 3441003) (lf 3441003)))) (node (node (node (lf 9463472261) (lf 918828887084204043) (lf 1044946171204288582) (lf 9463472261)) (node (lf 97318390243469) (lf 14227767336) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698586323) (lf 128656551526476) (lf 14698586323) (lf 14698586323)) (node (lf 16712130743) (lf 630578719320277000) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302667) (lf 954873081225707592) (lf 1302667) (lf 1302667)) (node (lf 101717107957911) (lf 8486421102795223040044) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765696389844703002698) (lf 1103492968507588616) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3162383) (lf 7969876220142187741192) (lf 3162383) (lf 3162383))) (node (node (lf 1269787) (lf 954848888546983964) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 136347495727156) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616103) (lf 1130514567211335702) (lf 61029942616103) (lf 61029942616103)) (node (lf 3547567) (lf 7231817312605183361044) (lf 3547567) (lf 3547567))) (node (node (lf 11208532131) (lf 918828887084204072) (lf 11208532131) (lf 11208532131)) (node (lf 120410416455883) (lf 1053944574500438074) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315693645) (lf 138004682096682) (lf 7315693645) (lf 7315693645)) (node (lf 3506553) (lf 7969786163542802956324) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1237127) (lf 100064886702132) (lf 1237127) (lf 1237127)) (node (lf 7449468971) (lf 1117019159478976552) (lf 7449468971) (lf 7449468971)) (node (lf 119311307530389) (lf 1117012562409193562) (lf 119311307530389) (lf 119311307530389)) (node (lf 9445854497302812229816) (lf 6051207670890045292552) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 401425) (lf 1008922874092453972) (lf 401425) (lf 401425)) (node (lf 12886417590) (lf 1116987273641754668) (lf 12886417590) (lf 12886417590)) (node (lf 14832853149) (lf 1130493675819008012) (lf 14832853149) (lf 14832853149)) (node (lf 3178785) (lf 7010429357724455305228) (lf 3178785) (lf 3178785))) (node (node (lf 120409073901723) (lf 819740897712701468) (lf 120409073901723) (lf 120409073901723)) (node (lf 97926090784102505085681668) (lf 109963377180726) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1108016365720846502) (lf 1130522264061280282) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3375437) (lf 909828289731313684) (lf 3375437) (lf 3375437))) (node (node (lf 11074289796) (lf 128649974415400) (lf 11074289796) (lf 11074289796)) (node (lf 1495237412451287052) (lf 1008911876358930496) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407344681134) (lf 16443179078) (lf 131407344681134) (lf 131407344681134)) (node (lf 85765396856843) (lf 882806693175001126) (lf 85765396856843) (lf 85765396856843))))) (node (node (node (node (lf 548899) (lf 1116978478823964700) (lf 127555697705002) (lf 548899)) (node (lf 22542605918217) (lf 12482723880) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989319) (lf 116561655005256) (lf 6375989319) (lf 6375989319)) (node (lf 2023669) (lf 138001863196740) (lf 2023669) (lf 2023669))) (node (node (lf 1155085) (lf 1138740) (lf 1155085) (lf 1155085)) (node (lf 106114751766673) (lf 7822239236948668891180) (lf 106114751766673) (lf 106114751766673)) (node (lf 135254830153878) (lf 136355146301546) (lf 135254830153878) (lf 135254830153878)) (node (lf 1941725) (lf 7969732104954111623176) (lf 1941725) (lf 1941725))) (node (node (lf 1220629) (lf 15033491552) (lf 1220629) (lf 1220629)) (node (lf 11732417495893667069982) (lf 1035933474257109044) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6510338137) (lf 1103473178103300116) (lf 6510338137) (lf 6510338137)) (node (lf 3506477) (lf 6493992581253686394892) (lf 3506477) (lf 3506477))) (node (node (lf 1302559) (lf 8043681221830785957916) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 12214632502) (lf 1646665) (lf 1646665)) (node (lf 136355080093896) (lf 1103509463061299236) (lf 136355080093896) (lf 136355080093896)) (node (lf 3440993) (lf 7969786155846221561878) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1597603) (lf 136348502523944) (lf 118759604551750) (lf 1597603)) (node (lf 90068884532266470469812234) (lf 954875276826345512) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 123159128408264) (lf 116561923440716) (lf 123159128408264) (lf 123159128408264)) (node (lf 991349) (lf 1130534361910591562) (lf 991349) (lf 991349))) (node (node (lf 7527046280383705464964) (lf 954865384644313146) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1387172460461703204) (lf 8265006130714777223212) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 16711885013) (lf 1130494775062216712) (lf 16711885013) (lf 16711885013)) (node (lf 3482023) (lf 7969786148149640167432) (lf 3482023) (lf 3482023))) (node (node (lf 12282224791) (lf 1117021359509012586) (lf 12282224791) (lf 12282224791)) (node (lf 4362592305) (lf 1035944469373550644) (lf 4362592305) (lf 4362592305)) (node (lf 15772442787) (lf 1103472078725873686) (lf 15772442787) (lf 15772442787)) (node (lf 3440955) (lf 6124994653782087483412) (lf 3440955) (lf 3440955))) (node (node (lf 14966841503) (lf 1035913683048103964) (lf 14966841503) (lf 14966841503)) (node (lf 14564270217) (lf 918836585276473402) (lf 14564270217) (lf 14564270217)) (node (lf 1126030764565946594) (lf 1130534359494672422) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3441009) (lf 6494001601647080685604) (lf 3441009) (lf 3441009)))) (node (node (node (lf 10000375941) (lf 1008900883591462956) (lf 10000375941) (lf 10000375941)) (node (lf 96768634421388) (lf 1053962166686400552) (lf 96768634421388) (lf 96768634421388)) (node (lf 1728707) (lf 9150593983432754987092) (lf 1728707) (lf 1728707)) (node (lf 2039929) (lf 6051198663690790535176) (lf 2039929) (lf 2039929))) (node (node (lf 1433735) (lf 1053952273028038728) (lf 1433735) (lf 1433735)) (node (lf 101717107859607) (lf 954857685714108460) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610379350171) (lf 1130525561388253192) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293455) (lf 999873890375745544) (lf 3293455) (lf 3293455))) (node (node (lf 50031738740763) (lf 1035913683047612444) (lf 50031738740763) (lf 50031738740763)) (node (lf 13624713411) (lf 1117021358502264884) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777123) (lf 1130531059885998102) (lf 131407277777123) (lf 131407277777123)) (node (lf 3162439) (lf 738671705568083988) (lf 3162439) (lf 3162439))) (node (node (lf 15235080355) (lf 94564711235624) (lf 15235080355) (lf 15235080355)) (node (lf 129207314784459) (lf 126456320278586) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906726061) (lf 1130507971886301232) (lf 15906726061) (lf 15906726061)) (node (lf 3375485) (lf 101166076182564) (lf 3375485) (lf 3375485)))) (node (node (node (lf 2751602697) (lf 109960223064116) (lf 2751602697) (lf 2751602697)) (node (lf 11879702695) (lf 16643981352) (lf 11879702695) (lf 11879702695)) (node (lf 119311307415701) (lf 9150639022727563657306) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007723) (lf 828744803935240200) (lf 1007723) (lf 1007723))) (node (node (lf 11879456905) (lf 14227767303) (lf 11879456905) (lf 11879456905)) (node (lf 136352328261814) (lf 128654404042796) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832804045) (lf 1103478675124649996) (lf 14832804045) (lf 14832804045)) (node (lf 3162407) (lf 7969660049559096819724) (lf 3162407) (lf 3162407))) (node (node (lf 8043618172539944263818) (lf 10469408796) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 117111747322053) (lf 8633995060882726027318) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731273498665) (lf 1103473179177041956) (lf 57731273498665) (lf 57731273498665)) (node (lf 3539277) (lf 8191237155624174780436) (lf 3539277) (lf 3539277))) (node (node (lf 56628540153895) (lf 864791188308672552) (lf 56628540153895) (lf 56628540153895)) (node (lf 14832738507) (lf 1035933474257403968) (lf 14832738507) (lf 14832738507)) (node (lf 7315726385) (lf 118759604838488) (lf 7315726385) (lf 7315726385)) (node (lf 837755301658050588) (lf 999900283486847014) (lf 837755301658050588) (lf 837755301658050588))))) (node (node (node (node (lf 1204357) (lf 9060122664) (lf 972878686393663536) (lf 1204357)) (node (lf 57727112241161) (lf 1008911876090232872) (lf 57727112241161) (lf 57727112241161)) (node (lf 1827023) (lf 9150593976835685220424) (lf 1827023) (lf 1827023)) (node (lf 2007219) (lf 1103509465208782916) (lf 2007219) (lf 2007219))) (node (node (lf 81000834017446539126980612) (lf 954863185889493046) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105564995960976) (lf 9150404810258172526636) (lf 105564995960976) (lf 105564995960976)) (node (lf 66526963769429) (lf 134705744666728) (lf 66526963769429) (lf 66526963769429)) (node (lf 17248821441) (lf 6494001586253917896712) (lf 17248821441) (lf 17248821441))) (node (node (lf 46732801187861) (lf 128649974808587) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115691405471) (lf 954873077803057204) (lf 106115691405471) (lf 106115691405471)) (node (lf 17248821471) (lf 134702523645972) (lf 17248821471) (lf 17248821471)) (node (lf 3309873) (lf 101164465340428) (lf 3309873) (lf 3309873))) (node (node (lf 778271) (lf 112160655638556) (lf 778271) (lf 778271)) (node (lf 57730333745223) (lf 136351656640566) (lf 57730333745223) (lf 57730333745223)) (node (lf 136355080093896) (lf 1130500274633703462) (lf 136355080093896) (lf 136355080093896)) (node (lf 3424613) (lf 1044936278686892054) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1409359877) (lf 1138728) (lf 1071967774337515594) (lf 1409359877)) (node (lf 26941055131661) (lf 1035940071326973992) (lf 26941055131661) (lf 26941055131661)) (node (lf 123159128375440) (lf 1035940071327170636) (lf 123159128375440) (lf 123159128375440)) (node (lf 2040053) (lf 1103509466953613406) (lf 2040053) (lf 2040053))) (node (node (lf 385055) (lf 102263910334522) (lf 385055) (lf 385055)) (node (lf 1499191) (lf 105564659515436) (lf 1499191) (lf 1499191)) (node (lf 123709622493385) (lf 134702523547656) (lf 123709622493385) (lf 123709622493385)) (node (lf 3227913) (lf 101164197134344) (lf 3227913) (lf 3227913))) (node (node (lf 5972877333) (lf 16644104312) (lf 5972877333) (lf 5972877333)) (node (lf 141300197744817) (lf 1053962166686400564) (lf 141300197744817) (lf 141300197744817)) (node (lf 59930162274341) (lf 137998775959574) (lf 59930162274341) (lf 59930162274341)) (node (lf 3244351) (lf 7010438369321756573716) (lf 3244351) (lf 3244351))) (node (node (lf 6510092317) (lf 8634112140179386712092) (lf 6510092317) (lf 6510092317)) (node (lf 1663051) (lf 8265096210403906191418) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 16845832234) (lf 1941613) (lf 1941613)) (node (lf 3391859) (lf 8781397866791225835556) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13221666949) (lf 1053936877918584843) (lf 13221666949) (lf 13221666949)) (node (lf 1062946280693858444) (lf 1035951066443415592) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1744981) (lf 1117009263874310228) (lf 1744981) (lf 1744981)) (node (lf 1693419988130267224) (lf 828743704423596040) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1695919) (lf 954875276826345483) (lf 1695919) (lf 1695919)) (node (lf 100617327796375) (lf 8486484153190006341676) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 1130534357481406472) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277079) (lf 8781695088973470040072) (lf 3277079) (lf 3277079))) (node (node (lf 85232590957989897477251082) (lf 774704901304713244) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15235375299) (lf 8486340043499488362550) (lf 15235375299) (lf 15235375299)) (node (lf 135805324288167) (lf 137999044395034) (lf 135805324288167) (lf 135805324288167)) (node (lf 3293511) (lf 7969732111551181389844) (lf 3293511) (lf 3293511))) (node (node (lf 55528357437477) (lf 11543085096) (lf 55528357437477) (lf 55528357437477)) (node (lf 8043708269824413548682) (lf 109964048269376) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449960551) (lf 1130514568956166192) (lf 7449960551) (lf 7449960551)) (node (lf 3473789) (lf 7969876235535350530084) (lf 3473789) (lf 3473789)))) (node (node (node (lf 900799099506311300) (lf 116553870114827) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040452263) (lf 900814488306352172) (lf 16040452263) (lf 16040452263)) (node (lf 9002984002601856041108) (lf 1117015860944076896) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056411) (lf 7969669054559328321544) (lf 2056411) (lf 2056411))) (node (node (lf 1812127763) (lf 1008926172627337306) (lf 1812127763) (lf 1812127763)) (node (lf 11585104751532957909034) (lf 954863182198259764) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690034767) (lf 882782501033508876) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309863) (lf 6051207673089068548108) (lf 3309863) (lf 3309863))) (node (node (lf 1946378261) (lf 7527109337371195686940) (lf 1946378261) (lf 1946378261)) (node (lf 954875284611965122) (lf 8486457137089800208438) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 66527500754985) (lf 1103478676735262756) (lf 66527500754985) (lf 66527500754985)) (node (lf 3473749) (lf 6125057705276382412822) (lf 3473749) (lf 3473749))) (node (node (lf 88859811120682653817520134) (lf 1008906378532012072) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 112713566560397) (lf 8634112159970596012096) (lf 112713566560397) (lf 112713566560397)) (node (lf 202317388120112) (lf 138004280049768) (lf 202317388120112) (lf 202317388120112)) (node (lf 954848891969896476) (lf 909818389160575014) (lf 954848891969896476) (lf 954848891969896476)))))) (node (node (node (node (node (lf 548869) (lf 1008892084880637963) (lf 8560262118987189125158) (lf 548869)) (node (lf 127005875298467) (lf 12214255656) (lf 127005875298467) (lf 127005875298467)) (node (lf 15906480269) (lf 7822338331533634011208) (lf 15906480269) (lf 15906480269)) (node (lf 1007715) (lf 1103500668712976446) (lf 1007715) (lf 1007715))) (node (node (lf 106507) (lf 9060515892) (lf 106507) (lf 106507)) (node (lf 35737416605737) (lf 94564711301164) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967054487) (lf 1117019159478976612) (lf 14967054487) (lf 14967054487)) (node (lf 2056429) (lf 693629114103578632) (lf 2056429) (lf 2056429))) (node (node (lf 14161191059) (lf 14630469643) (lf 14161191059) (lf 14161191059)) (node (lf 137451705688218) (lf 981886979388424244) (lf 137451705688218) (lf 137451705688218)) (node (lf 123710025195679) (lf 1130525561656688652) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162411) (lf 6125012663782550487052) (lf 3162411) (lf 3162411))) (node (node (lf 86322065875085) (lf 7379562406379015110684) (lf 86322065875085) (lf 86322065875085)) (node (lf 954875284611965060) (lf 1008906378800791606) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 66527500738601) (lf 1130507971080994852) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391835) (lf 8560027923010472411158) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1335431) (lf 116553870016523) (lf 8191327243009885143088) (lf 1335431)) (node (lf 10920940892388331929636) (lf 12885426216) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 13893214409) (lf 126457259802696) (lf 13893214409) (lf 13893214409)) (node (lf 2056419) (lf 138003608223814) (lf 2056419) (lf 2056419))) (node (node (lf 112711552868493) (lf 100064887078966) (lf 112711552868493) (lf 112711552868493)) (node (lf 3959873587) (lf 837764095402262572) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769417) (lf 1130484879457419272) (lf 66526963769417) (lf 66526963769417)) (node (lf 3219847) (lf 8781397851398063046664) (lf 3219847) (lf 3219847))) (node (node (lf 116558702747794) (lf 819211) (lf 116558702747794) (lf 116558702747794)) (node (lf 7084410014100092207262) (lf 954875276826345524) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6913040483) (lf 137998641971220) (lf 6913040483) (lf 6913040483)) (node (lf 3506485) (lf 101164465569804) (lf 3506485) (lf 3506485))) (node (node (lf 6375596055) (lf 8634058096983858167836) (lf 6375596055) (lf 6375596055)) (node (lf 12101532535098123517960) (lf 8486367067296275890234) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 61030076604459) (lf 137999849930790) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457383) (lf 972859988790263830) (lf 3457383) (lf 3457383)))) (node (node (node (lf 4630618117) (lf 837764098019508268) (lf 999906875724578884) (lf 4630618117)) (node (lf 11068532859376786292772) (lf 1035944469373550632) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6107586627) (lf 9150621000632472748108) (lf 6107586627) (lf 6107586627)) (node (lf 7986798647) (lf 5534653800828964536328) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302673) (lf 12483387450) (lf 1302673) (lf 1302673)) (node (lf 11437512784544503578646) (lf 109962706092076) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1794139) (lf 1130511267736879112) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 855758700689211400) (lf 3244301) (lf 3244301))) (node (node (lf 729109) (lf 819740897712603164) (lf 729109) (lf 729109)) (node (lf 140750441922736) (lf 15033172020) (lf 140750441922736) (lf 140750441922736)) (node (lf 107598678076773038304034852) (lf 1130507970141470742) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3440961) (lf 6051225691885624573972) (lf 3440961) (lf 3440961))) (node (node (lf 2617548835) (lf 819749693805658152) (lf 2617548835) (lf 2617548835)) (node (lf 99740291179273090748661770) (lf 8634058113476532584506) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 893029) (lf 138003205521450) (lf 893029) (lf 893029)) (node (lf 3424633) (lf 7010555471708161441828) (lf 3424633) (lf 3424633)))) (node (node (node (lf 319495) (lf 11543830572) (lf 319495) (lf 319495)) (node (lf 7449485359) (lf 128649974808616) (lf 7449485359) (lf 7449485359)) (node (lf 102762974708232082422267924) (lf 136353669906516) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 136904835801273) (lf 8191020976244990836744) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3288473613) (lf 1117004867103031372) (lf 3288473613) (lf 3288473613)) (node (lf 9076626847213796245654) (lf 9150593961442522431532) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305051) (lf 1130485979237498892) (lf 15101305051) (lf 15101305051)) (node (lf 3293467) (lf 666609713483513868) (lf 3293467) (lf 3293467))) (node (node (lf 102814874558611) (lf 8633850931400998748188) (lf 102814874558611) (lf 102814874558611)) (node (lf 55530505183301) (lf 7527136373262611120182) (lf 55530505183301) (lf 55530505183301)) (node (lf 1071984270166999206) (lf 1130511268944838682) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3195211) (lf 7969741118750436147220) (lf 3195211) (lf 3195211))) (node (node (lf 94569074278532) (lf 119852807651368) (lf 94569074278532) (lf 94569074278532)) (node (lf 1679437) (lf 116561118134336) (lf 1679437) (lf 1679437)) (node (lf 131407344877774) (lf 134702926594110) (lf 131407344877774) (lf 131407344877774)) (node (lf 774704900767711243) (lf 7969786164642314584102) (lf 774704900767711243) (lf 774704900767711243))))) (node (node (node (node (lf 548875) (lf 1053928081825431559) (lf 972874282441244714) (lf 548875)) (node (lf 1035927981531652230) (lf 102261292744744) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5302214727) (lf 954873078876897352) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 1130531062570352702) (lf 811059) (lf 811059))) (node (node (lf 1155211) (lf 136348770959412) (lf 1155211) (lf 1155211)) (node (lf 4362477609) (lf 11543150636) (lf 4362477609) (lf 4362477609)) (node (lf 122060287918230) (lf 16643981412) (lf 122060287918230) (lf 122060287918230)) (node (lf 2105565) (lf 828752500516749320) (lf 2105565) (lf 2105565))) (node (node (lf 12013756563) (lf 1053965467436007520) (lf 12013756563) (lf 12013756563)) (node (lf 35738356244535) (lf 12482723892) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967070879) (lf 1130488178797658132) (lf 14967070879) (lf 14967070879)) (node (lf 3309867) (lf 693631313126834188) (lf 3309867) (lf 3309867))) (node (node (lf 120956816408716) (lf 8633941003393546321948) (lf 120956816408716) (lf 120956816408716)) (node (lf 12027736542807803314182) (lf 1035927976699265078) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047028777) (lf 1130514568150859812) (lf 7047028777) (lf 7047028777)) (node (lf 3277151) (lf 7969741119849947774998) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597579) (lf 126453166161960) (lf 972885284000301124) (lf 1597579)) (node (lf 32438747488291) (lf 1035937872303685672) (lf 32438747488291) (lf 32438747488291)) (node (lf 13758963857) (lf 8265096220299510841420) (lf 13758963857) (lf 13758963857)) (node (lf 1859763) (lf 1130522267282505802) (lf 1859763) (lf 1859763))) (node (node (lf 112711552966797) (lf 1116992772475125814) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550824099) (lf 7527136367765052981292) (lf 12550824099) (lf 12550824099)) (node (lf 12691900407449987481672) (lf 1103472077786349576) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3318163) (lf 828759097586614280) (lf 3318163) (lf 3318163))) (node (node (lf 1237015) (lf 15436144742) (lf 1237015) (lf 1237015)) (node (lf 864796144030826654) (lf 13690830900) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504007363) (lf 1130531059751780372) (lf 15504007363) (lf 15504007363)) (node (lf 3473719) (lf 8191327223218675843084) (lf 3473719) (lf 3473719))) (node (node (lf 14966579355) (lf 8634085118581622439964) (lf 14966579355) (lf 14966579355)) (node (lf 119310502109321) (lf 8043681238323460374586) (lf 119310502109321) (lf 119310502109321)) (node (lf 131407546245347) (lf 1130525563401519142) (lf 131407546245347) (lf 131407546245347)) (node (lf 3457387) (lf 6493992588950267789338) (lf 3457387) (lf 3457387)))) (node (node (node (lf 10000343173) (lf 954857688331354156) (lf 1071967769371164742) (lf 10000343173)) (node (lf 130304007577765) (lf 1008926169741606952) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916739) (lf 136353133035596) (lf 14295916739) (lf 14295916739)) (node (lf 2023655) (lf 7969624018563054534664) (lf 2023655) (lf 2023655))) (node (node (lf 1433739) (lf 981894675969933323) (lf 1433739) (lf 1433739)) (node (lf 105015777091751) (lf 8633995055385167888428) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765696389844703002650) (lf 1130514566271811592) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3211535) (lf 8560172030501967134728) (lf 3211535) (lf 3211535))) (node (node (lf 32437539397651) (lf 981870486713860124) (lf 32437539397651) (lf 32437539397651)) (node (lf 5033730115) (lf 819252) (lf 5033730115) (lf 5033730115)) (node (lf 57731273252903) (lf 1130522263792844822) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178821) (lf 693635711173345300) (lf 3178821) (lf 3178821))) (node (node (lf 12013838499) (lf 954857684640038952) (lf 12013838499) (lf 12013838499)) (node (lf 129206509478091) (lf 1116994970223149114) (lf 129206509478091) (lf 129206509478091)) (node (lf 7315693613) (lf 134702523875376) (lf 7315693613) (lf 7315693613)) (node (lf 3539321) (lf 8560081973902582349860) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1368199) (lf 102263641554996) (lf 1368199) (lf 1368199)) (node (lf 4228243495) (lf 15435874344) (lf 4228243495) (lf 4228243495)) (node (lf 117112149942421) (lf 14630551642) (lf 117112149942421) (lf 117112149942421)) (node (lf 9187586568371679461560) (lf 6124994647185017716744) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 9731940489) (lf 1035944471588290644) (lf 9731940489) (lf 9731940489)) (node (lf 136352328261814) (lf 11543543852) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305045) (lf 1130494775330652172) (lf 15101305045) (lf 15101305045)) (node (lf 3277089) (lf 7231790286609372577804) (lf 3277089) (lf 3277089))) (node (node (lf 120409073868947) (lf 85768618278940) (lf 120409073868947) (lf 120409073868947)) (node (lf 97926681079912863791333380) (lf 7822338321638029361206) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 1130525562596212762) (lf 1908841) (lf 1908841)) (node (lf 3440973) (lf 1044936278552674324) (lf 3440973) (lf 3440973))) (node (node (lf 94569074278532) (lf 136347495333928) (lf 94569074278532) (lf 94569074278532)) (node (lf 1495254455082893324) (lf 8486511185782886891584) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 131407076245678) (lf 16845832262) (lf 131407076245678) (lf 131407076245678)) (node (lf 85771235524636) (lf 101166210400294) (lf 85771235524636) (lf 85771235524636))))) (node (node (node (node (lf 77978150488493595035746308) (lf 10469212171) (lf 972885277557686314) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 918839882200645672) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449731143) (lf 8634058121173113978952) (lf 7449731143) (lf 7449731143)) (node (lf 2056437) (lf 1103500669115629636) (lf 2056437) (lf 2056437))) (node (node (lf 42334217805837) (lf 837769595577647158) (lf 42334217805837) (lf 42334217805837)) (node (lf 864788446912544912) (lf 8264961094718503436332) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 135254830104726) (lf 137999045009434) (lf 135254830104726) (lf 135254830104726)) (node (lf 1153058959936815324) (lf 8560027915313891016712) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 3557007381) (lf 15033524320) (lf 3557007381) (lf 3557007381)) (node (lf 11732412989545260630046) (lf 1053947873035026484) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 193520556818520) (lf 1130494775867523092) (lf 193520556818520) (lf 193520556818520)) (node (lf 3522861) (lf 828752500785184780) (lf 3522861) (lf 3522861))) (node (node (lf 253979) (lf 109961632350236) (lf 253979) (lf 253979)) (node (lf 48933166964805) (lf 8634112154473037873206) (lf 48933166964805) (lf 48933166964805)) (node (lf 16644907238) (lf 1044925281758674980) (lf 16644907238) (lf 16644907238)) (node (lf 3514795) (lf 882806692101259286) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 136348770959400) (lf 127555697705030) (lf 7158066364012550996100)) (node (lf 90068884532267569981440010) (lf 981896874993221672) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1008919579920498832) (lf 1008918473428697164) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 958565) (lf 1103509466550960216) (lf 958565) (lf 958565))) (node (node (lf 7527046286980976582794) (lf 981886979388424203) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1387172460461703188) (lf 864785693166534700) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15101272265) (lf 137997836435464) (lf 15101272265) (lf 15101272265)) (node (lf 3514795) (lf 8560081958509419560968) (lf 3514795) (lf 3514795))) (node (node (lf 819742003734659206) (lf 1117021359777448042) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 175926223028272) (lf 1053958868151468084) (lf 175926223028272) (lf 175926223028272)) (node (lf 1053968771877191842) (lf 1130493676490096662) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3473723) (lf 675621310784782356) (lf 3473723) (lf 3473723))) (node (node (lf 999903581552459926) (lf 1053928081826021404) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15638012041) (lf 8486421110491804434490) (lf 15638012041) (lf 15638012041)) (node (lf 1126030764565946570) (lf 134701985955882) (lf 1126030764565946570) (lf 1126030764565946570)) (node (lf 3457393) (lf 828753601907441700) (lf 3457393) (lf 3457393)))) (node (node (node (lf 11074117765) (lf 1008900883859898412) (lf 11074117765) (lf 11074117765)) (node (lf 129754184655012) (lf 1117012562409111592) (lf 129754184655012) (lf 129754184655012)) (node (lf 1728659) (lf 123159530176596) (lf 1728659) (lf 1728659)) (node (lf 13872496543863466164312) (lf 6124985639985762959368) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1695879) (lf 1117002668079775816) (lf 1695879) (lf 1695879)) (node (lf 135802102669463) (lf 8634031084182186917932) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245066907) (lf 1103509461182251016) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326223) (lf 1071931485487415304) (lf 3326223) (lf 3326223))) (node (node (lf 50031738707987) (lf 1053928081825529884) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161584323) (lf 15704342580) (lf 14161584323) (lf 14161584323)) (node (lf 128108608643239) (lf 1130534358420930582) (lf 128108608643239) (lf 128108608643239)) (node (lf 3211591) (lf 6493992585651732906004) (lf 3211591) (lf 3211591))) (node (node (lf 1017911383462019235) (lf 1035922479140667432) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 120410416439491) (lf 128655343566906) (lf 120410416439491) (lf 120410416439491)) (node (lf 15906480301) (lf 1130511270421233712) (lf 15906480301) (lf 15906480301)) (node (lf 3391869) (lf 909828290805055524) (lf 3391869) (lf 3391869)))) (node (node (node (lf 4899282953) (lf 109955995041803) (lf 4899282953) (lf 4899282953)) (node (lf 12819243183) (lf 819749693805723692) (lf 12819243183) (lf 12819243183)) (node (lf 121510330671253) (lf 128657491050586) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007707) (lf 7231799291609604079624) (lf 1007707) (lf 1007707))) (node (node (lf 1187977) (lf 14228185172) (lf 1187977) (lf 1187977)) (node (lf 16644571321) (lf 136350985551916) (lf 16644571321) (lf 16644571321)) (node (lf 14832803997) (lf 1130500272888872972) (lf 14832803997) (lf 14832803997)) (node (lf 3211559) (lf 8191020978444014092300) (lf 3211559) (lf 3211559))) (node (node (lf 8043618171440365453450) (lf 819740900799725596) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 112713432342661) (lf 112162400469046) (lf 112713432342661) (lf 112713432342661)) (node (lf 8121032807) (lf 1130494776941264932) (lf 8121032807) (lf 8121032807)) (node (lf 3375445) (lf 972858889278636052) (lf 3375445) (lf 3375445))) (node (node (lf 56628540137507) (lf 918834384642424872) (lf 56628540137507) (lf 56628540137507)) (node (lf 15906480331) (lf 1053947873035321408) (lf 15906480331) (lf 15906480331)) (node (lf 202317522370664) (lf 138003608961118) (lf 202317522370664) (lf 202317522370664)) (node (lf 837755301926486044) (lf 1044936279760633894) (lf 837755301926486044) (lf 837755301926486044))))) (node (node (node (node (lf 1335429) (lf 102263909990440) (lf 1044936280431722544) (lf 1335429)) (node (lf 26940786647049) (lf 105559827677224) (lf 26940786647049) (lf 26940786647049)) (node (lf 1958095) (lf 123158724870216) (lf 1958095) (lf 1958095)) (node (lf 2056439) (lf 1130534361507938372) (lf 2056439) (lf 2056439))) (node (node (lf 86321394720901) (lf 981884783653765174) (lf 86321394720901) (lf 86321394720901)) (node (lf 105564995944592) (lf 100067101294636) (lf 105564995944592) (lf 105564995944592)) (node (lf 6510288981) (lf 1103458883646619656) (lf 6510288981) (lf 6510288981)) (node (lf 141303889002688) (lf 828753600028393480) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 117108525670547) (lf 128652189450340) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115691372719) (lf 981894675969933364) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101305049) (lf 138001058529300) (lf 15101305049) (lf 15101305049)) (node (lf 3375413) (lf 909804095509184524) (lf 3375413) (lf 3375413))) (node (node (lf 2080595991) (lf 954848889621086236) (lf 2080595991) (lf 2080595991)) (node (lf 48933166964745) (lf 7379562422871689527354) (lf 48933166964745) (lf 48933166964745)) (node (lf 16644907208) (lf 134702523793446) (lf 16644907208) (lf 16644907208)) (node (lf 3457381) (lf 1071957876451164182) (lf 3457381) (lf 3457381)))) (node (node (node (lf 2483101701) (lf 94567060111404) (lf 1044953873154637912) (lf 2483101701)) (node (lf 24741897609229) (lf 1117004865827602472) (lf 24741897609229) (lf 24741897609229)) (node (lf 123158994157712) (lf 1053954470105088076) (lf 123158994157712) (lf 123158994157712)) (node (lf 2007253) (lf 1130534363252768862) (lf 2007253) (lf 2007253))) (node (node (lf 647215) (lf 1035930178205564986) (lf 647215) (lf 647215)) (node (lf 34638307680295) (lf 7822320301741961707564) (lf 34638307680295) (lf 34638307680295)) (node (lf 136904298930389) (lf 138001058430984) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293449) (lf 909828288926007304) (lf 3293449) (lf 3293449))) (node (node (lf 188425) (lf 16643981323) (lf 188425) (lf 188425)) (node (lf 141300197695665) (lf 14630469684) (lf 141300197695665) (lf 141300197695665)) (node (lf 107598678076773038304280644) (lf 1130500273559961622) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277119) (lf 7231799298206673846292) (lf 3277119) (lf 3277119))) (node (node (lf 794641) (lf 126454307012636) (lf 794641) (lf 794641)) (node (lf 58829979623499) (lf 954865382295502906) (lf 58829979623499) (lf 58829979623499)) (node (lf 893035) (lf 138001460477994) (lf 893035) (lf 893035)) (node (lf 3506547) (lf 792723697592254500) (lf 3506547) (lf 3506547)))) (node (node (node (lf 13221798021) (lf 1053936880133685292) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 1053965465221333032) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 14227898452) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775456441) (lf 7010429355525432049672) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7600842271574581133446) (lf 981896874993221643) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015642742935) (lf 8634058105779951190060) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956933029675162) (lf 666609718516678668) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293463) (lf 5534689831825006821388) (lf 3293463) (lf 3293463))) (node (node (lf 85232590957989897410068490) (lf 6862963500321660567580) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1017928978064244931) (lf 8633913996089433210934) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 131407143526567) (lf 1130500273828397082) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342663) (lf 6494001592850987663380) (lf 3342663) (lf 3342663))) (node (node (lf 55528894308389) (lf 100059182432296) (lf 55528894308389) (lf 55528894308389)) (node (lf 8634004080183119200394) (lf 8486421113790339317824) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960527) (lf 1103500667773452336) (lf 7449960527) (lf 7449960527)) (node (lf 3506557) (lf 8191327236412815376420) (lf 3506557) (lf 3506557)))) (node (node (node (lf 900799099506311300) (lf 116557561364532) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040583343) (lf 918828887084269612) (lf 16040583343) (lf 16040583343)) (node (lf 9003002017000365523092) (lf 15033204832) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056379) (lf 8191029983444245594120) (lf 2056379) (lf 2056379))) (node (node (lf 5570256915) (lf 1035947770391609434) (lf 5570256915) (lf 5570256915)) (node (lf 11585104751532957909018) (lf 1008906378532012084) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12913153249393756454942) (lf 1130511268005314572) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326247) (lf 6124994649384040972300) (lf 3326247) (lf 3326247))) (node (node (lf 1946378253) (lf 7822257242551085383708) (lf 1946378253) (lf 1946378253)) (node (lf 7822338331541218279556) (lf 8634031089679745056822) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8121032805) (lf 792723702625468452) (lf 8121032805) (lf 8121032805)) (node (lf 3490133) (lf 738672805079711766) (lf 3490133) (lf 3490133))) (node (node (lf 88859811120685952419553286) (lf 100062269456424) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 130305886871693) (lf 126456722931776) (lf 130305886871693) (lf 130305886871693)) (node (lf 1007735) (lf 138004682702958) (lf 1007735) (lf 1007735)) (node (lf 954848888546885643) (lf 1044926379994955814) (lf 954848888546885643) (lf 954848888546885643)))))))
set_option maxRecDepth 524288 in
private def p37863 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a9c36780ed0181364e6c08d591b26363c07e80ed220d374e13d806f0cfe0cc416790db00f636146e9821f197d44ee343827b04ae19fc89c8331059e0b7c6a251398062444c01a867d0cf6036c0da81b107ca34fc69b8d331a9a354411d85a709962b7a894d1291a792146343825721a2214416789dd226e44bc6de50db8d0a19fc06390daa26f19ec539512f8cfe08b450a48518062444c01a801f0d0e09ec04782570cfe19f433d832921ca0cc419980b50162036c0ca81b503620f9c0bd83e5225e34fc69e8d511a6e34cc6a68267011603b420c84cb04762144877512f80ca44a4897913584da022c6ee8d8f1c6208ec076841921dd44be33d85a714e544a66dc8d5d1b9237140768267011203f4883c41909960022868c687220e434412b8d9921ea37fa881c549072543d633f8339059e0ca26ccd0d11b3244bc8948db521ea085489b50f5a1ea440a856d0ad0521440e8688d991b6a071c033912f011e44a433f91351bca09dc6e6808b04d244e48818331065a0af419c81f90df21f0488686d101be103406051039b9a09a404580670cfe06d471f90e901821b4435586f921e60af48815139a25e44a4074913799ba01348465103a2060ca289ad0d1220e1a1c899c28304ad442e13180670cfe030487786d106661aac19486f9057a07e2868d12f2252441c11c867f049a015c6e68de50116098486880d3032a06d40d88e3f1aae43a403280ed01821b4435586f9226636d488590ef21e60ccc15e8328a21708648855109a2121bd2899d12f2237015c888c1cd03d9434688d80d521a244cc66e50d1a2360354888813f21a144ce8978057225201ea898c7d10de9446e8979107049a015c89486850cfe0cb41a4911b211a3372897d10722561a1c12d912f0362355c09f8139226144be883912b04ee19fc89751319a62337402d90b6a25f440c196512d8fa61b82895c68704b144a688386870cfe031c064832d052a03cc12c51278fa21d523b5c0c10da21aac3ac838a8d5b1b843e986ce8013056c37086e50d4e1ab4367876b018200241e25107a20e37fa892c6e50f621daa86ec6850cfe4372891c67f0cfa44860488174a1db43b40bf808f1a15447e342867f06524476198827706914436315861f00da01bc17390e6a20f441c03580d52239441e33f910d220e379419c832d018e0a5a883cdcd220e08ec6cc823d1a16443488b911d99ba446e88d81b12231446e33f833105a2446609f8d56a22f015c88ac0ef00f5444e0d690d4a21b441c6e680c901b209dc6f2823b047a36646858057221a442c888c145027e34c46ab910f820204da886c0c91b9a441c13b8de50476366411e8d0b05a2355c02b813f221701ec66e46dd8dba1ec437d51098fa21ae2883d1091bfe0ce46f290fd13ba19fc0f48d99042636d488382cf0661442687e867f065a441e4ee827b04ee36d46f2821303d23662882c7e30f75440e19c8dfea2030fe41f050978126425a87fc6af0df943f6314861f036a06c424b50fb809a01ea3d5c7d90f5543e61688136a1ef1bf406086af0da943c633f867d21e107a60f4801f03e143d60ca867f0cfa065c0cc8d731aae02f604890f0817702f405d90f3839607e2868d0d11aad43c60848178a1df0a4406087190fa21b32876c17b02fa05fc6988d0b21d7015405850e9882a38b2873c67f01a6035419850e58cfe031c0648330a1c7073410450e180d6020286fc47502511ede2fc86b58d6a1eda86ec0c901ea436e1a4832ca1b3014c83e47d58faa1a0a86bc0f50535435633f867d21a702440bc50d185a237fa195c6290c3e124a194c32b01b20ca2867c63f06ea13d423c50c7a18e1cc23e6c63f096a19b235bc1d303aa18ca32dc4650efe196c35b87cca183430439847478f8a1c863ec87208d671f1c3598747066d43361418336a197193431e869b05d619b2864d099006d1cae3f1872aa18f1f8c38f509b856e1c8e341909b0e45431631a865a8ef71f243bd50c38eee1e163f18784a1831f8c3e143078cfe0c1a374c6e9217f1f2439150bd806200cc29b50bb89f202940c747958c4e186483a46a1888611241b680170e9e1f44350443f8a2e1f1c3e48794886b10d4065843ea1733cb41219022a16f01ac85ac0f500f542ce03583b9010142c60828122988f04040914c3d987a15c42bf8c46987b31042bb8c3c8ce31a6433850af824600c40f650ad8dea1f4438c43098cfe0c22855c0c701961442854c64b0cdd429e3ad90a58f621b72851c0d101ae00da850c5c7213f18dc2a3909d8d061e7484dc7c90fb542660e781d10c65425e21083e4a12b192c3345093876a01f2848c42501bd423e324866ea11b01ac03d508b80d60edc03f50898bae1a5a843c41d0879421633d867f17ad420e03580f500fd420613c85ee892b1254311848ea0ff147428c869699ab333c2658cd4a0f7024c1aa907aa0fb01ac07b83ad00f941ee1f9841b07b91d1634183370fae1f643a250798c8a12ac32d50778bae18a430d907589f21a5a839c677077e170c838c4cd20df1a0c3c2906d8fc61f52835c6350cb21504834c7c50f371f643cd50678d061c4c3dc87dca0cb19dc1df84d0a0c710ac21980dea0c304440b9505f8c6a191432d505d889e114401b505b8b960a2c2fe50598cf20a9c18782fca0af17241f5505583ea089a32bc6350cad) (ReplayFast.packedGroup 6 0x9fc875c67b0bd942b608191129a27031c06690ea901f203c672817d19d1203e0c1817f1a1d02ee88580bb101e09fc34486170c5245dc00e804d009e0144029911321f2063c23f80ed1a26364c10990ac9a27344c09c8d36a15b42b44a189cf023234628bbc06b0cf601ec06585eca21702ec40780ed22ee00748898d9321f2442c8568219230232ac02d91a18272329a8bbd177234243e603681b121f146868bb91131b26203c07680bb221642b40f89180a33f19ec2f4510ba32232da856c27f0cf6072c856910aa2ef203c13f867b22ee466e06d85eca2ef00c4407827f01da02ec13180670cf619fc196833303ce460440c90ef215b10342f640bb901e09fc13186890cfa19fc0ca80b90e0e0cc419682bd05a20ccc676809121aa05d40188025003a040c0c981e7222a460485680ba901f1a8c4079177032a4354081801d012219f433f817500d61a2488a8192a2fb06646a6517780d606548bb801d21f233b28bbc06b22ed362e0358d8aa2ef33b46c5c2d121ca01ea407c6a3032a203c67690d5006200740f3918113b933b60cc81971a65203e351819521e2065c656821913b91c1e0ca8197033235748788d3c8d470a0c35146a78fa21c1a351d0d10d56203c033826701da1a9c8cd917d011a030436686a30d86467c01c804d00a2014c895895713ba084c6768d8b07d202724abc95722ee33ca8cfc6a700d6467607b807aa2fb1a9c8be86aaa1670144859517d8792187c313856d00d6434433e867b01ee01ec041801b0042013402883b7225638ac578917d08360f928cdc67d0c52187c2068419082e389c0da85112327146c24946a7a1a21aac40791930d4e105c66546a7a1a21aac407919301da019c13383c9196e022c060918f0d9e1a9c384919b0512189c30f8ccb0aa215b4578519b8396022c1338239225608cc2d39101199d465609f8d32a32746548c99199882e465e09f8d4aa32b022c8c85193843203b48c79191827e34f28c7c67b0396442c8978a72a31b19f433d83e122f20f9c01d809aa317072c2a88200a3131f0437c518581fa44a28bed17d1b1d460610982191961255e121823d1af5203e33f81b105a2439419880cf01ba01b44078137003a040403d8d19028a32da35ec7c10d79203e40790f100da04dc00e810100f6343c0a28cac901f43c403686890cfe19f433d8137003a00cc080807b07ca06344078ca71a5208642d38a1114aa054c4ab480f8cfa19ec0be8145028e333c66985a7090e33544d346aba1a2099c1e4867f23024614355806d03620b4419483310666033c06e8d9b026e43c46ad819723061a2433e867b006604041f28d17031a36a40be85a7101e269c06084cb0d9a36bc35185110dda144c0e146ab879246148c08d3b03321aaa8c2c08b1b35460607080eb196a01ac8c046ab879234ec03290d12306099c06086d10d561d648c25187857a44a28c2c065230604fc09c8141196a345c6d6806b009e02041d783b91b4e36946d9834d0a960e4a8c1c4171b4d44a60329128a30303ac0738cb521f633ba8bfc7e30e6138ae2a685511c5545f611d8dc4a2f7036c19851798cfa19ec04983e107f2340a8bbc23b19d945d633d8b9aa2e736a42a88e20a2e31f4c362516fa20233ba8b6c2bd21e545ae6ad85511ad141b6309868320da1eea882c5410c2644143cc51698bba31da8b3c0f322cb015c05851638116019c0e5914704661bdc8b0c7d30e1144ee89d86f8a2bf019c8a3515d832e05fc8adc0c10136456636687d10d85455e33f8bd4a2ab1a24026804f0321440620d9100a24b104c20b8e208d631d7c06086b10dad1abe37a86fd0d461abc35c875d2249454e35591518da203028a7c0c10d9a1b4435186ab0d721d64892d12500f14536060838d0da2452e3e08758a2931bf43c8875ca28f072c0fd51458aa2450a880c08f0cfa19ec880514386a20e4a8a0c4171bb5446e2d3835109960f2a878c09121e1360607d80fd222635721e4d0d10792360413d806f0d0a19fc1a48329065a0b7c0638d45223604e403d804f1a3d44e6028908aa26b01ec02780511a251c6e04c82910d8a1f4c38d5107809e01ea86dc0930836037a6c0d12b04f601bc344867f0cfa19ec167832921ca0cc41048333019a036c0ca81b5035a007c01a81c5039a063c1f2913921b6357c67b8d811b7237846ee817f099608fc4b150db80ca450488390db047608f4676510780ca363c8839134a2831a240c7867d19e635ec6ae8dc51b92090c0bf84cb12c544e60d880cd227234f289fc7c10db544ee3e086d0a23704fc65f43c9a2360f22894c0c10da21aac36d81308e3b1abc38e5125800e0e326c9c089011635721e4c27b0d0a19fc1e4832d06620b3c1a443c9818e06c41e4806f1a6e04e409f8d131962015403d43c98362031c1e48d3f027e32ec026885180de01ea1e4d0d104f60f2442881c90362065406d806f0476364c047867d0cf6351403290db220237c26e9c27b00de364e167820890a309ec0378209059e36f21e4c687011e095c868867d0cf6007c0188035222621446e980c701b606540da80b501620f941f3817b079206c489443c98062444c0e2801f00de022c136913b00ca364c8838d5f1bc2377407e84190996169c1e4912502b544f63d886e4a20f087c11d90db00f6333a86dc26d0116104c2d382330e12)) (q (ReplayFast.packedGroup 6 0x48161398dcc9af735ec871c0d901a6438a901c39b071948062a4820aa3ff0ccc14e51fd883243a289dd13b03fd47ee33e8b84a3f31ec439f51f7818e036414e51f5882a352a8d7c67f04ee46ba8ddd1bb17511c3e3c8870ea3cf479c6b94d8f87ca363a8f6c0dd0879479e17d8dcc8ea31f043a851e1820243e28edc34705ed1d7e3a1875ea3a70ce414e51cb84f217b28acd1590181471636780c08d5b0bec06086ad02b146fe6dc82fb1ba9374e0e68dd29a9f47846a7519d85f608c28b2c67f22c9465603791d6a2cb06b489bc277065944460458230a10b478c0604d55a1aa040c0c9493981221a2433e867f003a016c02b91e68de3018c04090f10122058415e91370cfa19ec33f8939066635540ca81ad035e01d463b893b028a04fc68691cd1aa234f4081826b02ee0c540bd87410f221b5437880c109fa070a6aacd3701011cce3ec87328e1b1ec43864d37a1aa040c878813f028a343249cc08121e20584315861f0cfe24e417282e7035a09ec19649398102058489b90f1012219f4315861f0d0e19fc49c8145027e34348e58d3f2356040c174817904ea031c14b8ce704b5343e02d81ec99d3031c14e493980e247846a78225027e362c6aa408182c244dc49c8d5f010232b410c8d631ab60b548ca40818102343c035804f2339339e02d9110927302046878939169701ac8e24939995a2d2c8de91951aca020468791370202339c13a82791ab635cc10a8d590296066c02d8d6d0252121c25889391add339e0408d0f020244dc3448d371ab608546ac805b0246063c0788ce69697058489b8b4b19d2465469b862b0c3e0b8c6ad821d1ae2362e33382f69a6f058416a8d6299d319fc13b832d036246525a5cb4b0c3e19fc3148277065a06c40da84909697020468791371aca03e44d08d5b237e085413781011ab2016c091817b03d207b411c824d038a33a46ae8d9301c600ec11980990d931c3c3c886c8934309d414e4731811e03c412691648103358c0408d59022a19ec3988cad00d62d2c028911512e3203c4e0473192e2058489b82f7027605246998d6d05aa199c6ad821d1ae102064b88161226e26846b182f7010232b410a8d5b05aa04ec6994081822a1a2430b867b0c5201ac5a5873108f611fc260805301012d2e03586890322455488a49a18cf62d5a4b8c161226e19ec6b182eb028a32b403589a116aa25c46ac8b4b1ae234dc07a8083028e0ee46b64d378d0a34da4d0c115226e045c4b88d5903be268269bcd5f0426356c4dbc2cf068d2686344867b031a26da4b8c145195a358c08a8d8b0d0a25c485b834692e3045434486170cf618a402f805708fe06443988b37023225c2398c117023626820bac39b1acd0586344867b23b60584687818d1382045c5ab4161a26e1cc484291db0cf62e6c87891ed02ea031c06c80910d0a46ec8e0830d068e1a2433e867f02c205dc0c98d370d0a46ec8e0830d068e339e126829a82c3031c8788d0d012219ec00e81611a6e27040c18ce7049a02c20bad0f123da1a148dd91c1061a0d1c0ba8d378cf634dc8e98b56a3e709d410451f18cb247be34187c50fb21f5a8f6c6852376470418683470cf62d5c31d82c1054e0a0c33d8c8d03be160c15a822723d71c94381c7b90e0547a600e804d23cf064c0bb51dba3b643c408190d5035e479630f8629092d478e3d886d2a3c305040a58caa9a9f353c09f8cd2a3bf187c3148490a3b71cc48dd91c1061a1a148ed8d33027e32b4035804f00f603d41a351dd818e034c88351db8e6219ec0368101026e036406380db032a06cc6b791db127217b46b9493980da44dc344867b04e6106449d8939190206ec0df89c10182063c3688d6900aa44043e091151ad61d64656835100ee0e2a8edd1370d121a1433d8523096e020c6568077185547662f68d568cb718d422184a50cb5475e13a90e28e631cc484251758cfe0ce419447318e6245d28eac031003a07b20bac0910cfa19fc0bc81750d1200c400e810303ce09340c946ab8d5636723c3c7d90f0d2d2e33d85871695362e6878139028a34cc65680511b151cc6153867b16ae18ec89b867305fe1cc43f1871f0cf62d5c15a91d383be32328e8c28f066d1f1e3e487c6a39f1b5406051cd9aca43c46a351cb9a6642b468651c9a1e2358a3bcc7d90ef1471e31d82a5056d471607a9106a3870f9470251bb866646ec84251c18cf619fc8dd8ba8a37f356c6b2862b0c3e19ec33f8d3305d20b048dd8b5ea37b0ce46b151bb8cf645d41878c02a37308dc38587c10df246de8a391b58a92179a8d9c2a5056946c670284131c2146be0d68330a35b15cc83550f1835643c28d5c0910cfa19fc081818702ed45de33d90fd84fe37f620f85ec817702ec4ee4d859aba169c6b540bb850643f41e480bb1b42084c10c821b1b0a32fc6fe913921bb031c86e50fd817609fc87e89dd1b42084c10c8d85197e01448bb4cd599aa32b287ec67f04fe43f419882df0c3e18a424b91a98cf6469e21285eca34b107c06f51a384c2098c6cd4d81884a14420f8c0651b9236040d3813081770a0c05d86ab04fe27748d191a5059e469c65a821f1aee016c0f851a7809e45da8d2c0bb05061aac13f867b0cfe466e8cd8330a34709fc8c0861f0cfe18a48d182cf066206d424b51a39a7604e468b51818cfe06c41688330a217) (q (ReplayFast.packedGroup 6 0x65436787d30dc2056c07e921b1a8d06de6a28cff2232482c9048d93032a018c6a480c1036e43d60da8d8f9b7e09b470841b7a41206dc868826d2321352667f8d4909f606d409f92189a9304fc6a291190006036c06c80d3019a19f433d8d51099635341f2920106aa35226a2ccff2232482c9048d93032a018c09781b1243236fc708826d01821b3c3e987671a26446c7024d13a412000c6c99119032a018c67f920b1c2236fc13680c101b6036406980cd0cfa19ec1f2920106aa38020a7c14f1a2606c46bd800321ea04fc6a24d1382f633fc88c920b1af648246c9819500c636fc708826d02fa05fc0608d2119f61b3c3988d130fa6361c11c86a50e12363a90ad1192416000c90480db01b2034c066867d0cf648b41f2920106aa359a8ffc3e707c133fe9048d9322320654031920b240a030436987b10f1e33fc91691ff1b8a489490a51ffa41633fc91692091b2644640ca8063240a030436787d30e120bec8ff8231047248ca8ffd20b19fe48b417d92090006364c88c819500c6481406086d30f621cfc6bd80c701b2034c0e2920504120af48ff8310a46735ec918c0c701b20a6a917c333052d48b6904922b8de248a66c28d72a44f169c1e552258366464290ad2151b914816135920499ff446490592090006364c0ca80db01b2034c06680630cfa19ec1f083e507e644041f38cff1b9a37041399201018133fe88c92090006364c0ca80d901a6018c13580c12402359c67f803b22b9488e27d91e4a4031b443e08759069600d4031839b24020e3288cd20b082e105471f81b32231487e87a8df6a43743d46a24d7b9af6486c6ea81b1243d486e6bd80db01b219ec90d91410bda37924bdc17f12f548862d38bd6878709ac17d8013002a057c1e18236a43748246c98d7b1b7209ac0ca806301821b4c3d8873f241235ec6af8003032a036c06c80d3019a486c6f081b3243f04fc69f521b9b7209ac17d867d0cf619fc5e4831709960af46ee83e5006a08228a7c063229d470e3588390a30b0bec5d650e387160e6c70f417586960d540ba838a9bff461469e4d8f9b7e48246c980db019a018c33e867b007e072400b82330696169c8e14d7b8006036c06c80cd0cfa1a14343867b0bda0f241a3921d1af60cd41478e111b7e37a46c78035039a0f9412b8e050b4e27626c7c00301b2034c10482d5243535ee00180db0cf603642f683c90d0a0d1c90e90ed24121a1c33f90e31af635cc6e68aa104ae073400180d901a608246ff82d5223135ee90480031b26065406d80d901a60334031867d0cf6487c877821f244208246bd91c1006a07342d38d8ea44348246c9819500c6487c06086d30f621cfc15e8314a1c748240018d93032a018c708921f21c643ba90fc67b0bbe300a90ec2890516289a871c21f21c6486e09f8d46a24b4494716840f1c69486670581b31a8d485e36680c0a40744047024aa1866a0bec55050e39b0e37a416a90e2a1db481c1328dbe8007036c06c867b0bda000a874cd931aba072c87b4d33882a35a236ac4151c05000e69981b1000601ce039827104e6368a039cdb504de3842001c0e91a6606c436a80731b6a384471f8dcd241235cc044819500c643a406086cf0fa61c2437080db018e033433e867b05f6072c118823921da05640ae8003099638d41f083e722ba342e8808d0a80e703a469981b10daa48240398daf1c1635bc6e482fb2406105c71352039b92072c9048d6f0112065406d80cd00c619f433d80c10d9e1b443e987c10e121d6411b85a71c620f94713834b06aa15449018e1a9a07132c5f54073883203a4904819501b60334031867d0cf601cc3788d931b0a03041f286d122d635a41a583550f82359c3ac920280e71064074819500c6022406086d10f821d640398d030da61ec43c792170996371290bc1950a0148562658500a3b319f46e284cb18e5340e06d80cd00c619f433d83e506960d546e08d9b23ea370a039c41901d20654031808901821b4c3d8873f0da21f0437c87590d9a1f443618d330362036c066867d0cf647641f083e507ce0d2c1aa9101242601cc681817f2319484e0448da519de01040bf809a80e702240318551228e0e34039839b22ba33fa8fac551240547660ca867d0cf6476490a8e04a3b319f4339867b0cfe0bec5e4831717ae132c26485a50b4636a464d906d85860afc8364d33827e34cc69e50f7a1ee07ea699c13f01b6036433d91d9027e34ec13486d51aa247d49048d330cfa19ec9098d4d242b132c2d38c76a42748246998089032a036c06680630cfa19ec1f28d4b06960d542a88d4907360e343ac87c10da2466607480c08dab04fc904862b0c3e19fc0da81b305d2351c6998d3b0daa34f417d919903ea2d8a8ccc13f0366482c9048d33036a351c69e82fb0cfe2f54313861f0ad91b5609f81b31a7606d46a380db01b219ec90991d9242a4824699808904de03a40ca8063242e1bf43c886d52332030290bc26f0cfe07e41878a14a42704fc0d98d3b242a06d46a3826f01b60364031867b242607ec2a485f11aae15446a55215839634f2909c1b3027e48246998d3b036a351c13781950df21f0439e8d3d05f60c4a908c0d90bd91ef63ec87bd0c2547ee33e867f23f60c3c5e4520f8cfa2faa906c2fb0621482e06d80d921d548260d790f123c9481e13582611ba9) (ReplayFast.packedGroup 6 0x369436d80930cfa19ec06e83e506aa0d2c12f91fd0346022403180c10da21f043ac8e0104ee446c91785510d5538060ab86db00c6380c6d191f51c013696049867d0cf603741f283550696097c30f86270ada47f40d1808900c619fc17d8da50182038c8bc8d0b17aa15448b74da58c3e189c2b6867b0cfe41b436887c10eb247f403190e31c5908be07481f102ae08bc36d826d0cf619f40ac809323fa068c044806301821b3436887d10f821b0c708911b220241ec20d83e107ca0f9c1a58da50aa2484a355c6ab1b41446e7018da7231e376a708c1590006363e049867d0cf6363a117c1570c3e19ec0ac86270ada07c40d180890cfe0bec836822f01c6342a117cdb504d6187c313856d23fa018c06086d30f621cfc1174d8f883603e490a83e4845f19fc5ea831703ea28520f8c0030c3e19fc314822f03e236fc13d833105be125a36dd0d11c2107c6117815723fa068c04480631b9a366c6df82710db646e48a981f08db7055c6e68d9b04e208bc6df8159012619f433d80dd04ee0f941aa911a83e31b6c001867f06620af40f88d3d230236f2117c1590126055c8fe81a30112018c33e86870cf6466406e825f07c20f941f3803500420d5411782751b8236e402080eb1b1e030404a86cd04b21f44361809d03d6255a900d101245908be0ab8dcd237208ba8ccc1590126055c8fe81a30112018c33e867b237246640378dc3240a030483d841b1b8248041f251b981c6363a8ccc157045e3732836cbd70bba2f526f8c03b0139230e2ee89be845f055c8fe808903460c34039806301821b343e886c30c3e19ec33e81590c4e15b4049867f1b86366c2a88bd502a6363c20d803b23fe026a0acc4cb02ae47f40d1808902b237141178e0504f609dc07491b8845f132c6e2815904be055c8fe81a30112018c17d88c304ea377407580c10da61ec439f822e9187055c265873d9b8a132617d906c845f0cd4189415982ae132c71a84c923fa068c044800300c619fc6e2826d0e7a08bc702833101d2030436786d10da61f4c3e087b10e121be439f81591be108be6e2867f05f6231c46180df01f208ba39ec157099638d46e2826d23fa068c04480632332055c2658e351b8a09b4001867f0da21f0437c92371c0a0cc419682bd0e7a05646d452378da61ec439f8e3504da068c17d8313066648d419a8ddca46b032c14e506d9c6a189c30f867f20d946e66d48ddd231f08648c7506d8ada45cc5ea4df184da000c33f8da91be23814198832d057a1cf26f8cda9039609b464d81a3011219cc17d8231046e0c5c2e285a520d91cf603190f3043237c419c8ddc82af0224031867d0cf6055c39e91b90126108c1f28e271b920d5470d80410736440468380e32466097c13c827d1bc236bc11e81cb043208c403c86bd0e1548ce21190eaa3731cf40ab808900c619ec718841f2436097c13c827d04fe37846d78e0b1b9203ac0e58219034248cc1e091b8a467107c031867b0da9482619c8df682b30b7c0ac473d811219f433d81a30996486c06780dd04be09e413e827f0e7a36fc7018e051baa0f841f983e501d60d2c8da922e8e7b486c13e827904be037406784cb0346055c044867d0cf648241f0910107e60f941a5911b245a018c33d85e70a9248bc6d3873d1bb548be031841522a63692916c0eb01c633da6d2c0630eb21be41c6839b1b4a375c0e5821903f5446e0d1808900c6363c6dc8dc31b363704071803b082a086488d520984fa09e412f80dd00c637146ee8da90e7b08640e5867b0bce15240fd86f90f821c2c39e823105160c4a88dc39b1a0b446c06046d5a36a43da117cddd1b8a0c3434286870cfe03cc1a38d0504b2056e11e8aa082af055c0ad815302aa02240319209045e097c13c827f21ea36fc36a8dd501c600ec11e91590131486e20f90eaa42b00a406f422f8cf6489411746c5847602ea117c15702b304fc0ac415782ae08bc705827f230237da117c2fb1b91055e90481571c0609fc90a4157a412132c0ab815302aa0224031867d0cf6105490d841f22ee43d470280e30076024c1f083e507ce0d2c04d86c70d8a1f043e986a90d9e005c11780c0a42b19ec2659215244b108c2f652159c0a09fc90a521b8cf6107c6df921984fe17b290ad1811be1482617d8dc305f61054265808900c619f433d841f1b8a363c04983e101d200ec1f3915d2407097c2f6511b8da21af403c5119a202341a87ace0b19f6132c9014d8f9b9233cc265814fa2023712001c0e92412000c0a78d689af70bec0af4d49a24a05fc8bc4d479c06351633e867f1a270bec5e446d78dae030267fc2fb178f19ec33f922082b335442658d4c829f053c0d98158836f48146c7415b827e35420a7c14f02b3000c8cb414f8006056c6e192091b26065403181b11c060bec13580c1029e1b3c3e986e10e1205640088231047248246c9819500c6030436987b10e7e35ec06380d9245e0c4a0adc0db01b243ac8fe8e26829f000c6e181b11c0609ac9048d93032a018c06086d30f621cfc701826b05f606e41894003a412364c0ca8063241644640018d731aba485413680c0800733fc905867d0cf619fc00181b7178e053c0da8dbf1c22344c2d38e04829f35148f24003829e351467f9119241648246c9819500c606dc00180c121ea4792001cd4519fe35ec90480031b26)))) (q (q (ReplayFast.packedGroup 6 0x224031819701821b3436887d10f821ae43ac838b0696001c1a8917900f2377410c8da8a3af19ec3ae87910dfa46d40fd4e198cfa055c00191990a22054404480630c3e19fc3148e19062e09d48eb86db224a48041368197018248148fa8e04a40b0d4413a806f0006018c36887c10eb20e4c2a4820b005a03e41a952018cfa144430f867f0c5236fc8fac51b06620b7c249518d81e20d4a70cd19902a2055c04480631c361b6c20b8e191b5a0c4e3ac87c10da20c4a6d6c4170cfa000c28880631b5a0d2c1a8917922e641c41c851798cfa19ec70fc09307c9386613682711b3536b620b867d00061444031838b07260e7c2a88dac9b8f15446cd4d0b84ce09c46ce415181d205425afc2c11547169c5af435380de09d406f41519b8e0bec1a981511546055c210814d0d121a1c33f8d0b1c36376c8bc8095047a09640c7817f12bd342e210814d0d1219fc8bc80951a92063c4c24aa382a2055c1a98dc705f6105c685897b812619f433d842107ca0d54001851107c20bec18686850d0e19fc70d91010a3610b412c834712f6375c551828b173d375e1cf839b1c3125ee344814d031e19fc6eb8cf7073625ea685c0930cfa19ec0ab842107ca0d54001851107c20534344867f1c3e0fe4685839b085a063c4bd41518cfa055c001835308421444049867b07ca0d541a583e107ce371c13581a10112018c06086cd0da21f443e086c30eb247d470a804102a2369c18b8ddb22f208f404e415186a6024c33e867b02ae10841f28355000614441a58dc704d602240d0806301821b343e886d10f821d648fa8e1500821b3c3e986a50d86072c00b8151231947d6031838b073e0e6c28d8e1886a7055c1a983c31c42055c6e3835307860bec1e0840d23ea47fe70d9124a3eb0c34342867b0cfe376c1a38c9b866a2ea21e1c67d00061034288840f0a36052c71743539b8e0d4c1e18cff1c410f0e1a98157078638b464d91538cf6454a8ebc27521d5326e0ab83c31b8e09ac04481a10cf6369c0e58e2d1936472e2f391b980c6152487b82191bb5326e13c8c9a845f0684044822e99370f0c8758e2c8787109471643539b8e09ac04481a100c6030436887c10eb21b3c3e982fb02ae13ec001867d0ce60f0c67f8c9b233214448388353071541c61cf851b1c5d0d4e3848089002a0d4c11b85a320e1466620e8156a31f032c8b7c0dd05350f0e0ab867b231e0f0c71a842522a50f0e6e3826b0112068403180c10da21f043ac86cf0fa61c243708157000619f41e1919901ba09f48b78510a31f463c6e382fb0cfe46e46d48ddd043228528dccdc704d602240d0806301821b443e087590d9e1f4c38486e1061a055c33d83c3083a17c414091b5072546666e3826b0112068403180c10da21f043ac86cf0fa61c243708157078617c28c7c1570cf6463c71a84252395463e6e3826b0112068403180c10da21f043ac86cf0fa61c243708157000619f41e1841d0be2144413c916f8716146c871c39f1c7517c600180630cfa19ec20e851107160e4c1cf85490be2146c71d4dc78342055c04490e31b8e261e049867d0cf610841f28355000614441f0830d029a1a243428dc31b82105c1cd8dcd220248cc2168cf3031e09e41a3817f1b720cd44c34dc78cfa1084049867b07ca0d2c0318dc31b8e1d643e086d10182097c9199204a1c7055c871912522de09cc0d081570112018c06086d10f821d646e28dc323030d4420e8dc78006018c33e8dc70a210a4619a82909b5b146c6d6516f82ae3734871c67b084a438c8a9c27d0bd9438e713911921c6370c8a2c40f1b894466132826f1b39438e0d0808900c6030436887c10eb2370c33e8003084a14440318dc506a2371e1c5839f0a36371a713c4251c3719ec8e5422f81fa0566160912882af055c0ac822f1c4e454c70d8da51c16065c708ce3f21c609b420b808900c6072c7088551228a43da6d2ce1b011206846d24e1b81c644626d2ce3f04da19ec33e8e27082e024c03180c10d9a1f443618da51bc2440420d8e011a0d369670d8e3f1c4e105c136806301821b443e087591b4a38fc713841700c636bc2a88390a2a705646e451458432378270dc67d1c4e0e6c83d8e1aa237152c5e950f59b5e38fc313861f0cf619fc713856d20db15445e9422f82ae056471f8e31045e382c6e485a720da438e6d7921f079141b60ac867b1c22378410c8a729c23000c33f827724120cb2189c197018108be0ab81591c7e33fc6e441f181821b443e087592289056607481f102ae056411783130db609b404991fd03460224031867d0cf6030436687d10d8641b41e48dd51c2243d2700c23d1c0141b60ac822f1b4b000c18bc2751b1d0c4e0d1808905f6369413a9201012619f433d8da501ba0f941aa834b006a09d413591fd00c61a1c33f80c10da21b4c3e087b10eb21cfc18b83132202096455690e320da0a2c6ed50e3857a01bc2a4820ca0db018c1c6828b0736375a6d2cda50cfe01d450a4da584d601bc33d867d012647f400180630d0e19fc06086d30f621cfc6d28313220241ec20d825907c2037c556842f0516375c5d9839b1bb5384611e841b1c0347fc6f84da5a3fa018c06086d30f621cfc18b8313057a0ccc0378687053a03c48eb825b053108be0f8815902ae08bc6d28e0101c643d413b92009c03055c0ac81f1045e) (ReplayFast.packedGroup 6 0x3c40c943c3a24e1ae218bc41f1c3508c60d281a91aa243c46b7415181d205420aecda30db619f4313861f0cf615b4701855118e1055e896875682a3054418b815704620f0c86883c90d5605748c143c38462055c206910a8463054433e867f0462344c0ab83c323fa1b6c70584171a910f0e1e18e0311fe08c418b81510cfa1a1433f82fb068e25ee19a8ba4878723fc1188157081a05440a680030d1219f433d840f082a0f0c7058e050a22024c880907b07c2146c216818f19f6375c0bf89948787055c20a840f062e054417d8c7312f60f0a639c67d0d0e19fc718910104b2341c11e8aa495bb47ec9074987866a483a355d1411bc908c60ab8dbf1b8610548a289871b91055e18b815115ba055c11883c90d5619f452c4231a2ee055e0a881571a8e055c63981970112018c56e831721da030436787d30ece1b343e886c302a219f433d82310db6438c70280932202106c7008cfa846308c40abcdbd02ae36fc0cb8add062e43b40a886851aee35ee8fd8347241d35de04482bd05aa37fa639c1570dc309f490d423182a235120abc1571b4e2b740a8815d8cfa086452c4157832e0224031815700e6030436887c10df22b740ae823105f6368c36d82190aa2451a118c1510cfa19fc5e4415d9b3605440ab861f0c4e15b433e8c731b99055e0cb8317011219ec0ab841f1af6481c0ae8da51b450576044806301821b3c3e987090dc2107c56e831702a219f433f82fb1172057c0ae801102f608c411c823d047635dc33d91ca9af7065c6e1815782ae0c5c9038add02a20224031867d0cfe030436787d30dc21c246bd8da305f622e40af815d002205ec1188239047a08ec6bbccef22ce35da6bdc6d10f821be420f80630cf608648db415795ba054404480630cfa19ec20f92031b7e06840608d7b0d9e0e541cd87d31b821b843b3907b02ae17b46e280c9078a0f9c21c4add862e054447f8def1bb60f246ce8de50cfa189c30f86870cf619fc2a8856d18e22f146dc85a7045a377456e910104b137be8bb88ff862e054447f46ab84321aaa6d2c1cb239535ee044867b1b3608648da91f491ff19f433f91bf179117c68d182691b390c5e00188ff062e103413a8d8f23fd0c5e0cb88ff04ea000c33f83170be20cc416f91968be30c5c0a88d471b850c5e47f82750112000c33f8317061a0cc415e82df0be2386c8688d7b01fa488c708920104da44a22f8c31711fe000c13a867f06620b7c2f89223083a38426bdc31711fe000c13a867f06620b7c0a8808900c634f46c7826d1a9a030487192130d9d17c630f86291c490c5e47f827502a2022400180630cfa385487581b701821b3c36887d30f821d9c3ac91251bde35ec6d28511062e3864838835121c617c26f7c08900c623fc13a8e1521d606dc6f74e158112018c70a841f036e030489d841d1c1544ee36787d30ece107c20e8da49c2b107c0db8e14a24b36fc36d8d8f21c638126bdc6d10f821d6436787d30ece1b8447f81510112000c0318da5062e0e2c70c80131af536960a880891c7e37246d28e3121c70d449134e119c223722712c425092d386636887c10eb246046e24e158112018c6f7c0c10da61ec43c7922c92c306840d18e0a91ff258433f827700060cb419c910d02a219f433d8e1511fe03e46c78e1b01be36a486889030b4e366a47fc9610cfe09dc001832d067237bc70a89610cfe09dc001832d067244340a8867d0c4e187c70d90d10ada154447f80f901bd38564b0867f04ee000c19683391bde258433f827700060cb419c8da10c3e107c313856d12c243440a8867d18e5382689d80c0975f09a4879496192c205445d78e1b1c0636b636d921f1b452ebe4b08da302a219f4313861f083e380c2b68c730db525860a88961081a36b470d8baf1a9319f420680030a2205440a686890cf6449404983e1220241ec28d842d031e38546a48e25074626525d7c67d081a000c2888151029a19ec33f8417224a024c1f0907b0a3610b46eb91e7175d36b66d691fd1c7e105c8b44dad881a386a4b0ce19083a068404480630006386c03980c10da21f043ac8e091b5a19f44b04e098cfa000c28880631c5a146c8718e089c33054433e867f1c322f2417d8d9a9c33386470d9198a45b0544280519982a219f4313861f0ada48b48b44e19883e01cc70c81a10112018c06086d30f621e3c0a886270c3e15b48cc81510cfa48b69168c738aa231ca916c1510cfa19fc6898dcca43f19f4313861f0aa215b463952158eae484e3e98766a413024c1f051698cfa189c30f867b1c5a15b48b48c72a40b03c406f51f580c6030436687d10d7201e400290f6a33314046d74e1982a219f433f8bc905f6370a704c38b07220d2c1a8917922e638d2685c26f1b35055e0d081510112004c1a8815f05f637120a8c0e902a219f40ab800323322586288851b02963892189d10b0db505460ab867d0006466428881511c320c4c8a983c902963822189ce19233205440ab808900c6258436d84171b5a342c18951578aa2455a4b0c67d02ae000c8cc851102a219ec90291991c32480c8fa840f02ae19f4001851102a2053434486870cf643ac067827f1baa38146df910107c233ec12c818f085a05fc11e8960a40719ec90151f582ae19f400191990a22054433d91f5240b0e7c90c8e098a3638228face192332)) (q (ReplayFast.packedGroup 6 0x5e411886ab034238146d18dbf0db6169c2b68e0302ba15440aa8bd284630f846b28e2704610f86713896082f31bf41f086ab0c3e000c313867b0cfe15b40bc8cc31c0a368c70186db00d603d437a41798c3e0f84313856d0dfa1aac315817905d219fc17d87551b52353471a917305822d723aac6fd07c21aac17d862b0c3e05e417491e50e0e107407a806b0cfa187c3148511092612dc041474f8cf619fc1608d4b1aae1b548364707800619ec33f8cb519562d7c66e46fd87c218ac30f817905d236fc6cd8d3d05821326313861f1b8615b468c8b9887c305e430f86291c4e125a0bcc179062e1aac26483e08de305fc67d43e18c3e189c2b683e101ea01b433d867f0de238146d18e030db61bd66d685510b4e2f4c0a989bd22aa01ea378c61f0c4e15b417d86f11b5238848ab8e348de30bec30f86270ada19f433d867f0792144424383e50de2169c5e98e2b1b4e152c6d946f18c3e189c2b6867d0cf619fc6da8e2d1c76390c1ce854f178a2f4c5d883bf085a2eda1e4c2fb0cf619fc91083c91c7d1aae9148080899305e418b841d0d56132470246ab8d56382c71f82fb0b4e43d2355c4cb1a8a05742d386da87cb0edc2cc43e18006189c30f867b0cfe32d46618ccf19ba0bec2d3856d20da332a1e4c4cb1a890c4e313861f1b8615b468c91d882f3371418b8dcd0826366c0338003196e03d403681791b260c4c06080e521f633ca189cdcd0826366c03386d10f821d646e183511a320e4a15fc04d222905e60bc826b04d2368a0bccd0b1b7d05462658df6807b09e414e40038cfe000c01e82bf02a209ec19882df079205e467683e108421aaa0bcc3c902a20c4c01e4151800619f433d867f0792024c0a8817900660f9421083e082a305446ae86f502a2357c6ad8219079200f437886270c3e1bf4868856d22d644bc4eb910122551bf601e867b04fe48921e4c3c921e200f437e90d1057e054437887070b4e45f237ec03d0cf609fc8d383e1a1e20afc09f819d1aa10f2601e867b21fa351a189c75507910afe1f08003007a03a437e83e106261bd401e815100c6356c6b48d5f0432098c15f90d1082e1544874431387c200f418980030dfb19fc13d8331059e05446b1431381d20c4a2f8d165235e0ce41734313807a000c315861f0cfe0c4c12f832d06621bf487882e7067217c48c846fd8cfe00f4001825f065a05446ad8263237a357a189c3e10dea00f418681511abe35ac6ad86fd081a104c18946fd843205446b5808d007a000c031867f01821b446a38d5d0f8209fc37c916d06611bd601e8151000618ac30f867f04ee0cb4198833923920b9a01ec151007a344a0bac42522a501ce2078e02807b01cc01e86f505861d540cd867b0cfa024c0a880030c3e19fc31481750e9e35a20bac67b0cfa024c001861f0cfe18a447f86fd02a2018c0ba48ff82a2018c87881759abe364c6b980eb082e030436887c10eb2106c0ba91788eab108c8a946f5833619f401e809302a2000c33f8c7100e600f433d867d0126000c30f867f0c521bd43a7d0f10dfb05e401983e50842125a37ad119057e05440318d731abe356c8b5841701d6086420d917906aa359c1cd91f50d5e00340fd42bf8cf605440018063084645e4019835521aa359c6af8d691ab63574020839b01d6086403c86b90fa21bd48db403d807a0afc6a346d59a52355a222cddd1b72169c6f243e1800634da01ec41f22a6066c01e8d31012243c4001867d0cfe05e408186d5083e19ec2f3867d000601cc01e8d31012243c4074867f02f2040c07d911900c615241f0821911fe451c04581cb0dfa46e43c886df088a35341608130888b18ac30f82e900e605443788685078235ea1f0c0731a7e04ec68d403d883e454c1f090f1033601cc074867d0cfe02440018179020634841a8840f011a446433e867f0122000c0bc810321e2018c06086cf0da21f4c3e086a50df2111401e86d59a7604ec68b403d8cfa19fc048800302f2040c07d90f100c6072c00b803d1a36343410c82c121e5111633e867f0122000c0bc810321e223fa1f0c41f02a235ac8a98351081e01cc0a88d5f04ca000c33e8d5b043235740e583e10a22111428d8d6c888b018c1cf91d707150f860a88d5b043235740e5840f011a099407580630cf608c436a42c3a40e43b46dc407382a2000c33e867f00e635948e6809118e501ce18b80031a9201cc13a86ab1aed01ce6a48151000619f433d867f00e60b0c04983e51ad200cc0bc42c380e60c5c69882bf8cfa19fc04880031a4d01ce18b80731a92054400180630cfa19ec6c7809307c20f941f3803306960d5486a8d671ae6356c8b580410736105c1c987550eae1d743e887d30f221d3c35286fd06de0db40a886f10b8214a464b80630ce6364c6ae81cb228e462c00b821d042a0b0c15f84452209363e00183171a6e351a355c6890cfa19fc3554d85811644a26bbc1510de2000c6b98d8f1b09352606e80031b1e0c5c06880030cfa19fc6a38d27a1e205e40818d269a8f05449154d2782a21bc447f8d270b4e3482698c1511ad134a62d38d3c9a4f355c09d8d309a43353409d8d289a33371c6e64d13a39a359433e867f0122000c639c179020604ec6904c719ad243c40bc8d4b020604ec6934995a1e2125a47fcd3d02763462355c091224605e4012810301be) (q (ReplayFast.packedGroup 6 0xc5619983148627000c65f41b7808643c4315861f05d206dc85b82c3809e0244344867d0cfe47a20e1c193224506de0a6816100fb000c667831719ba169c65b4043808601f46b586ab1ad2103c1a881b71b2635940cd8d6900d235741358d5f01da030436887c10eb20cd4342834704fa01bc0e181cd2206082a0e1cd5f04fa35743438d5904ae08ec4e5919f0442156c6b841b780fa05d618b86aa82ab09d414d407d808601bc00186870cf605540ba8cc31c0a37546df86e10db6169c07b807d00fe013c028804d22aa095c4ab880f12cd01f636d8dd50006330c1db807c82eb1a140aa83470cfe05d46ee8dc5066a46120bac04302aa1a141a381750626070c17d81b7058605d417d81b700de4452161c68704b20bec1618bc70d0e096433f8de512ae2a82161c1cd03d5070e3428347058637346dc83350782372420e80ed082603dc0d08d9300de19f430f86291b8601a406086cd0fa21bb4264808f009a13fc0e18510899336e419a8689031e1d5467943c18cfa340a189c6e1008506de344867d0d0e19ec33f804f009a4554029880f081626044c183bf12f905d60018cbb099205d439e4155836e010c0018155198506de0db8003199e055402141c380fe06cc1da8492836f010c0db81550006337467f8cb6836f06dc0218275235106de0218d9300de000c33e867b12c2070c6618e051b7e382c07a841109960c5c36d81b70b4e240470190e30ece1f4c36780c101ca43ec67d41c380860c4c0aac07301ea09d40378687053643ec12d407380a242da021c0431ad605546b291191abe1a141a380730d5635946ad808103860f044c341c381da066c033808d01821b443e08759084a19ec2f38549228635a2039c155008635946ad91191abe03b40cd8d6f1a6601cc35580670cf6107c2f3854921d101ce0018cad01ee084c10d8d59227235c2021c04302aa3814044819700e646c46ea80ed1b46019c13180c10d9e1f4c38486db1b7e098c0018cc300d6072c2d38233047608f46c3911719f501f62f98e0e80e737546d1807d00e6070a222c06b0889070e6df80ed032e098c033808903860302222c05100fd070e36887c10df21b343e886ed084a03b40cb8003198619f433d84450bda033c06c85110a2613fc37881c280fb065c34283470112382c20884cb083e3754076806704c6030436887c10df236fc03e844584c6019c33d828f236d01f66df8003198603dc6ea826300ce19f4343867b0cfe2e945f4822d156643bc12b821b2272383a021c07d02aa4464315861f0d0a0d1c02184451b523774033833501da145471881b305d235341608b68888b010c0aa807d0dea06cc315861f05d21a141a39119088a2b740d08089066a03b48e083c10daa019406086d30f621cfc38385a7045e366a383c1a11b6a3734160920c888b19ec33f8445237e46ea377c5a71c7d010e0aa80430ddd14560018ccf00d6068404486890cfa19fc8fe80c117d62eb436681530fa2264c3769155031e070c0778515212638ba27fc51301de013403581c302f61d3c0594281a20e203a0adc4ff0182478c3c740438d0a05541a3807d05021c1c37a873d00d6010c04780ef0461010e0aa807d0d0a0d1c38386890d0e19fc12c818f1166056c37a868502aa0d1c88c867d083a14442898042916733cc19a875582fe264a39ec0030cf619fc66e8cb70b4e0bec64d47078cf619fc22291bf17ad01f633d807d01b648420adc15b19dd01f60aa807d0ddf371417d8ddd0d0a0d1c19a867f175901f620f81552232068404480030cfa1a1433d867f068e1bbc65a8d9b1b3a01ac07b82fb066a03b44598ba9174a0efc1e084cb174203046d786cd0a221f44289842d0dda070c0be817f1a2e33bc02a807c8ddf1a140aa8347083e446433e86f50a22144c02186ef05f61c1c0ae873c8e9f10b403f473d8a36000c33e867b0cfe334c19a8ba9174a0efc5d08405085a331c5cf839719951c1e0aa86f522321a141a3841f0cfa144428980430006057465d46ef8006057465b404380ce1a243438259031e1bbc021873d05f61c1c34486870cf619fc19a8aa11752255c1df8051174241f4205473d800619fc0ad8ca080870bec0338089000619f433d867f197633dc03580f701ca05fc4af8983130208fc1df83c122ba010c89a46ef8342022433e867b1b7233cc0bf80e7066a070c4c789890dde0f0484246fd8da6030237ac68502aa0d1c264815d0d121a1c33f8259031e1bd417d86fd0e0e132c0ad8d068e0f19f433f897a8dfb19f433f8cf71bc205fc26589808deb19f46dc8cf31b9205fc19a84cb13111326001867d0cfe32dc65d8cd505f625ea0aec04d00d644520aac15502ba482c35543c9a3ba203a189c00319aa351465b415d82aa036c70d83131c0a1b6c1e4861f1b46036c70d86db1c0615440018cc30c4e15b4344867b0cfe05745e98153137a47740c643c98b4e36fa189c1550626036c70d873c8627055406d8e1b0c3e18ac18982e90dfa187c313856d0cf619fc1e484c907ca1bd46d38d9b1b660bec2d3911a8dfb187c313856d000619fc66e8db51aae38b41f282c11c86153c8f38b5c8deb0b043a782fb1a79132633d867f09920bec55143c9800632dc17d87068627055406d8e1b03660f241898dc887c303e4118c41d01bd05e68ac809c82ab189c30f867b0cfe) (ReplayFast.packedGroup 6 0x3e421c4c7189ea1a5a5f5c2a906112fa613b829c978f0c7406f4bc583a207b25dbc277036a0f825afc1b516bd2ec62f785ed175f14b42dc4bad8966112c8674ba9869a0e2a1e4c1b100da0f225d2c42512f52e8617082db0c652d7e13f909096bb14b42b44add854a0bf2551c0f721152a861d890e0937b13d423d49a788ea0e0a4c7c6670b3d094e129869693130cec17b498786761a5a4c1c1ef130300d41c0497d8dfe1d7c1c7497b84fe17ba4b8c02703cd259e17c832692c7031c198473d80f2442439e496180a242324afc54f069a0e324abc407016924062ea825691ff06c415f48b38b8e1d3a428c5d30d2d203e84e8544901b03cc20280b4900b048c01881ee8fc71c3c11947e18baa09623efc0990d9208ca1abc35906ae18ca3eec27f065d1f6e027908c8e37039c02282430e351f663b987548faf1bec85281308fa7194c17447d18ca60b8a3e6d14907191f2607e813080130234004471b810e1c6a0bcc08702f11f0603390f68d43019c7044447888e1a82357c0690d5d1efe045919c8f770234871450188321402117c26f045d1ee620891428f6318f485447af80b642ba3d4c0871be11e9e13491628f4b000c66a407980c601e22d6c6750b5916ae33a85aa8b5319d42d444cd8cee13322a1c6370a85151631b854483f3019c0fc409d810e027211ac08b046908ce045823282bf02240af438f80d20e3a1c6c069071902660438098878f02341e3438b80d20e2a1c9c06907250e46034839083fb019c0fe420180ce08020fdc06703f507fe03381fe8263019409843c5811a0f1204dc08701350ae631d82b8856f18ec15b42bb8c760aea233c63908cd11ae31c846a88d318e423444658c72119215ac63b056908de0458236879702341e546598c6a196217ec67905f9134633b84d0899f19dc26743018cf20c0217fc67905fd197631a865c88c718e423145478c6e151a29fc6370a7d150631b8540836f18f40db479d80da441a3cbc7c90f391d3e3ec874e802f1f0400b47658fa2485a3a6c7d10ec91d2e3a6874a8e771d3439d47298e9a1ca238bc74d0e2d1c163a687048eff1e5c3bf47738f2e1dca3b1c7970ec51bae3cb86ea8f3f1ee43d747918f721e9a3b8c7b90ee11e3e3dc879e8d531f8c35447678fc61ea23a9c7e30f491d0e3a187528eb31ec43c746a58fa61a92379c7d30de51a0e3f086828eab1f7c341474f8fae1a0a3a0c7dd0d051cfe3ed86828c271efc30946a98f76184a00bc6a9002d1a96352801686230bec0d0826b06211cf60338bae8e2701bc8f9470d8c7646ca384c64b0f9919c631e86708e0f18f484746f980b642c21eec09307b902d604780b4841301bc10443df81260f7a1f1c09307c516d633d85b4842301bc108420d80de0832105c06f0415083e037820e8cd318f4334447b8c7e11ea26fc67d09bd16e633d85b889c319f427044e38cfa138a26ec67d09b904de0368136810701ac04140b3811e02ca058c08f016102de04780b6890318fc240447d8c7e11f223cc63f08f111fe31f847e8b6f19ec2db45bb8cf616ea2d9c67b0b6501fe035807e8cd718f4335466f8c7a19ba336c63d0cd90c2e33f830a860b19fc18246f5812241820b9c09102e505c6048817082ef02440bb44e58cfa139203dc3bd00f51bc602890828ddf03dc89c46ed80063372372c00319a51b860018cce8db7000c66546d58006331a369c00319751b460018cb68d9f000c65a46cd800632c2355c003195517c60018ca68a2b000c65044ff800632b2264c00319b10f2613f91a4862f42640f742c38472079a15fc06d221d0a46299803685031c940e1c7b90e2506de25d909482eb09940768290810302240af8081046d0546288845309c5020638686e480fb1e443a0407b808618ac30f807b21e217c203dc07b00fa010c8ba82770cfe0cc40d88313009a06d487390e500fe0ed48ef407d82ea020402182770cfe01ec19881b522ea1a2433e867b031e01f40a883c9134d0546021867f066206d40a8407d8006335403e417580f6010c8ba82770cfe0cc406d867b1b7a169c2f68d9880f7070c02181b7221a05d403d8689031e03d433d910712e105d6021910d057d01ee021861f0c5606dc17381b1221a09dc3448627031e01ec713856d21a21aac2d38d9b19e6370c0bf8551101a0f8203dc1750086070c13b81b7221a01ec344818f01ea19f416184cb05022012161c0d10cf617b418b407b8086070c30f862b036e0b9c0d8910d00f6010c0db910d038603d4344818f0cfa1a1c33f8dbd220e203c4c0822d12c601cc12d407b84ee03d406f840d011a132c1df8daf1b92341c033826901ca457401c807a83870c4c0dbc0430cfe09dc19c8ce9065901f600180810d1219f433d818f194205fc4d340438086000c0e1807d0d0a0d1c02181b721e2000c65d8cab066a46840018cb719761a1c8d58ca104b208f455e41c3998606de0db82c300d61a2403d9115018e070a0dbc10323ba435203ec1b7008601f40018cc3058601bc85a43c184b60306078829c80fb06dc0378043029a03040b091f3003e00c486a80c700f601f2060c1b7018203d402182c310a10c5e3778dc8818306dc13a80430006333c65b831719ba03e414e841304d6000c8788cab00ca066c04683c1018204e40728ca7235632821e0c6d30f621cfc135819b057a))))) (q (q (q (ReplayFast.packedGroup 6 0x1f14390874f0e1a09141208f1c8fe721b43f94e858e9e1f1483c484f8bde16ea3f4c8450fd2213a429cf4b02fe3baa3f4c845058e43b43f484f709de45923f4c7f710a602448b187e902a63dec2259165096237fc7d984ad0286212c1d68e84a2cb1fa40dd8856a2c718d40478091225e064442b811520f22104881c7c50e42471a427c841054e18d442784a502360adc39387290efe1f3c23290790886440a8aec40b085a0e0a8acc3750879455e15b91558e521f3c8625153803600b48875147811e441c12a5145897a11e28a1c54122831e3c392513b9212207a89cc2a3022e0ada89ac2a3056d44be047809111f943f632784929b7b173c45e487f89de36f2436c6790c6a43f4436887f21f5446e0bf8ee29153191432188a89ee31c8c3864f3d976216da163c2c705e5245e31a89169e6f14a42a04f31819e033404983310085245e8f789098b1a196247ec4f3031d238e2e788e2858f062c16348ed8cee1a0a45dc3bf0b5122e62c185409147046c15b8cc3113f127c44ec44308c921fe0478091022a046c0c884f711390b1e87682c7096a112c438c64b09251fde049809109d2446a163c02b0036048c876808f01221fdc16388970fe621b444e82a5056e1c9c3bf8f311212024c221889f19f606ec45147f78fee046408b887e8fef1fbc08d8800858f0b1c015801b024643b440080c30036423404780911e62050409f81bb1cca12e447642c78056006c09180cf005a0824061908d21da033404888710fee1fbc15382b70e3e1c9c395877f058e395c72882c10662397a163c2a7027e052c79b82c70c061192438c02b0036048c87688fd10e20a8c15b87270efe22ec049808f01223cc467d88b9088624260a08464917706ec45d48fd8056006c09180c3211a43b40478091122e242479888fd02a604fc72948fd837623f2798cf3102fe3b7a484c0cf005a0824061801b211a12e487680cf019a024419889091e6e3cf2484c0911ee20b0489789089ee3397c0a18f70a25f054c7a44f379e6e0bec7984917a1ee139c0dd8916a24b1194891c2b719871ca43c0418b811e00ac00d80911986062a88dc44d09c5446614e82548aab155431951178e82445635a85f6a21f07b412d47b78f6e1d02886c74122171e3c29f510984b2033c061829c9a77103c69d5107803600b40f651058cf21d3a881c09310a633ec42b491f8b8e16fc48f51018b921d52868c72921a143f62e788a6a1f70a9484d50f78126024487ac45309c543ce34a818ea1db00ac0668136a1d7192c3364d7b9af61cfa874cdd708c5439e33b874ea1cb18d432b87c521c71e6c3a786070a8143463e78658a19f09d485850b780b202d285aca45146a0d9c51550b1839a082a1e5c40f06a20e4c90a83caa15f104c1a8855107250e462a88390a15313ac6b750a78b8e380a84ac369213d424e22184cea12315fc2a3908fa0d21962845c06d092942162948544a0fb02441845071a3de417a836c28b0e89418635a87caa04716ec2e983dc9efb1a6432584b905da19b21e1c3c3072138fe0e48f7c9c77132c1e24e3580b604a2718c5d30b6938be13d82089c5b09dc1974e2b80be07b2713c52f0ca218ca712c0cb019217b2710c2950bae029c12c4e1984c2072411d8232853f03c405a4299853e032414c4e158632384615483049c1f13e405781929c17382c4f785831699382e2c6857f13d5382613b83309c0b2edc1a44e038a4e1502700c69b0d2d37fe2778478825b040c0b84127825a00740934df78b8e1f526f8c44d08f137be079843a9bcb166433443878572183c2a2437d86fa00841c34de18e821ad42fe4ddd81e602d26edc2a30e520ad26ebc77f0ea9375634c8dcd8a06148a6e3c4e9089a11ea6e1c5c11ab13706307853e9b7f1de43cd853f0c1a118a6dec44b096211ea6dcc44d08fd36d62e48d5a9b6705ac0c84daf8ca6125a6d6c65305c936a6225847c9b4f1d043cf85ac9b4b13bc6d1c44b08f536761ea8cfa8e6b1cd485f91c69b3713ac1ea84dc9b3313b40b584de9b1f02240468d4d0886361e3c48d7b8ef611921f7c5c907dd35de090847e9ae7113426e4d7182d635be22984de9adb12c42914249851609226b5c11d030935a63cf87409acf1a0c2ff90c49acb1f54152917f0601358e8f786569abf1dc43c54d5d854a0c026adc08d010e0fba6acc08d011635426abd1ef2189354629485ac9a9b110c2684d4b80ce1d748a590ff22a200340fd4d49811e063a6a3c4eb09c5351602c80b29a7f45c43ab4d3b86a20e8469bc38d07870f0c03c4d3380ca1ee485381309a6301040758225074a01e2694c52d0b65349e27981929a430e6c1cf90229a3701340594d198a1a114c26e4d17835604240b84d138bae102a686c4d70de9342e06580c912f6341e29685ec9a0709dc14d4cff835604da67dc45309ce140c26e47df84d2072c3ef4cf782e2448408884dc99df0a6c06e843899db0ed40414ce9818e0a6a66ec03f00f10a4629a829099b3054466ac4eb0875334e29b8632999f13dc34b46ad811609ac3564ccba21207ea663c277067232d2661c129197f13dc0c74cbb889611e24abc25112ad32de88481f8996b03e414e4cb185f20cc2656c06d0362037a655c1b3026d329e2e985b8994300748464327836209dc19c82d1064d326e1968beb065d325e13c829a98e7) (ReplayFast.packedGroup 6 0xfdc21c523b922248e68db9226a2ab45548e351b7896247727bac3950b3d3d0630282b69cc71f143909134922324440358e6300da399e09f8f4092230e548db839512220e6c1cf887f1cce48447ba4e6790fe146c9088f72922301ac48891df097239941cb923d1cc124460358e67247201ac91d83971cc248f42568910a47b0e5443f9210a47701ac732851b244d48e62899226a46f14a42e085409d6f18b431084929d4b3adc752523389b21442917c5270a7d48b632791fca4431c8415d456ba4420e4a2b3c56b0c42159a915c4f51b4548a61cf90369f2f04fc7cb5227872a46da787c18302fa3c3a912c3d50b65488690a83c4a43f218c44681e11241486e3e292178e420ad2881d1030cb939267248e4523cb05fc7294e49830605f47244d3783c2173c2a34005802a001469b4fb38b9e3eca477c06d00d64792412c8ef104934fe69f809aa42300a400c8382a41f1934175886ca41b04e47344fab827e3eaa905c64b0cd5481e10982151d69480e8539201a2820ad28f9c0d701a601b48f951ff9f0a04fc74a4f8f8c9647f279ac06f00da01ac751813f1f1d04f6037806d00d604f473781491e6904f6037806b028604f472b51fd80da47ee225849291df23bc0fa889aa3e7124c2298510a04f32d48134d078ad2341c2b551dfa3be422c06b80d300da14443258453092547a634d90eaa3cf01b40358e759d82050473a51e59e763974036806b23c704e473a4f3b827e051479d51df897646da3ebc7d704014776012801902514766325886c9d6f084c75b51d789da05ac0c648d18e420ada464c8d1038223228e6c0d5018a0a7245ac1db03be2162437c8b5023621ba8e5c4ed0d2d472666191c6a383086410a8fc4a37f1f048dec015072546ee10c901aa373006401381eca36f035c062843ca36b0ee404151b3a11a007c10451b184c61f02357c6af03f546be316863103ad46ae0878105031946a613881faa34f04a409191a389ee11e28d0c38d017e07ea3b4c04d22f91d463a88768a33f0ff48cec35507b9135e26b90d2a3331adc10451978996057a3e4c19f0f91464622a835d0c65462e00f8122a30b09a41005183830e04b28c0c4eb079a34628bec0ef00fd45de0c78d270206434a8bac79f0f15221e3b3871e90f721ec08b811b133d21ee4b78119166520a641487eb02361ff2414c119022e21ea40ec81d1052076c443481d83c2077440e517380de082c01680dea2db1f143cd853ea2d719fc34b51698896459e3298632a077173481d51658d3a1a5a8b1c04f21c1119e3268de4870f0da41c384670c1a18442a29141056d0e1e3be87810f1e1ca41c3515d8c1e0ae28acc369227714a429f50578c061814892503b86ce161429f50198afe40643c785410c02183c32c87470571406639287cb0572181432c4f938b8e077c15c87250e4e1e3c3bf85410c1a119222fc60d08be15127b8c7b30bf937060c7818d00aa02d26a1c3d5081524b63a0877107e124ae329848c923742fc3cb8dc1056d1f663ec905691a7175c05782589157024c5d748a9850617e2453c63b1ee120de74f88339fda0e6c7f745eb858e17ac419864b0bd520ce34d886d0cda12ec2cc45eb8b2e234c04082c70126023c41b88a70bd617542dc882b04b2096c2db85250b8e0a0c0ec85db0bf222bc2a045eb905e034406788330bd6177482148a79152234c04082c701a2033c04988a7202a40ec32c87c50f3622ac2f5892b0b4e410a455c093011e17542dc891b04b614942e381d90a81229e46980cf005a082404082c701a236f445585eb125a171c45348ab819e00b41048dbd1156410a496c8ab011e1754453825904b60a0c0ec85f9214e22be3cb87b49157024c2ed85dd1a8622aa41bc8d3019e00b410482c7125a22bc41b8dbd83ea3fda6a1c5d50b6d234e163856f1a86234c4368dbd125a15ec41b48d39a86234c6dec58d0aee20ba469cd4311a6192c41b48d38ade163c2bd892d11a636ee34d81b69a87350c3248d611995350e6a18d618afe16344154d43858e15bc4368ccb906e160c49148bd8c76211a44bc64910db1a6c33548478e7e207e85f82b484831d3c30484648103090443688c1058e225c32290ed103e0c3489d86450c6a211c6de80910f8a1f0c395874f0cee182c33a8dbb1a86358416282690396067c07e8080903f09041638897108e43b406780c3005a22f440f48bf999601e245ec28904120a6c7c98fe505824062436c241112e0b1c34d890b10da192c3359159117e22f442380cf0186006c016881f053607ac14481dd03ea3ed28acc0d10186164c21e486d8d360b1c3f44241858e21b434e87e904822502436c24110da250283cc2431e3921b6163869b0c9643ac436866a9f6707742a34f7b812616dc06880cf01262ec27a5c4bb21d53a1664b83489217033c471c02d041121b61d9880b81a2030c21e47ef9bae227a3f4c4b921d509063f482410c6a19e4405890b0b9e1a0c39487ef1109202e34e82c7019e033419883449003024c047802f0036174c8ae47f38efe118a309c08f0056006c0488129032109163bf861284831fa40dd87f3048a09023f7c1e10e19091631a8679048a41e43e2874f0b9e202a122c5130c6a19e474284f701a2030c049808f0b7a17444719159081509060c582c70fe6191431a8679011e200424e87ef218a)) (q (ReplayFast.packedGroup 6 0x461c19844d7835e135a6adc557202d356625a8f8e8fd31a643f44d0d835e343248ec67f1e61239690483df089a0d5423f485d8aa20012426c60d09a120c60b584e08f5b12cc65d47758112022c6ae46e98dd20ada3b7c677120d1c4644987110b7a356c3b887750e2e1dbc3cb87ac904318ec33c87408f5b18ec2de87410c0e1eb4043808b10d2092c49347ad8f5a16f42ea8821117220c2125c1e1049520862ea891c903305ac82847ad8b7a1eb46ac89268f5b16f433a863b1ad11c4649385bd0e2220642ea85d711ca356429487ad0f2e22e441047118b7a022c04381e104961c4485f87170c760ad43058682903316f442685d310ba356429487ad0f2e22e440c524d85520b8a45cc1df1171492e2ba81dd0b9e380a924c275041d48fe080801d00660e0c9158380a47b0b2c106523b839a083291cc5c70a7d48ce3178568a047408c2da52278bfa418432e52118c620b9a906c34d071d479e07980b68d5f08ec0ba4005800a1aba8dbc425236b06d42885185839646128d8c05b025546a62df85c90b8e30fa8bec4ef08f542262c09088988b171c85385410a523112612c5810af2162c6434a2f984a15dc2c68a2e984b28c42bd8c24a2bf03d414e4e81a41a3a0286fd0891842163451650898b1e162c5344a2986d60da451444d78222135a026c04d076e45f268dc0ef1a35414622684de825b06bc096504b8c660d5c824c531006d411e1848330a067044426d90d2a04f1084919496f821243e24b2c5d30a660f4c2d9495da04e25bc4ae81df12c925be0ed81dd12dd409e4a1895303c22512812c02106aa469a80dc101059a04da2f4c64f0ac5179e2f380dd0bd1405e31086190c4e18b435b901184ea082a769c0f523693a6e2e6853e9ccf190c293916d0cb114762a891a880c314747338061028a01b403581471cf9398627c81928a3b489c030814500da01ac73386ab1cc21474654851f072a3b4c74d500589ea11fa7ffc0d701aa17b27efc44308c53eae2e385f69f53071c8d84f75822a21fa7b2ced905ed3cfe26c81728a43186c30a84968a3f147c29086969e27060c0be8f129cf301b424a80d701a6371c2884e6782720182730c061022a23ba4b8c3a51c25147603081450a391a9600c89708a3b01ac030806d027239e2236c08b03961a92030c39501ae0314030843c813b13d4225847e80c3399c2368f750a3a02740358f3f0a3e3984764806b0db60e5429080611c9a3d9434b406180d6148436d819d072a0394023869701ae0354062806b00c210e41f385d707ee3b44755841104d205e411e829b1d65398628e84b11cc13d9606b80c5080e10e2730c51d1eea11b41ca806b23ba39841cc8e690972167a79fc06b004a006431f812919453a6e1ca806d00d639dc1cc898f1d01399e236851d00de01ac8db8e5688db147404e84fb072a01bc7d48f3f074a399c7f78f6508da3ffa733cfa90a3a3a6c73392269f3304fc7cc4e678a42147c0368e670006491c34b446d8cce01b40128019025211b42ce8f278c9e125a74dce9b1e7e01047d4809d072a035c06a80c500da01847cc923f034e10e481983e70bae101c20880e91e4e40441348179047a0a6c80d4e9b9e7e0e947d4806d1d363eaa7d6c7cb0cb93ea61cd8f3f9eea01b47d4813f1e7d3ea691c851c9eeb1474012801921be48f49134ed9867e1a5a74dc51d0cce3dd2690c729057524463188625092d147604e84fb2115146632c837f8e8e0ada195c69d0a4502761ca8911244e48ec195851d07360e7c1bf8d21072a0e6c1cf837f013a000c74d80d701aa031476c843886ff0dfc28c904a9f4f072c3e04d219222489c91d832b1a4214727d1c5cf03c23e8615d8f2da282151a690c39507360e7c74d809d1a413a6e9278e169a430e7c1cd8003072a035c062806f00da018434b8ed31f463fec690923f01d6098c21c904903320f9c203840f1e5a3a6c80b4f2f84d2457a28ec32b247601b428e813f1f4d3b4e06b80c52495147619583a30a3a3b4a76cd08905353b4e036813f1f413a6e01d92488a3b03141ca80d70872489c488923b0656147428c809d0006493c20186968a3b02741ca90510746411c9268522813b035434e809d1d36147465a90249d371a7406a839f0a3a409a04ec39501ae0314037806d00c2009c0758e9b07360e7c76982190a3a412c7d68d0f08723f7c1f38405007e066404e8f2e9da714748024e9b827e01b428e8fa886ff00a400c847709e20dfa195d23b23ce0e5406b80c5065610e21e2c3e907890cae913923b2116484474d832a813b098c0e3824302f202741c486c7231207ea74dc06b19a233241cb8cc4865746e41f3851d0a320cac1ca80d5018a01b4035806124ae3b4c73e8e951d9a06640258697247e175c2038ed90536393c2078eb51d3603949288178a4af01b40359257028239e292bc06d00d60e5c92ac1411ced46c610991b09bff112c6ff5211a44e48ec8458403072a493c92a92111f1e0bda92ad255065701b419552558a324592922c06b248a1b4a736ce6d02823a5274dc06f00d6098c1308e9aa4a7434489a5251847a090c745524f8052006431f8382a49b00a400c840108ee0dfa925c4030871492611e81788d8b1b143685247804a006431f8128a48b035c037806b005245e403dc07b0dc1490e0b5924185520c2a91fc0d7018a) (q (ReplayFast.packedGroup 6 0x17e29d4c4550c654e9e20d9208a74b1e1426753a380b206429d0c12903194e6e145939aa73f046c84d539d82360aea9cdc28914394e661978306a72f19d464a42418a2e1e4c3bc8240a72b10841ef53938cea1d3a44fc11b113d444632785688e170a8c84d40178392005c3859110a7231294940538fa6b22e329c6c7710ef94e2e33a9358887f10fc862506fa0de424a634c6770cea31a29aec67526b94e266b38729056a182c3028d56a70f182c15a538598ae129c60a5383884a15b29c0c2a30c8a0b129bfc28b1bc14de69ba8304910b19143218b98910722144419378967b19dc33a8b3ca6fb18d48cb537b81220c1a9bcd375006e4dde0b38308a6eb0abc1588036a13718ec84d52a3a4124a8c24b53738cee19d463a4d678f9e359a958d2b108154dc61af80368fab1f543c29064a6df4d548ab536d86aa0f7a9b5c11524b14da62df85cb15bd2b3e2df8acea6cf1264240536583b60ad29b1c14d20c94d8627b934988964d229afc1b5060d13460a684d0a6bb19dc63b535b83b64b9a9acc645258d4c0e33b9302a6af0d541f1528b88964a2a9aac6451735496692c85ff0c16455a90bd06b0f8a183c90b509183c215fc2e590911a6e4d4e3029200a4db49b432e4c3f83c230fa9a8c1df05754d3e57a85cf19194d3630582b6a677078499d534b83c2077c4e9528b896a4a2a9a4c4b508f1457685f915ca68f078498e53458ca214c4319534383c2077c4ed52598c6a49629a0c1e113a1358e31a8d62a67f126465d533d8c5e0c1299dc73f217e1e5c15c93290a891ba615181170dd2061299cc1dd13e14cde274844d08f2371c99ac355266701741c05331822a44d292cd2c70e7e181492c532f83b6296a996d2ef1ae14cae0ee89e8a6530d8408a847ea64f450c15d532585524c8e1918304a64313a4226931f80be016c23f531d8c7630fa98dc63d0cfe0aa43268632a633037c18e8304a62f18ec3a746b38d661962847c5c1211e44ea98ac5cf0e9d4c4e0f08a9aa62344ec3f9c7f30f414c3e0f081df13954c3684e913aa61708242b453098cfe41d2983c05f07054c160ef8386a607110c874530186d636fa97fc1dd20d54a0608d9280a5fb12745c352fb83c24afa97cc1db1489456607a9158a247448c23552d5a5aa1e8297bc1df13b94bd632682eb05c546b6293864323591aa615186470d51433618690cca5e7077c4e752f183ba2792977d14105754bb62c38a4ca5d7136c31950e98c7243a22b9c6430ae54ba60f092e785460ad2972c4611ae134866908682a5c74b7463f52e183c20aea6edc5c125c130fe6ed868295d70aa418c830a959f2bac2e785cd159d2bae57585d1187d4b862e285c315954b7e211856ca5bb127408e9280a5b7015c05952d9a2820ae296bc49d2503415c94052d58efe11aa3a3c7470cad4b4e0ec82b4a5a3116c0b784dea59f106c1ef45738ae61962966c7270e521dfc341860908d14b2e2e68e66a593480c23452c78c76355a6ebcdd708d54b1633f82a91c4d4b0e154832506094b0618281ad02e54afe33a85290b824af684e8540a57702b412c52b98c9e18ca95bc41b08794ad693690c4a567024c82e847908f60d5408f8036a563106c70f52af8376262a956c4ab095a306a955c0db065d35de27a837b1aed4aa60818122a54f18d431b8b4ca54b018446c48d580c22352951c0db026d4a8624e927b8b8e49ea94fc033004204a294ec2a305714a6e21780dea533046c15b52978c7a1a6434b529588aa00da32dc11b0cb535462e08d50a527058c0c752918c9e1232947c64f0ad94a3625c928b8c96123287dc6790c7643ea944c469250f1dfc3d052858c5a18842465283835604240b95281a18a488e3e287210ef2488a93fc61108c949f624c9124a437486c32e527b8afe465a93cc7c50cb93d063a7873f0f8a42fc7a08658a4ef149c2b885c72219430e8618468a4eb375c23452738f561ecc2fb5271a17e0aea937c35b006618f433f864b092e46441548136a4db48843e2526b806e0ac4934c4570c65118e2218d4d2186118a933c62d092d499622b81331b5d498e6df87c4a4c3115c089525f804207b292ec57f20d5431e14a825c9c0318f47004d5d9aba431c386525b8bba3182731ce6320bd496685f82b6a4af183c180487580c221d2928c49b093a3082927c28f1bc149163e28656a47b1ca48e348cd80c223326d3c6371b4d429e2c090a69b4f19d42e08da6a4471194901c611056d359633c8d649b4f14a46d34c8b8b8e322a8cbd1ef0cb9461e3228b02961719e433a8b0aa2ef15c4901516989e645da356c1a10d59399e2b98e66a0331a448874dbd8b8e40622bec57d1b7934ce0d38d329173171c45c446d80ce11b28acc275236545160d19196a14f17048ac4d4389d6350a842c63f22d10e4620b83908f7f09ac3df5027825e488a3ddc40f0f7514060d485008f7301a43dc501789de4512418c4ed1061206627488189f1f074c91e4f3f835e409a798c1af1e7d39e643f8e78900313c44004d718b8242120aac0f502a935a62b890a699ff06d43ee495789da35c23d4c10919fd1b8607989568d9f038c3d441778cfa19fc0bb80330cf6448406d8e1f035a010a07ec67f0cf6035401280d321aa364c036806b0d5613fc07e86db005219f406b8e1f0dc2103c922806f0d9e098c0cf804301da) (ReplayFast.packedGroup 6 0x4e240ed8a6a87ff1fbc1ff8c8e90ab045438547ef91ca32044728ae505620abc15086310fde13dc6348a9b093211ec23c811502420d844418d7110aa215c01b84ad06e22b0a441c7ef15ca18c427b8a9b093211ec090847918d223941578883095a0dc45904a9b95364a846344a9b95ca239463482a915fe19149f947ef95be2a6c4728ae505522de454d87ef11ca2b4a5bcc5c10cea376c9a38b7895bf1fbc4728ae505522a1457f864525d92a6e3f788e515ca0aa454d85c10cea4e3a54dd0710fdd239657282b1055e18c41ff92e526b213dc472849908f611e409084ab126e24d401b84a906e230a2472cae525ca4d6499d938b11ca0aa415093db0c6e359c39482b503c22b7c54d48e589ee0aa4150863102d63664271842111ca04549b7538ba6764d6427b92e515ca18c41ff934f15e64e5c9ec535995ca0aa4972933b26b22bd49ae85cf268e2e6a99dd2e516ad35c60f092d91ae14a8657282a905424a8499d8a9ea543170433a92a0a0e32b941549070a5474eb49515359a7c22b92972d2e518d14cee2e0938aa5cb12ac97250718b8219d431b9070a5cb19d493d52a18c6e4f22634d2a10fde2b94150863107fe2bdc27b8c68a5430ffc5ac4c698a52170433a86372675239627b847f03220ff44724ae5a5ca13dc9ac92a127aa4fe46348ae50b9e4fda3eac6750fa94fe695093f915d14fee2c284ad211e4ca48ab53f9a5ca112c2e0867526b213dc9ec5353a6a615029fbc44b27b14fd63278633209314bc82452e5a54232043f7935925424b926edc5c10cea18dc0f0873f217e1e5c6ed53f38b8219d431b8d56a5cb170433a863718ae2ba439f90bf0f2e4b92976d2ed13d12b4e2528ad2a7db0dcc23f5359a5422d1a4c1c05f13052a6e9ac8a9aa6d3173c9ec52ed8a52170497652a1a7da12ac950867727da49ee31b927aa0e341c45814fad9f5a1502950d2a108960c240b5935d27e613dc9b493d915c14fce184816b167d48069008d70a7db0ffc3f793f327d94f6631b93d8a7e719dc22584f7269e18dc9f98b58a7b307849ec873ea7e71cfc9a193d98f2e42fc15d82b5022a183c9ec847ea7df11e41b0932ca7db0ffc184816b18f14fae2598da2a5ff017c18b52ed8b0e4bfa950c7ef0c6a4f549ae92a125d94fa62c389dca5db18d456d8c6516764bb497d47ef87fe323c1ff8c8307fe1fbc57b532ba7d21e223f7c7ef07fe4d3c1508637272e4f245ac47efa6560ffc9a793d50c6e4e5c5ac87ef18f14fa63bd889ea5d32d649748b9ca7c313b40b582b127714f560b58308a7431154713534f8b9e1704579532b87fe319a972c6370b9e078497092e527114c7631785e8a0ab22e44ed474d8e9a1b0a7d6c78f1f59376e6b88bf188c20aea5a1ccc308d1243e1b48c0c921b0dac1b48c08908f1e8c382905487ff211c1ff8c7e908f0ffc31b8ddb15ca173c5a181e117e238545c582a3121a243c6348846921f385433f816b09da255c229850d0a1e054418482b1026e4e82486c3ff1bb62d0c5f88e1517162b940f085cf121a31a41518637108d24365f883ff1bb605ac85d890d121e255c8c0850f01be41b618d830697e34f541ff8ddb17e22b945a18c6903c2173c31b931d20da2e2a6edc3ff26562a1429485c10cea18dc6ed532b87fe4d3c0f0932aa69f18dc95f858314c5376e3a0878f1172274a601c0ab1cc1207e3cb8d6887ff207c646881f1806385434d863d0cea376c1ff8b4f0c761cfc3bd8c6f172a0a8c44f909b18be045427b93e487ff18f4601869b1bb619d440f8e1502d613b44ab8453061245ac286850f09c60a84158813727420ffc0c8811521362d3a61fc2a32531207e9f4935d0c6e300c70a93eb103e4d3c57a8c3f1735207e34d85c127c2170431b873f217e1dec9f693ef0546207c9f8c1e125ed4fbe44f8b82a7db2b8462881e127394fae31b869b16ae2a3c59f85c127c22cec4f8849f03ba4c0c95f83690ade06dc59253e99806385434d863d02d613b44ab845322d6143428784e306120ac409b93a107fe063a6edc5bd2612376a9a0c1df26813e4e2c18f928ec7162403b87631f654f9e8a088b8a7cb12d46d153e38b2606da9d0c64b07be124c01084b527414bde97b8a8ea7c3192c31b84f7096a4d2433483610ade4c32601cc0303822fea93fc49f02361cfc84d877b24fd41b61548305061a41b29eec28f27b91fbe08d87eea7bf12ec33753dd8b0617e2601c1c10c6e2af46018b1b25f6160c51353db8b7e4d3a9ecc3610a894f5e2ee8b52a7ab05ac27693d512ae114c28684e306120f7c158802106aa06349a48128a7ab13b40b590f708a6351c8ef83d106124dd4055818ea61b19d498653d39aee0dcc9ba53d1a2823cda56fc6770cea2b7a9e7c2a3279b07849e5d2011e6d1d263a48336a53722bc2fe4c6b8cee19d46354a2b8b02160c51545538a56191c2ee81f50aa5109e213929aa2eb45d42d4528788d24a1c89d53c983c2211a1f5c3bf07d54f1e60b8adf023607841c353c582361c2a9e1cdbf0ec20e9a3b1c7a10ec60e9a9e0c3bf06d6118c0a68308a77f18dc97d4ab385da3d2a50dcab303ba286a9dec637257d4eee9438546a77306340c793b780aa04a29dac27d2331228e15188a28e931ad43a453b381b610da9d8c4a316414ebe145828914310d7e22a835ea75b108490453ab8512)))) (q (q (ReplayFast.packedGroup 6 0x126434e8523164210b4422912f0f0a16142508b3b119a10a418d830505424f3456d478587fe13cc24c869d0a462f6c590842d108a44bc42f83050542187498484071a4e04542bf8785279a2b1a42fc42d06362364214484187fe0e1c24c876327b610b44228bdb10be4d7446a8c6315e62d546148581108123561ff84f309321a742918bdb164213ec2168845225e18dc33f92970c96101c334818f1a4e23542b7814d022a10a418d8347050624d45158a8b09462b5a545c1e117c61c943c787031a6e0da41d1822b149128ae2518b36926b4d74608906f182d217e1ff84f3070e12643b1869d0a462f6c9ed84fb085a211442f89350c3a319c9848c79080e110c0c78d27185a053408a836913db430c267493587fe2f6c1848c67029a31e42218c2d099e1e243cb90a690bf0ffc27984990d3a148c5ed8b21085a2114897867f252e192c2038669031e349c2b78167022a04a400c842906360c14150878514564f342518ac68f0b2cfc59d8443250e0da45924763870e12643b18785055241f41ff8653061247f463a4785a7b61d8c3c2893515ae217c9ae863715161cfc85f89d902364d4249ac3870f0a24d46328b5703c242442308dbc926b0ffc1c3876310be4d749ed86530f0a31944f682a920fa2b0449a92c318952b069ed8387093218dc1ff86990cd215bc9bf49ed893218dc58b8c0103c21a64334856f0e7e427c85f8bf08f0b4f6c1c3878513da1294294857f1676078492e860527951e16294876327b60e1c42f935d0c6e0ffc3c28ac10ca6126434c86690ade18dc97b92be8f0b2b3c1c3876327b6194c42f935d07fe2c7c42f935d0c6e1d043c783ff214e1e1258fc4990c6e1a64334856f25f64dfc58d4ae58d6a416a567cc6918cd2afe0f0932690bf0aa49ea4763870e0ffc3b1842d10be12b4563485f870e1d8c42f83ff085a2afc2568c2a957f0ffc24c842d09e62afc0f0887f089604549f74abf895a2c9242fc763070e217c4f6c4a515b5217e3b1838727b6217c2528c6490bf12942bf8b1e90af12942568abe8ec74f6c6b38af7272e18dc3b1484987ee1a5a420c1e121290e1e1ff84f30cfe0e1c31f88410d3a1a5c42485d890973cb415a484987fe0e1c42084b1108b19fc1ff84f30c7e1a7434b8403197521061c38b7918160ffc279863115ca11e423d88410caa0aa417882af024207bc7ec81e1108a2b3c9b5484585520a8431883ff09e60dd4422884910ad2116422884b10be19149fd4875892632ac2464841870e2de460583ff09e618c457284790caa0aa423d82f1055e04840f78fd9108221d456783610c7e18dc33f85d90d2e27b42bf865d0f8a1e6c29f8601167921d61ba887510ad21060478841202608fc7944d578a5240ea59ecb3d1aad302e5bc863727b6302c9ea935d232d31d60b18c4ba64610a2605c57f16f12126030884897c70adc15d82a326252e060b584e296f32de45728387192a0ffc279887f0896045423c8b5906c24d0c9964b7987fe13cc33f92970bb20e1c201934895cb0e1c25883fe95070324063832e94fb0bdc17348838a5216a21c3c883070e4d7493d488397b60ffa218c36b11050e1e5418387269e18741ff84f30cfe10c42ec869713da319c63c930306d6313a4f6c3ff0d3a0aa431884f302d6366427185070a0a0f7c0c793990042032405a443187fe2f6c9a782a9086231e498183690f0b10b461647638d061ca49744431a6e64d3c56c8b39268e2e021c3c3ff09e619fc94b85d907fe13cc33f92970b7a1a641588bdb09720e1c3b18ae5085a148c0a681e90862101c27d80831a4e04543c28b79278d1e166088ad71492078403b8e948ec72cdc545842d13da1d8c591438787fe1a6431284b90cd215bc5ed84f30cfe4a5c2de82b105422b942168523029a101c27d8d27022a1e1451593cd070d28ae5158ada8f0b2cec59f84430f0a29f256fc1e125e528ae0f082b514564f4253ecadf14f92c7e59d93cf17052a0e31b83ff15062c7c5ed8be326e6302c6258c7506d63f7c3bd8acf0e7d302e5418b1f17c60ffc5ed8c0a97c72a0c58f8c6697b7140c4ab4b1f87fe13cc33f85d9252d2a0e1ff8a83269e4f545ed8b1f18c52f6e9ea934f07fe319c2168c7908862b7c6164b1f98ea4c0c1b4842d18512b0654687410f1e4152541d37720fa0ffc279867f252e1a6425c8a830a46142421884071cc204a400c931906360c12541c3ff0d32192c25c86690ade19fc27993db252e4f549ae8be3150610b42038e61022a2b045628a8b260a2762560c63726fe2f6a541c3ff03d219fc27982990d32192c25c86690ade4f6c94b842d080e100c291818f1cc213ec0a681151ae20e1e1c38443163d0e1e5418ac126820e1a6b8c7851ae20da460c4d71a1723f723c2c4430f092f6e5118bdb0ec70da43b14d679efa0ffa58fd31108ca0da43bb93a515811e16988846506d21df43bb878f0f0a3cdc26781e1163d2f8e1ff84b918d22f8c56b828b053207a452481dd1f9931a61ff86990c9612e4334856f15b618dc95f92fb25e1302e63c93c1189d2de62218d87099d2c860b1935e9537192454d4ae587fe13cc9dc4adf86d216049884a9b8d32130c472c5930cd1220e1b48c0a885310c421480de90af18c49e947ef89ee11ea1ffc7ef18fe1fbc64683ff0fde215c2e28aee90af12ac31a8b4f15de) (q (ReplayFast.packedGroup 6 0x3d247784f0b9e163b925aec5ed16ba17ba7a7cef502fe3d427a6c17f1e993d260bf8f4e9e1705fc7a447cd9dde3b947788417038e0d341cb87cc990f05f47854a6d9f36321c534857114d92d360ed81dd1699418683085fc9f3716342bf857714c929de53b8b0103b62a6253bc1df03ba29da643c5830af6321a7cac92310ca078444748e391c6037a73acf9b1ce939ce739814b027e3e52739d40d1ce53e16736814b1f0950360a08eb49f37052c09f8f9aa81700bc1c05409a132343aa03c5e50b695016277887f08ea1a742918503020206cc655805d012a50140c78122a80b385405e4ed59daa132c768519d88424672a01c4c702e550062ab8632a7ff0e040198122a7fb09bc3b253fb818e036c21c536d88364db29fbc01d27ed0bfe15382fea5ef38541794f399e724bdc72d53f98ba638929fbc03307012de601a803316f11d0e09c8eea8d971d0c3654ced81ee33b29f9c05103d94fbe2ea8b36935b26b40e0898ca7c303dc1db843d0ed210d420d840aa7bf4e24107810d01b204da9ecc04f02512fce6a5838d001f003c00a87c0936726cc5f981bb132526ce0e081b913654f5613c923521014f4e1ea8d46a6a709f41075217a42e18049a95217a42e19620f7c05f03dd4f4634c92a6a79f192c9ef50e58afe171c31b90e50c0217fc95e435d8c5a137c271835d27294f2621083dca78f2b6424f8ae695a712ac56953c18cf6174c70053b3a0ba11e29d4c3db09b94dae22b8492a4e714a43c7936b0a8116a693985a8a12f425c24653a580be3f0a6f7c3f91bdd4e6634c84c30cd1302e0388a2b18154e3e2a8854d206d4e2e0c381729a0b018c68253898d6e083294cc08f04aa206a118c0f700d606d41185281881e0d441c551dd834e04c279cc145027e3ce2828c4e920a13e1609f8f84a18b03ac03c508b83be45da73cc52d26b11f662e487d8927b05ac318830a925f047489a4925854a0bfa470c4ab2675224607e869686ff0dfc325893c86ff193c49790c511224a9432980d701a612cc5d6908b1cf2144408a8df106c24774151892511c20dfc2b94925a59624928eec89925962292862c91523ba4314036806b004a006425581291e854776862864b122a01b403588f123ba127c7a150c58c9624f444884990ca64314940889aa18b0a8c47b8641093243143e28721253141868308658a70b01bc036937f8c5e188417353739d3e154475e536f854e0c3c162536b83b2095a976c06f00da1944976862f05d14d7e99e93598baa16d29a7c6510ad94a9e325934e964302bc59048838b82220a5c0c4ed170144ee2e0913a9a87174c6a1519789ce465a545c4ed151537c62748df0a13f18ec95350258cfe427a1adc35b204945262a890af229207fa3e6c5510f9a147298ac6372629375e31c8dd6a1c718dc8715351852a0a4c06f534f897219a29a3c04f00fd4d0e08e91c6a677045c8ab50c78146431a996c05321c135260488d48a647023c049840aa633024404984e2a62704cc249531182660b9a689cc4b1a254c163188daca607188c3128112a5f7024406680cf19364dea58fc4ed163d4bde0a281391ce54bce2b08632a5e3110c2344b1f963e138c68c81af01bd4bb6328856888a3113422890d29e6f13dc79b8036a5d3064c0c781031c694b9615690d2a0ab415460252bf806e059c18346d18da21442934c1670225478e32993a8985f12ac6174247845a091a8cbc5031add3cee79d91e31cb9221e2c891968a2b221c2d540bb8da602ec28a50a784760cda83cc6790cea2f5a5e4c6770cf22f22806c64f24d13f0680690791f81403e869818e9f87024c8534f25836a0c2a78ccf19201e3c9411f8fcc9e333c6411d82431e413c6678c823d1f854a8606180cf052d497617b82e2951705a4545516788a6459a6aac6971aaa063a8e0c15109c1444e13c85b48da3031c9d940bb817608f436850c1835a434a85cc0fd031e064c048909f020642b402e8043214f0d5401b4f439cfa399409f8f429cfb04e40a28e7c8467169c119509f806a00c433e90d32226036c84ad179008542461ad83dca0e33b0480e82191fe541be8f9908aa0b709ec105505597b20c3c5ce5013a72a138a7bec16509bd3cde08f816703193cb63288c4b0c653ca65038a15061e289a6edc1db1ab92f1e5e38e8f23823eda6ccc1db044d361e0ed870c9ae306d424a4d678192031c1964d65859a124a689c65324d1312e1558c4a901b01644064c75891231a6242863298c7114c58f4c17a18219725e3cc17178d312e156803698530bdc1894c17843e084c74f4c119d86302e80f82191fed3006761813f1f392f8e27b905d006e047c23d4bdb97c62f6c9c247d3a36e14440d987d297e318ec6b24be3985a319c24d8c8297b7128424e8c1e978f3f948e08eae96f30acc1ab4b5580ba04a259ec1351b5d2cde2799296964704140838632945728ac7f2821d1d5d090631c8240964313e46894b1f89da137258bc103031d2bce319810b09252b3e152849d24352b16051818e9583037c05191689517116c26f4a2b8436089474f493583ea2be23dbc28f0f6d23561798340919b0c6c5e3485f8baa19ec422c4f322c92106051829504b11e162518c188ec71d8c70a83ff070e12643b193db085a21144208bdb26ba1e1442f84a118c9217e5628b6b268e2c8a3c2c3ff09e6) (ReplayFast.packedGroup 6 0x8e6b0802291cf12f48be48c1811e1f82266c3bf0b8645d4266486d8cfa034406680930122470241ec68f1a911ac6047868d04b50f162ea88aa852f175c83a4023878a033c0618ccb10da008c14e9146804720f4011886d0186033c14b8223044a018c049808f010a006c016809103ce23047e28fcb1f5e3f2478a8fbf04160b54167840f06a20e8407185491f023f1c1c6819f04d61ac246bd11b1e8d008e43682ed0045230606780c3003600b414b81e7109d008e01180cd01a2030c06788e310da15bc06780c3053a302c41e486d8ade483c43682c7112e17aa436c023019a034406180cf0ade483c471801b005a02449bd90470c4a21b419c914703ce20f4427c21d044a088c7da482b81222faa40dcf0f1f35205631292328f733b8c29d8eee878b0f14061801b21190f161e2882b126515ae06880cf0126213a1e2c0cf019a02443dc83c50c4a194482343c5902a23041e2812f0ade15ac93385628ad715bc40d87b9019e00b4a10856a903703440678d06902b024c0488ea10f72205433e80d1019a030c049809119b1205604980910ade139c27186230c5a18c42b185690ad73a4c06880cf012615bc5d8868d0cd6332a1e2c549102a15ac40d88c10fee131c0498e7b06a2103c0478e47005e006c04884530726351c3ab838524260f1473b48c190360344066856f0a222304327882f0a36248c46b88e6905f112c258849290371ee440a80d1019e0334047802f003602442b7848b090e206c28888c10a26248c482882f11ae239c22e84791b460e048f0839511e6393ca028c9a91e7024c2578783224e4a0475f48d78b0210b446b48e791e6248c40a802f003615bc1c288e707760dac46b839d1d9920be34a84f109de22ac4178936903703440618093005e006c04887f7232e351c1c283bb086d15ae2b5856f0f720334015813701a2033c32882df1a0d15ae2a48815012602447358e7f1cf6132c20a83510ad639fc0498e7b012239ac265890310362412481c0931cf6023c72380d1018600bc00d83e707d239dc1c08a9b08751ee63dc8cca9183034406693d10a211ee62b787b90c920344067890b1a0d1ee604892410ade483c460801b005a07b40488929118e20f444a81df0f71230600d802d03da023c7258ea91d2208fc4608e91019e030c110829d1d61230606780c3053a4a623dcce8305f63a2a0abc7b902ae451240dc0930122206c270482f91e6248c049802f0036239c1c2836b077e3b2a40dc0d10186139c66a48158ade20bc40d8ebd102a1a544558902902b230498c890501223a1c764864f102a033c016907d0c5e0aa49854903920624da460c0cf019a0244311862d0c6215a446080911d0e3aac763830b1c993a4e06780cd012223061679046902b23040a9912f1029393617d88c092073aac0498ed10b4e3b5c06880cf1761206e0488e871d56024c76886db01a2033c066856f0c92206c335868d0d1e1a644558bb102a23b5c76a84e11205206e04780cf0186006c016856f28ae483c0f68e932232023c7268eab047e4a8440d82211d65515e32480cf005a02442b782090ad218bc18482c6905f20bc415c5710af620aa764c9230db603440668093005e006c048945702a2144427587f711ce0e14479836b1d91515e0488e8701263b544828ea188a61392481c5a7120520be41780cf003600b41058ea1042e07b474954558cea170c3a75453814e175c12d545184ee0c240d680dea83f161ca0f43cd879a141426e544f852610a2a26c9012897096ca24c0f10165511e1b5913aa88b01cc1a4501984fe16d2040c61d005a006c047907d203202029a5c5cd242d07f60e3821503f92d064dd81df12b52a1632290d125cd27a64f48b4103ba2a12997d34b265e2b8aa21c60f0569510631e8596a87f18f42cf4a8183ba2a02a1ec16b15d550ee0ef90a18b8e151c3d18729270e4282a1cc5db26b150de2e39216a86b0fe4079841b087150ce2e79424a863071c13181faa85f00540fd542d87fa0e12986c527221931562e0930c936326c408e8c54a4a331749288c7c98371284a164c0f98364944607542d894e314a4d1c9a3023625caa15c63d14d950a632882e8860308b41804d99a3d636623a9c7530e3d509e1879133066d49ce1419272999f18fc667412d9a8e04b426e542583c2485aa11cdbf2489260600f8980a8430b641045411a822368aa0fc1df242d4a6e33b873e9a27344c01b4fe9a536151a418c3d510613c960d78f249f77114c8484ea59f763a9474b4fbb9f76086410a8fce9f773eec10f8fe8931319944c44b51851e273a38dca89161208b45a84335866a099438d541d890a4662a0dc035005a009c00f9378a83318fc33e84e90d2d3ece1b38fb2a767139c27981728ea313dc9d9436f869e0f1c3a8836e94f32a9c53c81df1391505e84a8355008550562258da308f20174623541390fe13bc258941180ba11e2975c67f25d60c22484c64512113cc62ea8307060a18bc0878f310b7148662129218a81f040c08384dea81b13dc23f4c878306321a783c18302fa3c1a42ec41710b9414e8298fdb203e084c7fb5053a0a6088410b8fe4a0a73f1410d8fb6a09f13d4240504d8c721d3a801c699097e19a2800c57f26193ff67fe9001209a15448294ffda09e3ff42a59002a09f153c2a6904e9e1b05f40c18f0c9f37))) (q (ReplayFast.packedGroup 6 0x5477681e51dca042477080bf00560f2420e8ef11df63bdc2a881a31d41132e00a8eed03ca3b94084810d0722107420d84e50df6132c3acc0e91c89132e770841b1de6107477b84cb1df603b477487591cfe159a3accee51de2154452946fb9d3a3ba4280ccc71dd500560848ee101f60054280913d0df610942118ef71de6451417d8ee68df7140489e80150722042477081e51dca0434085802b19ca338437d85490aaa3bc477c87591dce068405f80fb0066072c17d8ea11e5e057c20786f7098e3bcc8b08e1f0b4208da3acc001043608747748eb31c891bee2f780148a0300540848ee10342022405f81e51dca019c1c886fd00560094000840d01be07fc77b86fb07c203dc7748e45043217bc2a48f2f1dcd0e46012802b000203848d2401582123b840f28ee5004a00ac0008efb002a038406f841d08363bc477b8ef3099642bc3ac8500802b3bec0848ee1034207947728067011202fc789915122963bc42a88c8707220e4c7778395002a1f0499680771c89079675481e49d0733846728e831df6105c2a480890c9e18cc2ab8ef907423a2c8a74dd381ee3b2a0f2c031041102fe05f825f0062082405f81e51df609cc7cb41e5883e02fc12f8025005600c400080df1dce09ac776820b03ca374a741c55f25e532c6658914499c7066c7764cdf8a06434a64bc3b31d7d25f610c90c492bf09fc07a91d28faf09e48d241c59dce0714119c26d04651c6607b80828ac343fc8c243ad80823bba0bac39507720ebc77c895f1ddd02fe1348ee48003158477280011c8a1c6477c80bf1dd23a0c1d68ef502ea050476f4175817e3ba40008e4502ea1c6477c85611dca06c40398eed1dc609bc0e3876503f50eb605f8ee9000239141da84d282eb1bfc3af81750e323be40008e450ac23b941ca83ad1de23bbc2a7920c817f1c6477c80011c8a158477281950436098c0768175072a0eb47788eef0a9e0d345f9897d017d1d962a78ef082eb00040ba8e448e33000472283b702eb031c04140018fae04fc76f80e903563b8404481b31dee1584772826f1e8e3be4033819519ca337c6718ce100023afc77d8ef1082a1d9438c8c971dd208640ba85cb222d325e1d993fb01b6031c21e8c970bae147a7a3c0e91e8e1584772821d032a3bc42a783a117e609bc3ebc7d71dd93e6e1f984389e8f3d1c77b81ff882a3bc205fc0bf0ac23b942a7841503fe3bdc0d981b51dbe0b047764f4783663df23ebc1b11ef915863eb85611c8a3aa47a345618fae03646728ce100023afc77d8eeb05aa083c2b0941c9f2f3a9477647d79dbe1f5c7654f7d827e3b7a7a7cee71dc63ba412a823b13913d1e06380d9236535c60d88d708eb31d643ad40019d7e000477c80d919ca338409f8edf1dd63d1c77282d5041e08242ae84850d6d3d1e789813f1dbe3bc4074819500c606c4776827303563b8404491512312452c78a8391072601dca174f158aa23bc2000ceeb1e2615bc2ed80d900023b9409f8edf05aa082410781d50bd13c4e20b8ef080030874138819501d200041d08ef09e1f0af41044ed780463b9c130826d1dd23bec07c841f06a51f5e3eb8ede9dab238c77347d799da050477a42018dfe1d7c906400d834a0194160800b22a244a48c480110401002e005800d0fad3b462a483951de201a48e14e1984be09d413b8ee51dda072c16082010dba1f2269dc19903361bce76f82df1dd907960f280f71c8907960e481d91de2156c77c854901c2032c01f83a1044601e469d86b90d763bcc35380f90de63ba411d8e1903ca16843dc835507e60f7a765c13f1c893b2609f8ec7826e3b7a75fc14b1de9374e7758dd31dc53ace03580f501bd3ac61cf851b1de9238e045826b22a109a61348ee6840b121c77a41d3839a096c2ea85d70d2a074c1848255040a081c01a803100de064c0b980f9259e34644714eab9dce3b8c7748255047608844ea4d61882a358477b4ea985aa3baa752c2cf1dd53a860458fa68ddf1bbc2f98ef89d3b086c10982191df23b8c3778e449d33154420b914b23120e3400a851c9d270fcc9b64e91842608ec3d34d61881e3bcc0498230917f0fcc77740018a9a3584000800d117d0e760d88137090e007477a839f073a3914551caa31df13a2e0cb87a91dc13a1e73f8ef91d07085c0398ee29cff03d473dc3b70105321e2a8834d082e0e4a2aac5590aa9314e25284ab18a5214e64388529cef2e545fd830f17a12f9682f8b9496332c6411f823b1e052c6677e823d1f0126465f28991023a2c62569cad3278d39ae09a8653092139362768f7c9c973e5c75d4d499a9237ca723c0590c7e391a095c05d0255391e1aa942c9ac309c410e91f49a93051c68e4d4799a2051c6514d0785ee36b266cccd91fb63fdc10a8ec299b3336410e82171d1d33667db82231d3d304618481ad060928ae5158c1089ab06bc26a912099ab085c10e8e98993718bc8234c0b83b2240250eca1d038206ec4a44a1d943a06e44a8486d8a2221b406f410f821e05c2427cea51936213c6058ea51936213c7464ccb93c24c3c50f4cbf8c9612d43344c9b9d4a088411182171d39302e10d8e88926f19e45d944d381ea020a1fdc3fb09a64672499c01f006a0e0a3eac5c30fa9248e22592b8923f047484d490b9e263d3a482c08f012232fa481c11724b123ce2de88ab123d) (q (ReplayFast.packedGroup 6 0x1f4770800b1dee136477984c702ae3b9477885510796169c773415f81ba002c77b80151dbe03ec05c80ed1dd20c4413c81311df63b9c36c921302bd055e03281571dce022c05f82751dd203b400a8edf04f63bb40d2801d027e391476890e082bf01f47708ef1098e13643dd8ef282af019413a8ee901da005476f827b1dda0694773808b03f101960058ef7002a3b7c012802b000210741d6400b8062002c772806504f63c3c0058ee500ca09ec00a8edf034e02fc07d815f02ae44a20afc03102e901960058ee50062057c03280ed1dd209d40bac1a30a92082a032ceed01f6005476f815f23ba44fc0d380651da9057e0058ee5057a005427d807d1dc204440188f270419002e00a8edf00160b040f28eec8017057c7748ef102ea3bec2a8819f002a3b7c0d380bf01f6068c005912883cb057c7748ef102ea3bec2a8819f00020af41ce8eea833f005476f80fb04ee3b9c77682c1058647720bac15702be3ba413c8391002a3b7c0d380bf01f644a409f8743058239144af8eec82bf005476f81a71de2019405f801d01da0b8472281570dae05043af8ef502ea43820abc08b1dcd044e2a88e9d001f352c007839280fb044c77681571dd201f400a8ef11dbe057c6b08eca82bf044c776802b02ae3ba403e8025000200540a68033003a057c15e833126ea49820afc089002a3b7c0cf81571dd203b411b411382ae044c774415782ae3bec00a8edf0056000413c828702ae107c77d411380fa03b40898ee5002a3b7c11780151dbe00940158001099501f607681571df6044c7728015029a4c0c76f819f1de202fc07d800104fe3bb477382c105f601f4272815f082a131c77b8d8108ae464a0abc1131dca005476f819f01123bc405f8551082e055c0f28ee901da0c9c0fd8e4505820e2477641e582ae3bc40898ee50aa2005476f8e191dcd055e77881131dca154400a8edf01f60094015800103ca081407080ed0346037c77482c1083a106c7768eeb1dee3bcc19c896702ad0816778841702263b942a880151dbe067c0448065017e473c36b90ff0ebe14747748e9d0409147600a8edf02263b940fd8eeb05823bb40f28001073907ee28e8ef083cb3bc420b81131dca154400a8edf033e022405f80fb057a44a40d1cef1002a3b7c07d80250056000407080df083a106c77b8d331de5044e0188113034603b48088ee88347053408981a30062079427241a39de2005401884171df609f40d18210822700c4089827b1d4a0822089c1131df207ec0768ee91cfe1d620fdc5491dda044c77c85570ab607ec7788efb0a3b105c272c0151dbe02240cf823781f602fc89441fb9de23bec20b80151dbe067c0448065017e03ec0198031057a08dc77480ed0412471436b80dd1dce44b43af82fb02be131c8118e1f1de60d441c94113829a005476f8025005600042b7811304fa07ec265c40d075b374c06f41fb802a05342b7811304fa0e4476f819f0112019405f86fd214a07ec3e44113a6064c742b1862d02250e7619c832e871309dc7748ee701da08647504311802a3b7c012802b00022edc07c8eed06a60b0477242e1802a3df2161c6dd23090a1e7598eca846f09d40fdc0311e1d07e605f80fb006244a40f2c2bd0419068e156926080fb1b9c03e870f0dc646240e582c10f7e07e41438310802b3bc400a81a31df609f47728ee70396007406482791dd20b840848ee104fe3bb417d810b0616079407d80311e9e07ec0af86e70e1e0b0a0fdc01d002a03240d18efb04fa3b9413c8ee905c23b9c11b81cb017e07ec8468e4500ce03b40f281091dc20224263839d0d76471420783891de625f483d83ac873b00540d18efb04f209fc085810906163b847768ee705f600740648ee904fa3b941708f4f039600c48b082c385861efa170c219211a391211bc01503463bec13e8ee500ce0424770827f1dda3b9c17d81cb04f23ba407681e501ba022405f80fb00661bdc8c49161225a454411b815f081e168417041a3873a1bdc00a81a31dd209d4772806702123b8477381cb03ca022405f8f13238a3bc428e8e8700ea39121cec1091dc200540d18ee904ee3bb477382fb04ea3b940e581e501ba02fc07d803322c244b411b815f0b42169c170c4c71c3e3bca0d1cef103463b9407682e11c8a00c4085810d073a3bac0848ee10216043405f803105aa3a0c106439d99ca33841128ef91dd60b54106855d28010b8600a80c91941068e74e80ed03463bdc20c82e0864f03b42a88fa90dde3b8a170c1e500ce04247708089017e45448a591cf21fe3bc42a88205a37a14720d1cf1301da00740d18e450be62a8a0d1c1e500ce04247708089017e454477881a31d31079608481971dc1068e1cf8204802b3bc400a8efb099600ac0128001064e037c07081e51dca04247708089017e154420b81971a9646fa00ac3270bde338467280010212042c08680151dda0e741708ef30a92068c77842e18b620b84319439d864e17b20d1c4cb00560094000832701be038400a8eed03ca3b940848ee1017e03ec20781a31dee065c04486a117e60af41ce41a380ce02240d186a10dfa0af489e8cb0899700ac0128001064e037c00a8eed03ca3b9474e8ee91dd60b4419c8a8285c30b848234327802a3bb40f28ee50212042c2658e9d1dd23bac18483268997132c773840d0196) (ReplayFast.packedGroup 6 0xdec80243438c0e41aa19ac6050c0231bc59f832794b2077c9f382b4862b45042a143118b8e507a170c0771d850b0e3a485f885830d5470f4287823235ea138c0330042048a134c41b07f24822131c1af21a508de15492e484671a741a2422f8c7a193434d920f21964bd417283431ab631a2110c5d70871086e2e385710a4e17dc457853e83ff03e484341fb85464cea0f8c72326b507962ea8e7904ae176c45441d383be298a0e5c5d50b7107166a18373035300dc29a81a787aa329a0afc5d30bae0ffa058c0f3016102ae27b80ab06f6102a0acc67f199d055e317862105c504c61bf906e8227049c79d40ed82064e2a05cc0ed035102de0c1833480cb1a3c0c9401580b23f0a007c5e70bde108c2dc4007811e001a005c3f9016d001e05592be800b0f3c2e98d288003069c7228f7d000a03e477881a71c8a3ba40008ee5000e3bdc2438ebe800f098c0d38e45043210540ce800501c204c40074001801600047548136800b3bc4003800b0002001415e8ec70332044a002c1a71c8a005407680651dca098c10c813103f602e477d800507363bbc77c91491de6106c0e541318aa204c2089c113000f103c20a8ef3000e3bda089c01500ca3b9413181a71c8a0864076800f022604c62a780b91df5001e20e81a71c8a001c1ca839b1d6222fc21b4007802a01947728263034e391410c80ed10ba3bec05c854f1dce3cbc37f91310ebe1ae41c7800712f901f60e68e2a80cb069c722800b0002055c76440159dd205640f28ef91de2005405c8efb026201f421c8065038a0f9c20b81a71c8a3b9c0af83f708063bcc77785a707360f1c90a838c838b0d441a68ef303963bba03ec1a700f905d621c8065087a175c8b2413182ea079477c80151de2069c72281c51de6072c777839b1de2079477c8015038a3bcc0e58eef069a02e477d841702b2069c7228063071a452c2808eed01d204c20e5c3ab1f3507160d38e4501d202340f280b91df609c47788417034e39140318501053208e46718ee7239e169c0e587e282eb268477240159de200540f281751dca069c72280e9081a037406b80d100c6000405c83e1083609a477d8ef71de6067404681f082eb45bc34a8175232a096a0bac1a702ae391200ac0dd002a0a6c20680dd034e3914031800b000208e40e2829d049e3b9c771808b039208547728eeb0672064c77680e90336055c13591cf24921c4c38781d30f7e05d20e2c0dd053a057e6728ce102bd005600a8ef082bf3b64775401583ca056420680dd01ae034400080b907c2106c77d829b1dee3bcc11c80151dca3b9c2d387a6802b0d440d38e4507261d5c3ad916123f2057c00a8f7c82bf0714389401582be005416f82731dd905660f2815903fe3b92102c5dd14e507fe05c8f151df505662a4815883cb069c72281e50a9207fc10d4159834e056472241ff8eca07960d38e4503ca01bc772821d105a3bac0f281ff01aa474a0ffc1a71c8a15bc005800125da3b220f2c1a71c8a079410e82231dca3b8c0ab919483cb07942b781ff0ace008c0d38e4500020d4c2068ef10836107476b8ef31dee08848ca8ee301d20812110c1a71c8a02341d0815f01d2453a0ffc1a71c8a07fc10dc1591dc9085e35b820a840b069c72283a1007e10341e141ff83ca3bec0d38e4504e21d64778841703f70e8400241e5804607ea0d3cef103463be40f28ee50a9e069c774821b21b23bbc1cc8ee704023cba0d3c1a71df6068c77c802300d607ee000800c83f3014c84641e5834e3bec0d18ef9004601ac000827d01ee46920d3c1a31df2069c2a58ef0834f068c77c90d919da3bd40d38ee503ca3b8c10b87cc83cb3bc420b81a31df243647778399069a0e343ae90ff034e3b943778ee91dce3a1c79741a783ca24c4778841703463be486c8eef07320d341c6875f00d23b9c13681f91a761b5c0768ee9219e069a0fccee703463be4924923b1dd2095477182210476275a0f2c1a31df2176c011806b0016159c0f28051039a00dc29785e883cb176c0d181a70acd06a61339150834f068c77c90d90f723b8c77884171dde0e641a6838d0eae458407b802300023b9c75581c906a609d420d8ef3053608e411941a5839a4fca0d1c3b70e31067e0298aa082eb05c4770415f834e06a43794159a492055e77582d51ef904c6773819b11c502e677c8eeb01723bd405fc3b3131d02e605c80f702ad02e620f8ef9000204c405c8ee904c63be405f8eeb01da107c0ac8ef50766199c21e859d0a36152477b8ef103fe067400741599df239ec0abc14b1c8902fe20f8001017e3a7477241319dca02fe13e855b22e502e677c841f19ca338407c8279017210e40328eeb01f232d476c85d7053502e673f807d992e3912032c43909e210f200ac2bd05be32d418a8eec801b03e43eb400b8066005476f8ef100fa3b84005840d082a103c77b8ef309b20f7479f842d0e323b2a005c06502ae3b9477880151dbe02fc0ac800b02be3bec2a8800d1dda09dc7748ee71d3a3cbc37f875f215e321c779907b1ddd002e06e81571dca002c77b8ef1002a3b7c07d80b901da3ba4188827902623bec77386df0aa215820afc1571dca005476f80bf01f609fc7768ee7034a0b046c2415982ae3b940058ef700fa3b8400a8edf017e03ec26c8ef3011a057c0ba8efb04fe3bb40d2815882eb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3132671c5c7188509ae137826b1fc50dfe1bf91fc99c3121c68b8d6e99ab317c97189ba998f503c4f64cb18b9a4c02487c559121d0fde27b83f6924718fc49142478b8a091a650c67f2171205634e88148a3b19ec28e4c9789ea4fb205dd12b01750f3627383cc990f023c8c645318a62501a634c67b27dd31460e881ee97e7106c6f74bdd89d235ca5dbc3b522c52d762259412817b06ac05e4177a1aa040c0bb868901fa02440199095032609dc9024b1f88a62c7a58cc5c127951f4e21287d2954718e49664aa18b8a4f32125c5cf0495294e27b92b2945f19f48b34a2d85564d12514c05b219127b6091812700ba37c24d3c05906aa0ff41c049a1867a1a5a311c623242125fe090811f209109ee13d820e92cf19743e2879b0f8e18d492c93290b39257e1b5849d28451e5e31a873f1ac61e5c300903a9263498c32e4921896a1594384490f87fe23f62eb930891ef0a0c1a348bf8bae4aec9ba48af89ee1eb2454cd630cae181c8b648978b26225a448cd0d0925221e2e485f690cf1a74702823290bb175c667484b815e20d6974825c850f18e4143482d8c9e112c246481589e6148a3f1c5d722d51f5e2e5873e8f9b074468747c9a20a1f123e0c1e11c051ef60f091768f77324c2ee8c948f733e7c09f8ec48f6b107c21e47858fa204da3bdc50f1c991d9631e864b1f7618ca3aec10b05651d6e27a84788de711d4379475980ba269a3a4ce9319f51d16249810110e9154e2bd85528e871ca49014723a5de380a37fd2ef1ad11bbe0ef92ef1171085e17282e704f6085a371cf8d027e3a7a338c4bf0ce11b2e147901e8d9312d486546c7822e1c2a353c6391af515962258da308f201741c0803306b20d542468493036643e409b901b008642122acc5d32611133e322848b8c6a47c2241c1df05b10db633c82a70f790cd62298d9a808f011c1b686cb01350b6631d87410d061e3c39482d88663173c0f0879b0e420b66a2185408463069c31693d283fb471c8a0913a83d718ec93f41c982ae159201cc0390c7e1a440e4827f036a1c8c0c78193020602440f584291e7e2d5420541eb80721a4413f8723031e064c21281eb1e7e2ec20f5c63f0d2209fc21285030e862ec201cc1c90dfe09fc0da8723031e00e40c990ad022a053421285db09f607ac198816b060646dc5d286d90c9e16f49fc8d0b0c66248c22084831f7603e42199219039607f46118c5f188608c463741fd8d3a04540fe92a70dc615bc16c84cf0f121e5c3bd8335182a30d45268fb315b50cd6234836b121d0b665708c510f0a3c620fec23503fa17dc3d987b50f0e1f1c26783350cb107f663c8c2d189e07f463342358b0215fc616423186ca27b20fec4cf06ce430a0f5c723031e00e40c98103063243040e486ff215a07ac5d28d0b22ce0b6440a41eb8ca61c8c0c780390326040c18c90c10a06136426b81c90dfe42b40488ba52432342c2aa82db0556124c0f58b551a860ecc21a41eb824211d49b841c984fe06d4391818f0326040c00c81c91b0205ac198865323e604a425992a483932e943918193248e00e434e8723018a22447ff85d51d0a1c8c0c780390d3a22440c981fd1ffe175485682310ab201b400c8339254a08d44178027003207ac0e44235820612f40944231818a1c8c2128e0123be2e947ff8a9b0ba610e20fecba504fe1094037864f16b900e613f81b50e46063c67f832d02d6059c0c991b70ca600e400c806d105e04a20e4c1c911ee219c2528f18839301b4035892110c620d40ee8f8480732e9437f8cff036a09fc19686530cfe0aa43a286911a1618cc391827f036a063c0488cff065a19fc0b381930dfe1d1415486912742038417c817b0906122c225823101f248642d08749006e00e402d81c9059e39d20e4c549057a1d640fe81c9027e050475641c9839208d43ef823d1ce508d609f8e88839308fc0e480990d9208d20fec6ef01321b1c36191890d4e07f43ef8e3f046907f67bf8e7103fa3e223acc7591dfe3bf47818e911e011d6609f81411c9d1d261038e35235d1d1613f81b50e46063c196816b236e33fc21281930cfe0aa404892190a5a42142dc84290e874a7c1ee472389da13cc8db46ff836a2d7c048818f225e13b46c046fd822e046c4bf46fb84e214dc85e918a8def0a94425412d889a0f54096847e8dbf156c9a942c188420b0236ec6dd0dbe28ea379c05d253e0e0a377c09516323dfc1218f908dcf025411e8fc08dc738d4093810311f91b7e85a86dd06ca28b236eca2921691b6634e916a8daf0c3c5ee46a188360f72208c4111c75169e0c780550319167639f86070a7d15861b59286820f041c94a455d8a12125228ec5d51c01141e2e685c31919132e02a80b287ef132c1fb84ef096a06ec64144cb87ee13bc26581bb190113960ef8587264d132e1fb84cb09ea139425984990b8614064818b2489cb12cc60644cb89d24d7426585bf09ea310c2c2849926f9132e274935d093206ec2e184ef0c6a221c53143f789d24d744e083f70966265a1fbc4b5138618d427a899d0b861264443895a8797037413c9022878f16e412d8423233d0f0e6128a2e875b141c726439d8ba6489218ac1df062a0aea1c9c49d1ac50e4602890e0871f175412d43898c761d12111c22320163f8410a8edc8447335475382231f790d4e1b58e9a86a3) (ReplayFast.packedGroup 6 0x9400c812902620ecc06b80d5018a01bc0358019004e10ec707829b1efd00a63f888c90d4a034c01480d5018a0a6c07e81e7111a046c752824f11e1079e07e806f00d6009c00c81e701aa031414d884f0ade0f7c3f287eb286620221efc11500de01ac013801903ce0354062829b109e15bc464869d068e063475a881d061a0c640a68147097a21bc60b892481fb009c00c81e701aa031414d88c9004a3a94127812901fa3ad2127c06d105d03f645a8f3481a723240698025276613bc2798aeb10261fac3fa87fd10521634252910280531fc4464824f01fa01bc036802922ca187430a924705d20ce4037806d00d63ce41ef8d39043232a21efc13f0272328a014c8c90fe21a9406b80d3005216f42ea85d707be17b41288e15102233ec8b4481190262024a0f87ea8bdb00a42eb80d70baa0f7c464869d0fe246e435280d300de01ac012884f0b2e17b41a3831910224ee467d90d2903b01ac0368e731f0a3d0c109813c902312f491645ed80de01ac42785970ade17542de8813101220443f5852903be36f47d68829093248b2127c7f111921a7407e806f00d6006401385ed107e207434b824f1e292076279881c907f0354062806f00d60064013829b03ce2f1a2f6c06f00da187430a82e6849f4e1406b80d500de01ac2ea824f0bda33649a785968fe33a8c45686a50fe22294464858d0d3a03f4036806b107e0bcc4778e75248e126425e82970cba226c44c8cb10f8920fe45285c70b1a210ca12886a8d4b20fc35282f290b3129408c8ea88d4b1a948dc8019004a05ec091806d00d6218c42c8f33027e3952431c17b105212f46d2485980322324012817b024603f4062806f00d6218c42c80b30bae459465182151a292166464802502f6034c42c8e1502e1216600c802502f6048c000806f00d62162431c17b01a60314037806b004a00649d984f10166000442ccf0b042a479241fc17b103b01ac03680250032048c79d46a58d4a05ec40e80d5018a0a6c036806b004a0064431921f10b1207606a80c5053620fc40e806d00d6009400c885985123e04746812302763cd241fc83f062221627abc67709153cd6037806b1ea6395410c8f569d6b0354062829b00da01ac75a8f389cb73d7c72d82151ead3ad6144883e9d473a8c15e82f29d4712dc036806b1ce9362e037813d1ecd23264648f7d1b163a8a6dcc4e91b713a8e8dc8f8b107201ac79a8e951d46473475a4f359e6a20e410c91cd1f113cd679a8f8b80da01ac0138f8b1a1e38127c5d1cd107201bc036806b1cdf39cc0a581411f0a084c7374f89907201bc7c481431f9a08547f34f8980de01b47c082151f153dfe0f3884e9efb20e4037806b01aa031414e91b9109d3d3e26383dc9e8f0c3c85390589d4701bc035821f04263a8a7a0c79b0e42510c45c4e8385463a0a797c0af0bae0972793c5c70ae23c9a4afc5cd12bd0dfe259837e9e4f149c88548c9919201b40358f27096639d2793c06d00d6009400c81291e7523264778025003204a403088c900da01ac2588e749e3311d45aa4f1583da2f1a789c5bf0bba17da1b7c36f1a993c4610f8ea29e1f149c2b8853e9e0b01749d141b586120c1c31782a9036a1f749ac4f038c6e49da77fc7bb208918ae31786250c5618c42b493b526393bf67e286671f99374e55182b70c16184493a45df8bbe17da5a8c4f7090127a631f8b2308de28a246bd32f13d1060e46b818302fa3c12558cb5115611c5e38b82469463374c84490df0b0628c277dc23b1e2d3be6043808d1e213bde18290d28d9716343654d138ca6124c75b86290c62344a77ac4bd09de1202779d05d08fd3bc61a68ef09a27478c6894ef180d2105c8a64eef88b6116401b4a2593b60a2c5124eed996a03747634dd589ce3752266c52b0bba1332775c1cb08464d62774c05703d93b9e33c8bd89dcb175429a85b49dc718ec08e8d209dc3031c06d843c98e318fc6384edfa7e227c476ec1dd03be2a3a76bc45309213b561e18595207d3b46821938f1fed3b2e194937506113b2606883d909c2138c5af862d0b750986045826122a13b1e07c843c9d7f2a8c15b4eb185763aae8f5822a9d530dac96a83529d4b1a741a482d3068d3a860d7842121aa00cc8bc4e9d815e175c95845d19d3a31042e88aec9d3b173c2e68ad09d33077c2c186f69d27160c2414e918a4e1bba745d23d0f45330e661889c963b2c749d88b30960f19dc33c8b069d1318dc2e39104963b12a424f8b1c98ab18dc62a4e878b8e1cfa742d11319693a0e32285188e8f1d1c8e34e7f8c6a3d02468c60511a139ee24e889c9ce312cc0934e6ba1b24f82728cc4b006e14d484247978b0a17343cb4e4d8036502a722c4991b462f6a71fc5bf26f938ee21183dc9c3f14242914e198a1639aa702c14b028e05047284ce38b92338a6f7c5c9165d374e2bf90de976b171c2e48bb49b9b171c24146fd8dfa2c3a6c2c979023a2e0a247c44b091d162e2c5937c9b03472444e49a5934a046408b8b3a934b26944ba49a39346046408b8b389af712c46e64d739386320c0de8c049ac7507c50a42ff861e0bfa6adc6791ab535860dd8b469ab70a949cf49a5823626926a5c62f042d2c6615281df163134ee4ba8d33837a2d1a617c4a5185d34a67b78d0b828a3b0a51dc5c7147533fe2cc866a99ab33545a74ce58b82)) (q (ReplayFast.packedGroup 6 0x1749584faf80ba0e127d6c64f089612cc43a4fa99952122a798c67d21ee3cc2160c0430582125a5e6cca90cba1f143cd87c70c6a4df42ce8bcc9767193c22587451b5112f625e8bb283230d840c84aff8d1a095a14fc24d053d2bf657f849d15f9305e34e8c169f4f045477a4f9f854636927cdc4ef1efd3e5e0d687dc9f2319143218b8e9e1705b478584e10c623c92785c16d09c518ae30e862a9e0f3c1c7854f8b8cf219d45084f89894a317a7c0c4f71eff193c259844b1efb1d149f54f5f8066115443a4f39971a12745c14d719ae20d1a79bcd0d09293afe151811d06d63afa5e9c6790cea2f4a75aceb504ad369608e912298e3175c6384bdd8a162f724afc63f12bd043e22584e909ba138c6d2850f021d3cd609380009e63114c4584f2d8c8a0a8c08d84a522ad398e7318b94846f08dc174412596460492086c10d05c93cae02b805b03253b2e22b8eca9e2b19d4539420b841609d412b443b8192037421d4e259c4a1ed2779c44b0962386205dc0bb00853bbe09982e89dd319e45e14ecb8ca64c4a764c1b913593ad696d82589d4b194c2258dfe9d470dc44144e9b8b9a1d3a73ec4e70d2d2f3633c8bcc9ce7112c24b477b88a61dea21bc43701f20d02728c4530a1e2cf2701c44b1c0520b6259882c9c0712cc23e4dff8c7e18cc344847a9b4b18fc33e844d0c6502ee03d80ba9b37504401b432586460c9406f437787c60ddc05692b09b174fa45774d7b82ba096a6b6c2571dd209626acc133024534e65ae84b1070237fa654c57f1951345633c931491b719ec46d450586320d120e4c65104ee09e40e443d78b924a6a1e6c50509ba0f341eb83d9259d344e6fa92c699fb19d46464bcd8cea2f3265dc32101bd32a62c68a6a989711544584c2d89ee32ea613c33912013086179903e983f4cc443f4c1988862d0c8e34c1789de35ea609c36117c712c46ff4bdd89de35b25d9c2f310cd2e7e05784f9031d01be252806e846b08d46164b6598462c942e3941f14652d7e6ce8748963f1a741a34ac7823a146211ac1c518462db411a85c7099d219e89788671029064627c8190846b08d46114ac18bc6179406f46d795822d9456086d7173d2b065d9830f16d9294e12c90991dd128a631b910c908f211c92549e989320d844cbc1151b5125fe1b0811526cd257e22588b0927b058c435440988124d823efc06d0b75038e795803b01c61f7a49bcb7907010f061e082569233426471549158f520632481c1d91c05006600c89e891e3006477948ef8032344a46dc0191ca1236600c8a28919b006476448c980323b2a45fc01912fd219e00c88669177006445f41078032041a45ac019209122c600c93f4800f006400348ad8032436a00ac0190029229600c93a4801b0064006489b8032514244cc019289d223600c8f2c90db0064436488b803249aa3a8c0190ea121be00c937890d700649a8486380322c7a421c0191e6d20fe00c8fc290730064466482980322f8a214c0190851209600c8c4a903b006456044278032109a40cc01926e9204e00c8a5290230064825480980322d7a1f0c01907c1037e00c80de8ffb00648314037803200da3fac01920b91fc689a81151c1d1fae03693588fcb1f8c2ac87628e2f160c6e646a58bae3802339c36b12be180430187f31d351346658924487bf12941ef4191815e2c840c883bd09a117b627c93c0897f12fc91b45c38bae02bc12d45018d6a171c93985f8897f1c5c3d14431821643e21efccb124f10dfe2e3848a849f0dac78141e7a67a072a0e2c6771832079c22686751856236c49b824f27a605bc0e281a700da01541a841c5803207141bd8d42849f10d433b8c190a0619dc60c81e709d2113449b868109ba206499b8997093212fc2808c2c83cf30541278c23086a0dfc49b86751856079c33b8c1907aa0f7c7988ac7132e182c3408607034e14b46138571164a04740f0914305710f7e49e8b8086ff19d46158677066a3062127c6771832140c12742918c5a329a0a8c42502a1079e14881e70cea30ac33b8c19086a0b0e2e983d5034e16dc2968ba48523079c33b8c190cea30ac19a843483cf19dc60c85030cee306427381e70d32093c25f8522849f079c60a89370cee306434c86751856255c4cb84e70c7a19cc94b80610baa3034611837d158e0dac04b91e719f9079e61681e7049e12ac60f424f849e19dc2818c18849f079c24c8675185619dc60c824f17b611345ee8d9b266d093e0f384990cee306449b84e7049e4b4460a881913da371a127c1e7094a30b20f3cc2d0d022c940f38677183224dc3409259022a475a0f3c903132d06a66098431184104f600c8eef275200da098c01907024f4c0b781a881fb18cc036c019052101ae14782c280c313ac42840278baa1a5a012c3730eb5006641c806111b204f409880191192009c0128d59025203f43f482eb097246e4036806b1536209444589190236077c72a8f3302863d7209ec131004e03f446487e905d607d445841318032009c0128d59025203f425c806d00d6362c09e8e7c81fb477c01340d78546045428c4027804e20e206ac57f2865034e81a8ff30aa24102062c69d0691009e030802711b101be08d91548053170c45d4027804e00a41bf4027804e00a448a806f0376204a037c82900de06ec3fe406f83764b5c3f540278052) (q (ReplayFast.packedGroup 6 0x305273ec69d1cf93d6e2508fde9cbf1294268485990b2129430084d095773d8c72f82151eb503f633d80fc843b08747f34a25957628924b3c5bf12cd2b8e2e590b915c6171c24e8ad49183030c067829d1181446e027911aa27f446c8b1513d805a00bc29b512d82ba01cc12c512b887632d255dc28f1575334e2c18aec8603426466942a7854e0c0262eca4b0b06317214fc057053d30de2e48c3695770a2455d4a3b8b9228ea5e7ca130b062f3a894c5cb0b8e2752890c2930ff93e1e7c3813f1d2d446e219908c954b19dc33c8aa4a233172c2e489cca06f10b43504e9d89f23a727e4c5f3048d2b8e2e38ae29e9b0da49e14c8b8b7e322a40fc81f0e7d30ce81b8fc9206106a661981a8901f18dc4074f0d9e1a3d34000510b826e3a02884cfbd00aa0e3a553c60120e90bfe2e38aa6846308c417f4aa78b962a9a571c5cb15c504b61b0812c846305341184c798cee31e287fc637261943de1b5928906a5437e1d680de865f0c14608832ea1b72b042d950c986ce3b3a861c0ad006d42e62e585c715d93d1602a80b09d033d1474045af8a6a16ba454c5ff115142d695b840a8b5f16bc7174f9da07e05047ce50af81ba4aaa280c5710a01375e33e91ca958f133c563445f8e82375c874878f08bd418e29990629837032406585ee8b5f179c03685af019e41ba607cc0f18364942853d25b18c9429633b8b84a10f512c12b4eff8b2a0f0c77f4c339866421c62e50a3899e2e52844c57f0ce5421e1b28369188130ce1b38369186541f62e485c7188141ee34c866c90a319ec4284e7d8cfa39f283ac637257941be2998e2f214617ba831c3d3194d417621085b6a0b717746444bf791fe2fdc8da84969a330f6468c504b8cf22f42824c5cb159717242e38acaa08b221432c4bdb8ba63aa21c9c59f14620e4a405c59f20891aae405806c89ff463c7634393898a2f6c81f41998c8a0e4a0cbc197033213fc87886aaa08b28c4264500f89f21014770900ea083148c81dc0f9083a10e281ac8750066425a809d2a300660f8a783cf071c91295e52b8a709fef193c3a24f45828a04fc7a24c4ba01a312c01b4fe18cf614b44914fcb9caa084c72b4ad990ae128c56c4fa580660e0a767cecf027e3e927dcc5bb0bb13c1e0c182151e0d1f7e9fd87de9f6f017c1c04f4789ea102a788c4ef22c91536788854d0a9e40e2788cfef0a963fe23efc439083e22b406887de9d53003c2da4e3f9c5e42040078533214538be2da85b7012601b2389c7131c5e0d1a704ce09240e3a5410c8fcc9c133f9c7888fb899df01741c145679c4a159a674c27f2335316e9148ec2985703e46774c1f90d6095252bca3f077e295a5fbc0dd22f52fb63dd8fca972f416c17347018e0208aa5c5c349068a382413b8ce8971313bc261844b27d6192c3a24b7f8ae2149c7544b758e922f8a2a1c44d0a860d542714b6b9c4e22d44464b5f9eea39fa563d2fd16f5299e32c87c50f8e1e6c2ce4a55811e4422511c4ed02d60d720c8c89d1fbe04540c849af811e096a441cb5f17c51fc61518ac6802f370c4418d5104da005a187c30f23a105f60be82fe8a871134809905081af150c3f880d7095a12942558b6b16fe2e2c5d68be31f362dd41b08b9725962e4206bc7f10a86129463280d70a8612ac25687f1135e30ac5f18361175a3e6c6268c91259632324d7c645195219643e2872117da26ba06bc543094a1fc463285430fe2191424c8ca9089613dc23d80d716ad28462e08a108fe31fc42a184a51706150c25584ad0fe212646548a2316da2f8c1b08635175a3e6c4428659211e1f14a2a8b70944719d45c385c118aa122c1b0864317662e22508c6750915280e33a85c1099d1fc665486750b7e133a359cc13211d150e71f86b316ae150c9c88b7e8a8738fc3598ca9140619743e2879b1722507c0ef85cd243649b45ba860f022a150c1b0809c8d671acc71f8ca90c8a195c3e287211fee2d5a359c7f1144632a432286570f9e1d2c3e1872b0f8a1ccc3908e3f16ae30fc3598a551fc24d6c52446b3a5ce32a450886b326b63eda508c9d91e8e284252acca90c8a195c3e287211c7e2d5c3f88c1f07fd1fc671f87f116ad259e2e38a668fe332a432286570f8a1c8471f87f1204632323f8cca90c8a195c3e287210fe238fc61f8bf7235213dc3e3863514ce4a6c52a844d12cd2fde62d90231491288e71f8a231952191432b87c50e422fdc5ab902383be4b9a80dc6350b7e4e4a359c64525ce1acc1099380a0231ea479d500b8766167a71fcca90cea38fa802c76922c6064a800d3db099d29ee9878ccb03ba29ea7ffc11b22053fde89c89c09fc330fc56b4fcb8bce41027e4d16307363b0a5f6d13916ad262e4c581b9255e2fb27dfc6371f7d072613a81c88ce7127433947e589f21f92030c67d00c1375625c8dd4891f12c424743438bfe0d0a787c5c71e1d36ce2768db299431a246504ef981123be264bc44f192d3f1e343825a9f8718ec88243c7878e16d2117c2eb045d167631b859c911719fc445435b80660d6a490c64b124115862e68560993709fc64d489b811e226a7dfc5c1200116a62df85a886871a041a141fb8c8a07ea373c2830dcd04b6275812c9f7b1754a2646a98c761aa2453c679114d21be9bd886e9f6f0c3c554498b931607044d54fb5822e25da7d9c021015a) (ReplayFast.packedGroup 6 0x12f62e6919e866f056419b85cd283e2c6a19bc33702b2282433c8ca90b9a299c9be8361093227844cb8aa2866f05642e68ca914ce0dac50c403d8f921394267858702b2035c4a486450cb21f143e787210e96408c4a584bd071e24040788283007a304c19b44bd8b0e29fc56384bc929718d46f78b0492930c4457d47c989ca133c0ac8b670c8a161c58890d1204513962e684cf0b0e299c1b58aa7283e17342c3815901ae1f2476e8fbd1675133e2bf84cf13ee19140ac894b01ae18d432c87c50e4213944f19433125e273451a8fbd220a282a272c4cf13ee19140ac8a170cb21f14399894b01ae44644f1925309ca3ef40be8a0a899f15fc61785cd1292299c551836106d60d9c08a89cb140e133c33b81c5037a29346dc8ef5149d272e4a689471b72133c33b894e9293056461780d713ea05644a485cd2866133c5af89cb0cf228647de8a08985f05642e689e114ce0d841b5836713be2c944f284cf0cee279c22690171a75304e186935e94cf18d453386010bfe44325afc5cd1d7d1f2631a8b0f230e1f2432c4797894e17343cb48a9a8662ba23cbc79706ce22a2567cc2f0956397a563c5cf0b9a29fa551ce7f0bfe182c28c4a7388f650449ff84788a871ea46b741d78a6a075a227c4e90a850096227802486ef00841bb433386663b22270c6791e0504f6270813c85870b0c19a45df8b7e177a4cec5c71d31233606588cc9177024445d489b81e2226a410c4e9198e371a3a1d13b245e3242358c19302064302320c27b0b2e190486b90528c83165c8c94561958e4df2283c1df150913962e6894b146a1fc44fb44bd83ba2a9a1f8c2a3054a27ca0accca902b20fc432084e514823c5425e8a6289cb1394a0f850719c913966218cfd18fe12f62838c3282b30fc432089170d6213942b0815920f21d0c5208a150b9a195431a873f0d0642fc39d84bc8ac31ac41f8874314822934539836b1f7d139635883f10c82158427247438c820c4435845618b8e507c78a8b5e89cb1ac41f8864109ca29044ad8a4d14e60474a2385610e861e8a272cc13133a30d4626811d0a52170427246b187e219046218cfd0a0e2d7c7c4864087e3190435885c720761ac43208aa3122e358c4738acf0b8e18d461d8679220220843b986b507e130ee35886411546245c6b188e7159e18fc27b85c70baa19ec50a81df1b7a045448082831db2489c7ed8499086a0eac5a84acf959e30ec5208bbb03be229a61dcc13149a19cc5314acf8b9a290461d8bbb186a077c5674d6395461ac432085c71ac6507c53184ab22c1358e35885c70c82245c70a8fbd1249304e2e6941e95471ac432089171e22304c2e38d63207619e4a0f8a4d06d649ec0a38aa2a077507c5204c13922e3c443588641182638546718925a83e281c4ad87f114991ac632089170d6231fc671892517a219e4619c4ab26f924964738fbd13764b7462f46b18c82338c3588bd10cf20a949be814721351ac6320891718263ef47c443f18cf6175466786b10bfa221c14185db04ba3b9404a80a907de0fc43fa83bd06c216cca06811f00d9239e2ea8901071e431c04780a9127a20e4775862f26ee01b225ec4f30d3a471c08a8d27031a05740a68925061a2c7c1288ccf0c52239c40541598d3a19540ac8e15097a167c5b2910905e6094481d8d2708ea30ca86fd12f09e60f3486f5109963e031418c82f2982744bc42f861d0c32304a7decfbd229a442400e80211b72448431792c1061144860e58eeb07b9355e2e6931690b312948b746b3a352122a320c917169e27c459785870b9a21643208b470ce62cec255865d0f8a1f2c3cd86b50bfa0a0c4808b571aae44ec5928361115d190642c8b4f13e2161c5978895122e1a7427991b716ae46cc1ef8b3b0d6619042588bdd10ce15948909189063e2c7a359c5870d6546ce4f88587230e46cc84791b986d62cea8dbc69d10b22d3c59785cd13e2161c48b867b0baa333c8cfcb3b06d612944984c138baa431c480838f1dd6226c49e485992ea35845978975169e27c42c38917233e2d5c42c8b3b182631528d9c9f10b0e461c359519f92ea2cbc5a7885916763c4631f8f1092c703244b18346927b079c183935f084624f272fce5f16612c168828b04a2eb17548ba4f118cf617547884917a33e245c8248ca92866507c4ee4aa786862a9c2454917a33e32a44f88edd0686412431a909d068615043008916a34b2cac1b58b34a33f41245778b4f14d632a414490610bfa18148cf87b2a0af32a47c4cc5f1f12415a8cfc72126c9467632c9433230d30561b583671829466e1b58546a32b2774535943313e1464e13d8cd8a31b37ec9be44e18122024c270510396ae440c5eb42038406082a8c5c055210d2b8633b8ae0a31344bc3fe4237817a08da6a5c62d0c4e352a81dd03b1029461627b8121032545f602183390625415e08d9056a2f7312c3188496a2eb1dec2768d1910d6095a5c5c2f3171545ce34f8ccea2df047482bd0572446195a3f8c6450fe12a8e73f8aa326992d0e08e8b43125d45b62e485fca2d703d412e51678cee4df27eccfd91d82087c80e5161a6fa455e33c8a149b0b361473f5155a30e122a8a7c675189945367de914980b20e3a8a3c1af01bd080e10183c0a28b194c319849305a2010a8a1c0a301522b047174fe7876620527b1c4ad094a)))) (q (q (ReplayFast.packedGroup 6 0x14c404e811f022a13e499f83ff0e8e18fc1f3817b0c6e4f6c0b087c50f961ccc3d586b50462440c1bf86451d0614a42638f31151e2c3c150856b0bbe08b41b682a70bc2489c6a882fd01fe0684146800886ff08c4322837e8c8714c432183610dfa41a40b046578d8a1b4a321c885025a14c427c806f267e195c3e586b507fe027408a87c50c8608c47418f1316a51d1e0908c028e87174c27c90d3031e42ec4d390da8dfb4f6c3a1437f97920dfa36cc11f024201b45ed464396ae0cc43a38aa88c8323fc48a41618cba19643228160833305ac0cc442f90b223621c3c93d0fc1066694f8b55256101be096853100de19541c38e0f015e13e40c781030f524f64179839318020ecc73a406f885e0e1c09683ff20f201bc2e0819880df04b41ff8b5726aa50cc56b806f1551066611886d903321bf22b5d1150f9510be3e481e90a62174c33d812d09f2195421786190a5a4cf44c3831b0c824652217c5310ba610bc455856a885f1f2432a83870a620bcc41883931152190c2cb842f11c32b0471846438c8640fa454d231063a0d02321c427076a0c6c3218c00809b0134205489b87aa2e02418c65515a650cc25284ab1661054633d84f907aa0e74418816b1e1605423e4c3870caa226c3e48ad3233a34543e2489b8c6e19743e2889b2866171c8828aac913719743e28b0f1a2a2a3a44ccbf3194d1fc66a190d2870f04b42988655070e1fc427c80af031e06bc897889911a51fc6707869d102a10b45db859f10161f7c14b43878a620e1c2168b6509421bf659d943315b50e1e09686fd0cba1f1439083310fe20e1c55693f10e191fc609685310caa1a7427c8851085a167c3efc2f31bf11bf6096869d0caa1bf41c38b8a8dfb461c32b87cb0d6a171c37e47958d3a2e2a37ec12d0d3a14c42e987950bee176c71845318a62265c0ac45318fe212640ac81d9025a171c8c386590f8a1e6c2a38361185a05640ec85c7230e19643e2879b0a8e41ac2948b570a4a46b43f881e5025a469437e85d510b24754279885f1e56186c0f68531108216e43ef90df206d216601a925e9003210441c47f182b2076487247c9895612945de46fd95fa191456746d991522d1a321c7a9026e0ac4185457384a64ba2272d1e112de0632118ca09160507960f4815882c32e3479c84a7175a2db2096c57f025904c664b844d1b720d44098412d82c2035c4bf812d03ca08c4a198a8503b2133c32187f0899f24041c79063011e02b440c886f215e226a118c6450cb21f1c31b8b1b0b8e08c454782c325362cfa118c65915ca1f2a0f2c12d02c2035c4bf8b0328662a7c2e382c3214a133c6c2417d83b21392096c16101ae25fc36c823103ca191474186590f8a1ccc2b987c902fa04b437e47c98c8a19643e28721125e282c0968ba28ae7058432286590f9e1d2c54281d912fe035c2e98993284e26120f2c2310db2058406b87c90f661f142b98b990b8e485c0ec81e48f933a245b1423182c2035c4bf91870cb21f143e387330f922c6c1188bc90c6e3a1a3e4d1870cb21f147448af88db3058436c86590f8a1ccc3e49433153e3a0c55e896b02fa2ab23e4c1610db219643e280d712fe2c0c3e485c713e91f263998b1b046308c458746d98c8a28248c341618afe0582301c52d034d058630181610b8219d48aa897f09ea17043e446038c06058436c89790a5219142e08b4120d51b6650188588c0705848c38a1082c325fc53f85d7100218fc27a860316ae27049aa8b9b0546058436c88e082c318fc5cd82a326aa2f5c0b088e191c232020b0d1651cfa05840a98c768c07200453f897f09ea24944f482c30b8e507c4e5860293d329fc400897f124a04b62e384f50c06299c0968bc8924b25fc31b91870cb2171c3e29105161e0b0c8738b3e900320042e38924900329fc5ab880112fe2cec50c8b470b8e0b0c24e9167167d200633d897f0bae13c440091650c3a18644f48a1894ff29fc55286438b8e190a552ca7f16ae25fc31b8a8f233a172c3e2874f14ce19dc1b08b3f1a863d146dc4aa3a8662bd253fca7f151e173c99c8aa694ff50cc3f8ca9f15b61fc44b54a19a30e2c3c505c67906fd216642c8b82941350cc54f49f58c6e1d3c8718b0703c22a92161c3d50586079a4f4c3051dd6388441c49e38f8a22ce31b88b293c339e42f2832e939b0da47ad49cb8cee29624bfc57f12fe00f44cbc1d9286d25fe4a5897f007a07646f78aa692ff161c4f1494b8afe252a402c47f00b620124a5c5cd007a0764553403d929600f462141d7855e075a4a5c03d129617246548aa3022e26ea4bac58d141d252e01e8b4e9293462c12d446986d611a23e4c6750c074df4533897f154500f601e85c70a7b40ec59744e5860a43344804337823a0aec29e92c8807b00f419b82a91952056425e8603195217345518a67022a0d846dc86431f7a4d74272464394ce0d8455181151b7250cc57084ce8c07173431a89751636299c1b08367164a1f24245937d0c06190c24c8b531be220b47f08b3f09f641cc5ab47c98cee2cfc22690171a6512f665484bd19521734a0f87c8866f252419b488d8a5a22324a4c5cd283e32a45338aa306c204544a48db917921396272937c9293173465487c994ce0dac526433799520cdc2e684bd14ce25d41b08be31a65139624c8da8899f299c9be89e91545) (q (ReplayFast.packedGroup 6 0xe2c11c880d106d0d2e02a808f15ae1b8c0808ad305b61f447f5812906963fbc1718475106e0e2c8a588e31fc50a16085887484c33c647f640c381ee3a7c03180f31e3600ec04380f91fca367c6d0814b0dc605147f98f610202121c24284891fde0b8c7fa819d050a030c35e82611fc50a1607b8e9f02963fcc37181451ec20404070cf19106d030e03180f701f203840618079178e23641a582850ed52b5e24386e295a73a7c3718145057e3d82567c6371bed2b2e6978d2d0d2d211e14481dd108d12fe14481dd0b0612fa0dac16b0369116e0b4845b27a505460a883fe93cb253408b89e48fa320943e841b5836a255a31cc6391ba522ee182935f03ce418c1838423210222ea455c5d526be079c2118c1b21023ad23f8c5d5060a18bc754474d8b2e29b48214573a3aa3cac26c87f103d913662b981e8882322ac560434f89b24f2204dc34f07d210443a6809a8f9318dc3e44ac79012023c01c448b8cb21f1c31a848b0fae2b2a55bc1e9154a3652558c13f1a692ab66888aa59dbe2a92554d231068d2a965348b4d15d9295e0ac8a569547172c9d543f58cfa0fd467d432b89720caa54fd041163d2a0627b8920866f1de43908337209929fe2bd828903ea36649ad45158b8a08b428a91c685030a240ed82470502361a442c885143e0a2455b4a7b97c63d8a368d07f0da12986176864d05ed1d760e7875c943728742c1898a943327fc4518a50915322a40c94a1191ae0704505ca7b19962c4c0ed8ab69413124c24a8453215526b634d8346866726b419981bb17dd281625d808321c2031c00e813694072b5497c8b3293eb017c02c825a93d3002406b489b8c7e35dc298481f8b8e207a148c3d50522226a1f5c5bf20ca1e2c3b883ea8a03177428049e783ba28124eac3290085273631d8d2085e30bc480849c19d8e09724cbc44b0eb60d849158bad18fa30745308589022a171c5a281df1f411d4e2a9875322690cae28184e7065521264c08e2a84c3039c13043f587ea21224c9ce051e8526167378e0892ff037491a497998463054606493d803a3e92492d19107b91fd60ae916b010511f63fa847c922b193483d48c18ed222a658b93d88bdf107c2f742e39fde10547fa41a5a11a069486e82e29133165c53684c8911b3d2c67f4885851e0a2c4ea486f88aa0d7c24b885d8842144242bc5d7015e13e46aa48438cfa13ac35246cb8ca61b2a086c10d0c6520c633b8c6e8fe7070458947f1a04a4ee232bc6570d991f2631c863b16651ed62cd807f19b11e568898e3e8ea318dc74d474783be2a023a1d0e90c1a28a2117c67f045d117e31b845e8db32d5c0ef86d88dfb42d421a46d996ae07844ec46cb855a4c4218cd2d91ad108be1548319045d1b168c883e28c872b9c0dd89688c831a341a4436d8966177c1b645e189ee0484782940c8bbf04841bc940c86430c841a244819aee210a1bdc02510520dec09084808a8b26f41c0847c88bf117c30386090fe615122b5cc4f06d6319a0b0c1e102c115561e785b682c318dc0b045318cf6223228fc4f70ca24fac2598121117e15a4103836c804f19ec013446f8152461220dce790b72178c848402f803600bc1c1932287274ef45ab436d9d461d4217ec38319de300a146c00901ae174c09684f9051a02bc46085c31c1e063c795810300da3a14469428d851a2eb41b6428d80120a6414682fd0caa0bd42168b650b3e215c2bf84a1275e407a1b6c36d051b0bf40048655051a0bd4216841a851b04b400480d7051a170c17e85d30cf602bc27c92e90c7e147a146c2fd051a12c41c9428d851a0e4a20dc6550b3e15fc81f43938caa002417a82fd0afe40fc216859e851b195400482f505fa035c1c98b650b3e15fc6ce865d0f8a1de414c901f03d23f6c14689cd275e2ac21c9c4b705fb15fc17e437f87a600da17ec00901ae174c33d812d0caa0bc417e837f22e60e4a1bfc5c3015e13e45d692e885fb002432a837f0b8e0bc417e859f23190bf65d682fc86ff0bf45d6836d895a2d9217ec5c700121954418865d0f8a0bc431b82fd0e9e13146fa42fd8cba1f1431b874f1bea0ecc6fd428d85324d0450d86cb13cd054644d862d02a104f62768a8b027900262bf800882c31cfc8ae907481ff14b4470406fa23a0d12004c12d0caa14c4037863f0012175c0b08747085a03fa0b0c531025a13e4037863f001205843e2879b015e24147078747031e045408f87a9051a0d841ba8373194211bc89d803710ba0bf40368ee511a638842e18ca70846420419f807f039e155460042fd96ae4884153c1d90b850a36096806f0a620024590841b175a3b1c469423188061014650884481ff2114870880a80131954004869d00de04b431f85310fca1e52004c12d0a6201bc3a3890509f2112c00485d301fe08c41b9881910de3f84320831b1d5201b436c926884632eb404e811f00da38c41188fe110320f4c1af423198361ed207fc53100de04b427c800902c21f143cd8bad0ba6112c482865501fe0d8491c85250462193c7f085b923560f541fe81930e86063c23a81af0f521242118c4f9175a16540d382311cc206343b487a91d0108c608f900e81ff14c4037812d00122eb43a38905013a047c0368ee101fe061c3f840ff89f222640c740098a6200240b083610f8a1e6c89d8aa316ad0026096806f0c86) (ReplayFast.packedGroup 6 0x1cac3828729059208a409d929c92c305744b0825c911700c400e90bd111530be8f483391c12475471a90f9132530b634490050dc930563258c14983730bc60d8b570bda15244d6869b0c9619a42b790cb16062cbc0fa8c2d086a0eac9b08ffb23722d3a617cc1b16ae1a6c32586690ade432c5818c2d168e127c60a8b3a985b31a45a78847151d307686584f3031a068c3d48992983717742a485a10bce26b48658c1b183a402260dc69b0bba15242d085e7135a192c33490cb0346306c60ec1f51605306e0a58ea6982b112c5d187ee935b432c13d92491359304e8ea8e34981b100c21a475f8ebe1bfa5f7c36b277611a24dfc9bf023a3182530ca6120052f767818c9297b7507c5ab4bd7a38e2f2a4d4cdc713512f2672d8fcb043e08647a94bbd81a222d49c14bb3893e30c25d1c44b0e89274e9cd89d29733052c92a4849a45621246d44b978d06203c39494429727046c31c4b8b86d6428215cc2b90c2243da5c0cb57195248da472c64911c92db631a8de10bfe41825aacca90cb12d361758312968b076c4534b41838a1c5c61149e58952128c62b494593ca046408d89449237246c94d4b31a7ca1a3c3844b17894224c2589ccc322690dee27b837a960b15fc7d54ad98c422b621e6c4e70799002e079800a95fb04148d84afb8cfe3802002c5e3000924e6812893903d92be6327917a95eb17548a14aed8bce3bfa572c52d20dd2b76027913e878f17541e3445588aa124a56cc6191a9509262e582488b5f14b42d74a9f872a2b6245dc4b3176522ae1b58638905f1a742588bdd10ce0afc179864b105d1f5e15286792136229c15389e48b17172c2c545c58fca308a2d5c69b09e612e454f424588860914978458989a60d1a295d3e50d1e32fa248c3bd0fb1104e31d87d703b649c21b6c44b10fe12c45ae8815188e1242014c52b005109ce2e085891e99092e45d88aa848f0c9470841918ef21e1c0c8422d88960db20d0c5c7186d06060f085290b8a0a94116870d1aba4804392871f0092070c3cf917f0496091c2d585ad15ba039c0c083e904e6104c0d0915a9083210434a8ac495c315345374ad7864a0c12569d32519692b064bf8c72953b3aac3864a778b8e160c0ef92d90a8d141e2c38506944b1bbc303871693cf15ec80f49df8e42408a2fcd3d70bf1271e66b89219c520e6c70e48e385ee2e5a46cc9a3025a21ea37ac6f5153920de1f8909a906713bc49047d18b8e18dc87347bf9c2a0022060d11301811ed608e86388f0b0b34179476ba05a40ac1cf8eb88a9b1534768475f94ee277c4e381e113fd1d5e76f8a6b15de076c5a7470f954a3f6a380c6970c3a0c1237ac9e717251b8e0128d9a8d83193c7d686bd89664daa356c50d12ad136e5608e78885f268c79a43c9831e169c031c0f300c50e4e3b488a88717136c37a434b96ae32a484742e380aa040c0c381228323110c0c8427184e2171c5a742718b8e415a136cb990bba2e6a135c0a904b10986278929684bf3b1410c902084434dcc76241f187221fd20d8c63b03e106ae2e381df1d26182c8bb417f83be0a3c2e390e30e0104960d5817f024a03b42e38aa683573b7c0bfc1ab0b3e05fc44280ed03d20a6417b8fc5095612940a588d714063abc0ad83b10f5906ae442812505320bdc80f417f910a049414c82f7203e402c80e415b89e213cc01e4125995203b2080ccd313b503b614c81e9144a2a9417b8fc481c30b641c940c39f0604fc747409b8d1a1904681834480c7101c1108ddc808f0ac4184403ba20e10ba009c1011e31004606180111d3e004c7c681390fb63d82009c0111d3e004c7b081471fe60ed406180828027004474f80c30f390046038814b1fe62b5c7fa81451ec21b8c08080e91fde03b47d880130022049c22e847520a23fb441b8041069a048c13880551e3605fc04d80471fe20f9c3504011836205ec06c8ff5033a04040748f1900e220dc7f68feb1f620b8c7f78063024a004478d401381da01c40a58ff315ae0b8c7f78013028a3d84371810101d2030c6cf8da115a6194c242803b1e36023c02a88b1276e3c64259928b1fda20dc0208ba90ebe1b0403c842f0f6900ee7d882e31fde3fd40ce80e902fe00ec080808900c6030c78c826b1fda2ea404d914b01c23fc2076c07102963fcc56b82e300263fd40ce81451ec21b8c08080e900c6030c04881ab0f521e140768f1b010e097c0bd81bb2506131c7f1815b04da0f247fc40ed8122460c0c380ed064a4604265425f9fde040401d825f1fe23c641358fed25020fa469f425f810e06ac080806301863c641358fed1752452c070d15104be22b2009c07102963fcc56b8ff5033a05147b086e3020203a403180c300263c6c04380e105b60aa478c8fed04d63fbc171834b04c23ec405e8d17035622b463142619fea0674074817f04c10d2e12f915122962ea2135c1011e3220ca070c0131e3601c40a58ff315ae3fd40ce81451ec21b8c08080e915a623fc3d480d91f623fbc171817f01c2098613081259fd600ec043806301862ea43ab914b22e2454404c826504720a6c7f240138c5e1894038814b1fe62b5c7fa819d028a3d8437180e900c6367c6d08055069606c40d58fb1026a004c092847509664a2c41b823480270b8c7f5817b00233fbc0448fe304d61ab447191cf002600448a5870f0f7e))) (q (ReplayFast.packedGroup 6 0xa9418d8c6119123e4c0ef814b15390c6e15281f521162e5203ad0cb024e18f432585f127be01d40ca81f305932f540fa8e9116b507ce49a8b0880eb432c093863d0c9617c49ef87a90f9201d40ca8b5303e607d458041f38cf22d4c0fa896d1c92085440f41958592395a03ac12721961a6c31e864b0be24f7c0db91c700ea19e438b4183868e09b487c40758f52049c03a8e571c9226d40fa897680eb1ea409387250d6a0004043856f072a01d4164821504320eac0c181f512ee206c2a885fa83071ea44da8b8f1036060c78685fb03e647547788195026d0b260a58f6684e700a4093827313250b1e72c82151ea909ce34d82b9076e06da136c03123aa08345e4424ba19600a409382290572192c31e827304da4dec1258f5f111621d4318845306164a0c79b426d80520ae434d81b7045247a409390cb04da192c19c831d06360b1c8ea90f910ea12543188d0d208d09ce86591e904da1a6c0db81e904e60ce4163c3b7179109ce865864b04e60c2c142c7a911221252139c631056221d2136cf8f04f60c12114c029022a08a46d489a484530ae434d83ab036d04a622b8033003a151205dc30908620c1a04fc45715e5018e0a08f3280732e8c0934029805247a404f80bb0072018c19c88d30c7a47a4325869b27c613e4802833909ca4dac0c590cb03d2195c7008285035a21d424a84d7121e0c6c21440638d36192c01c826d23d207a486582c727c613e4802863d068e48c48c78063026e08a400f82c926c204a47308c87235e09ca164c64b1ebe4f8c17e844b10e90a1627c93b9081243ca139d1a7132508a68c7864b1ebe48c431e84f900c604dc9f1900506f600dc9dc8c0304523fdc2298ef6845307a415985c500ee1d5c7364063806200740198457235642547fb8c4b031a1ea475b40398c96018c9b580390d364f8c114843523d20ce434d8a810c7a13cc40a8509065615cc9dc826308722bec07982550bb108a6031818b00721a6c32586690c7a0d1c141822904e61dec6eb8ed70a1a21ac2ec4229850a1a6c9f18a810b120d1c141869b0c9619a49f1856f04510a1634d93e31502018c2c48e35132509ce8d481df18d609ca031c69b27c647a431e8063050a16ac21a428589ca43e434481b084e718ec2b78de0845308a40a3814b1d6108a61be8e951fba01dc4bc40638d364f8c865862d0c4e4a147fb8063086906c6085900c80731a6c9f1864b150214b401c81b10452264c50480828453192c29682730cf6432c31e8229050a18ca139c69b0c96432c31e802709da3d7c13983dd0537178c73c42738baa2eba0d8c52d21963fdc22981b10baa106a0d8c63d0d36192c33d90cb0a5a2c8c9f18a810252007c7fb84530e2638d494f9163007208a44c283cb14120a6a01cc67b09e6205428492970b56018c21c83c9253e03cc1a780390b7502ee014809f01763224865869b0c9619a460a856f0b8e077c0d88b7d16e6046c1b58bef0c2229da0d8d0cb182a318434d864b0cd215bc08d82a303be171c53b929d06d61c943c78541188a181c1398c6903622b32139ca7706d630e45d98f928177027c05d82b881c3057445440bb8bda1a6c32586690ade432c31e8c15085a02ec4878b8f190a31645e985bf278902ee3f28bd303be171c070409f8d36192c33490cb0c7a09cc4d6809f16920b242f687e516ae2c2425f8a89052e41dc42183b7015e40d405d42c984e6432c34d864b0cd2027c60a8b3516922cac1b582c9093e2d1c40a8c1d0756446c28582bf17310b26865869b0c9619a460a8273135a15bc65887b3076e30bc47b916c84e71a6c9f18273184601dc16484412196128c2548b33168e20bc915444189f2401461180770d3618f461682971c0207a454384071d2a393c11f8eac8593192c33493e318462a04594837d1666128c1b282c884e71a6c325866927c6432c31e827315020fd427988150a12307456e832b0ae6142c21c929f057e03e407993c9130a355436f855704aa3ee21fad3e308690b260d18ecc84e71a6c9f1864b0cd2432c31e84f90fca4014139881507ea307428582bf22d2353c2038e0084e71a6c9f184f9200a17b45ab863d05922c74616829703d22c9403b8e9504e61d1a164d0cb0c96112c3a2922a858b401434a81f0805300a42a482b98d36027e3258de480c7142427992971a4e10e404f80628453115c34d90cb026e48c46b84029983636ec01490cb182a0b142b7869b0c7a08a4577412f8546191c39586a90592110409784928453149c0ef88b904521e8c54a872902361c3415c8a910fca2a4a162d0cb03b629fc2e582c526ca0aec307860b0ade432c08d907516f50b16392878f249629fc5ca4029a19647a46dd8c150cbe15bc60d802904520b141368464858b07d41518647061a0b14396872f0ef21e442a98c8d0a3a31a42768c6f18fe227c62f44658d3618f423284ed18be009c08d875319191196621846518dd0b1e9bd82c688cb19dc62f844308ca13ec40a8c7f113e1df43bb87910d6a1aa42a988870a4a50e46464465888613346468c69114631fa136c69b219618f414b85ed20ee210c81a80428053432c5ca85492196149c45c87990ece119440a8503085a31a45cd8b8516ee09b40144465a1962e3429388b90f421dfc5c1811b093e11943088f92845307d415186470a4e077c45c87990f46) (q (ReplayFast.packedGroup 6 0x19dc22189fd093e0a1a05dd0cb14d602ec3af8a0081770a8c53787bd13b902c624f8d2b2135027e04c807521961a6c01c922b128a4f8c519809f09460da469589ff1626294442191292789027e34d80752196192c33480392456251431d89f9148a44d42e38729013e210c4768a42813f29140f489cf03c2068c0c14099800201d4865869b0c9619a401c922b128a15bc7b98d2501324f8c51984a313ca29142788fa30d4a273a04cd0cb0d36192c3348075007248ac4a280011a4a3dcc2b78099093e027c8948638813f210c2eb80e504c2110c5a189fc813348ac0b04001a3d201d4865869b0c9619a401c922b128a15bc31e8361033e17c400080990162027c05d8161948e27e4522913502533c9c39240bb8176039204fc7a908a64f4c8548cab217a027a072ca5113f63e8c15189d11b4a175c24f8261149d02ee3d4844318322d0c05d89f2816318ec4a3894d12a6255415186470a4e3e8c4a18843129e19dc12240998d36192c334819f219600e44c940018d36192c334819f219600e44c990cb00ea1a6c3258669007248ac9f18285128a3d7c1c18059000228cc0cf809923ca242c1cf8f488133432c03a869b0c9619a401c922b27c624f443a862d1ebe25140cf9307030617c4072895c8073192c01c40758c96432c01c864b0d3619a403a8099093e29342548a33075636a204cc0750a261a6c1fa864b219600e40588099128a0df436e8f728163432c325869b0cd201d401c85130c7615bc1d58a3b087636a410789451ece34ac7bb80b10aa2445a04cc039013102c64aa86c7140101d603a869b0c9619a42b790cb0162315c4a88b8d1472296c08b91350b9a1c9485f878f025228cc1b3859c8253192c34d866912a2045c89a87250f1e42fc2e6863b0ade4f8c52e922f06c237c40b040b1a19602c45c48a4c81631a6c8658833024e25144fc8a35148a0df436e85cd1a461c2a03aca410d36192c334856f219628ec08d8075115627fa03ac95b125e1c94393878f0efe29ac1a9860d08d1018e015802900c601d4865869b182a192c334863d0162298c279912f102a307470f850b03460afc6a7884509b21764435825526d64eda058c0b10252298a0b0c3d7149d04a608d869b0c9619a42b790cb18d20cac4e58a3b13ba4f140b089fe8163432c34d8c150c9619a462b89f9146a30742e4832b1396215203ac06300561a6c32586690ade00a4865863d0bda01d4058936124560d8408a882f14b6243c52f81fd179502c62f6869b0c9619a42b790cb0c7a315c4fc8a45149220541518aa10a16215c4e7407589f217b434d864b0cd2432c31e845d00ea20542168c1d0ae60e4c2858a33057e215c251875723fd01d64b3863d13fa243c7c593c480c700ac34d864b0cd215bc01490cb0c7a144c0318c1500ea17b4487896707e23e2c9cf8a45149228349df87d7139d01d68658c1500ea127c52640758d3628ec86593e300ea046c0588a0114ca28f4151836b224502c608d864b2196090427d80b109da150c76b40b1823602c45bf8a18816302c44fb4075a1963054526406380c601d40148a33095230b4289802b0d36432c31e85ed09f2243c14b93db1f1620dc08a93e5104629245228827141a06044e74075805228cc2548c2d0a2600ac34d90cb0c7a046c03a85ed121e0a5c9ed8f8b106d01d603a811b08ba28cc25490cb13ee0a8c36e91228163228c51b407587ce018e2898434805727c4014c69b005200ac32486690b26018c38c8075016221fc4d2812900ee01d4058887f1cca128c59d41298d36192433485931649039634d86490cd2164c865863d036204dc06380db02e902c603a86490d3619a42c98b4701622c9403b84a91cca21244d240b180ea432c324869b0cd2164c058862d0aae4a1443a8129163a07fc70440b1968e01d486586490d3619a42c9863d164a12a4372809f1dc204dc4c94075a196192401c406380561a6c32486690b2600a403187190c9201d48fd8075024e264a03ac0e50d36192433485931846432c31e87a900ea049c2f88195036e13c435281e90a4632ac00e81b10162155c783807712ba39520dbd0cb0d36192433480e500ea164c31e81270be206dc65591d50362155c0ff8bc8836f4a4422b8ee1026d06562c984350c92164c31e81950be232ac284809f23aa10e42ab80f9179106569fd813708ae4a3203ac69b0c9219a42c990cb1ebe2e8ca0a84f50896432c3d4869b1b521514424898100b21c4c03a40e58d36192433485932196045404c887a80eb3c1c4dd4063a19600ac324869b0cd2164c01480e5134a00a4865802b0c921a6c334859301ca049c0ef8075010643841c880c7003a3d7409b806280eb00a401590cb0c921a6c334859300ea03940938ca50e2d03965d18099889648ac6d493f710e901d6324869b0cd2164c2b78077038a3732033c1df0aea1c8a015c2b90052432c325822900ea2e8c5d6844b0d3606dc32591e9219618f49f28da90d120ec41bc9389050a124c945887503660fec01591d504da0ce4a248f071576000477c8183008a257411c886b081a066c0728099032a1b0c03393fc830739540a58f5c80eb0ae434d81b7076e18f48f490cb0c9609cc1148029024e17c49ef87a904961a6c15c81b70ade060c141833900ea1cc455d8195059207cc16382fb1ea2052c72942c98592) (ReplayFast.packedGroup 6 0x9842b2826d896210d2130c5e715c1088e00a805103fa1a1c32980550bae088c5ba8434844718fc362859522c6082c0ac8ac08417179c64987bb0a9a3ff41118a5705ed07f60fe826d00aa014400a8653089618fc0ff8285210a082c13086b70a6e155c249847314620ae46d68f6504ad0ae61678c0084c309b4329805105d20a14842937f089618fc249847313121a5a105c051050a421413686530c7e00d4297845508e61a5c105937f0ca60144130420b850a0144842852f006a082a142c1ff00aa202a136c051002a194c225863f026609b423a805d03fe09cc1ab83810b8604ba139c67d050e0d5484b426d84e604cc00a844b050a252427a875b19c209b4091428584e62f8c0998055050a048c15c868f09ea14140f142b997c610d44d78051002a3ecc8c0945315ad0a16028813321f20c12139cbe30896468c2438273050a2c8421a4287862643e40214285802a09a412d4273826a255c828918304b509b627a8fb284c701542cf42618416262417442298626437403f405584524f9425a844b282201540288015025e098434286270cfa1c2413180af1941098e225863f26ae4512130c22927ca015425a844b2822014409786530c7e0d5ca0485c32666098434683ab0cd10986114863f0896194c9f2940900aa12d4a08812f0002170c94b912b04ad04be09781228453015425a8051002a194c225863f0d2a1a3c34484f509ee11dc8428357003e4f8c4fa8544803f14dc180801f210d015625a805108964d249b0875b1b521a5434490850f9a2522028c22900a20ab413084b31c0622bc02a812284c308a4028824b97c610d2120cda9002a0fda114c051055a0aac317844b09ea175c9918229013a00dc091835f173e0f44120405184960aac1568051011e00dc130837106e610d2130c24b05560ab4028808f006e0dc41b98653089612c4277848d14e61424051843880a3092c15682a9002a112c02884b11c3221fc5ba916902450146130824b05560ab4028803704c60dc421a405185560ab41308263049639340c5812300a24faa131c44b09ea175c8a986e284c3092c259847504c2098c64b91071049098e259843484c3303412d424b96ba0de460689f48453112c2eb80ad06a2016c12d40558896504434a84f713ea36a437c894880a31a540f689ae802b015402882ad002a0aac125883f0126048c1168be30c5e08a421a424b80a218bc0e542458a062072114c5d50b7207ce049837e80ab00542ea805d00b601545ae81f3175a3d1c1e789c083e70054028805d00b61754317805503e60974010801b089608a425986a10b66194c2498135001908a65ae843483e717545ae84e91a321eb44e040158baa014431781f30042112c1a88015021f16d471d85b8802b014411482a903e611bc00d887f055a0aac31785d50ca613a40878e511b72506468c9321002a0974435869e83e7014415682ab0c5e17540f9883f0b71090615682a904c62cf486942298ca6112c25a8d65166107fe3b4916b00fd07ce02882ab055a17540f989af006e07dc64b887f0cf6194c225863f1b7211fc23e940d0d1e12d401e81ff1ae6125c16d82cd068907fe15682ab135e00dc317835f08421b420fbc3711c0507ce02882ab03d9058600e805f264250340b9405182c207fc25a84b303ee07cc33d90851fc22f1402882f70b360f0c69442178d3e009a0b0c1ff096a07dc7f085d50ca6112c31f89af042e058407e421783fe12d40fb81f310fe112c1a89149281a078a0ffc1f703e621fc33d90850a6614d47f085d508961fbc6d489bd1b461a3c0ff81331c5626bc01e803706f2119c6b941ff8cf63adc84241f783e619ec842853503ee36a471581f303ee36a422585d50ca618fc4d781ff03020de407e41ff83ee3b2c0ff41f78d9207cc7f084b303ee0074099859b0786438474041f7896607cc43f867b210a14d422581ff03ee07b20ffc1f310fe1754329844b0c7e26bc07e81f786a210d20f9c67b210a07cc29985350baa07dc02d81fd80aa096a0fbc0370316048a0f9c67b210a04cc75b8fe1096a18fc225867b210a11cc0b081330a6a175432981f305d2339c10541f38cf6261c10b41c599b228720dbc1330ca61af40998653036e12d49b541b7803a06dc8708be323aa0bdc18981c503c700f46b941c58d3e31c20cac181003a04cc870812f0a5606520dbc03127ee175c6b6419594623a020c1c3af26d506061d48eca825f04cc329812f26d5058609982ad0062194c4718d06825f39c409980330ca61d649b540e598ea36b205dc9b7069102c682783752659027e68e8d1f0d2d02663278f5e80eb000417940639a1a5044954847a8073492412b402b81c2049a014c0c923d90006014802b00c601d48658039245625140008099129a254c058809f146502c625183691ee5027e8658099128e0a8c4a98075007248ac4a689450b8e10b40588950813301d4865869b0c9619a401c922b128a15bc04c809f0176291c4fc8a45226a1c9438f878f01ca273c2e787c081cb48ac86589f9054629145238527104e208c1f3869b0c9619a44218a430cee1aa409781f70b320e5422381e3063102ee04f809900ea432c01c922b128a02ec42180e513fe294458988a30946296c2168a3281cb01d442190cb007248ac4a283691466171c21680e5054602c453140e593f6))))) (q (q (q (ReplayFast.packedGroup 6 0x8b403181c505260a54456886280c71dec68c8ee510d6018a02ac129034a06541bc837109662eb400f844b036e175402a87ef023e00b42d7822d1dca16e4211908100c725ec46a4055832a069484f836109662eb400f844b00aa13a46e3882113da018c08290f506120ef482581d100f501560ca8129036e3c440d2837906e22eb40ea80550079075663e81bb137107467c88fa91bde17240e841b7834a06dc64741c5825206940ca8bad003e113c171825905e619020dbc01f1f2233f46548bad0d6504a60d2801f025207540e281f7036d075609481a5003e0bd40ca84b3175a11740f181f7025a075464941f78baa21fc0ca837906e22eb408f85af005a08b4772810f0b72108c840919705c61f820f1c513072a035c5f687bb0bce12bc3c191270e924d5c81e92812071075643f819506f2048c0819197003e04b463c83611e050716094887f034a2eb40e287af007907165fc81b9137106de06b8c8e8253069400f863f036e04a409680d709ee085a094c1b7034a06541b08c9317ba2d643058677032a0d84259844b038a04a415b41c5822a045c3f789a8836f06942598bad003e112c0db8bf9038231f20dbc1b703a207147c88b8718f60a8c2bb8519022a045c3f789aa838b3e4417a81c483a330f45b88e83022a045c3f78998838b17242558d12836f1fcc5a341a58966007c22580010c962acc3478f7c832b380c0ca88af0f5d06563d6868f003e06545598bad115e2f8c0f18195832a007c45d8e030966000414a85970fb60eea0cac7ad0d2a22bc5d68e030d1e007c259825d1a36132c06382bf1cea065400082f31ce9065655982f4830300d4087c5d50a6a043a016c5d5005a033c3fb8ae5021d01562ea81ed03a2043a029ca6d21fe323a028c8190611007e225801500a2007c0298bad096601541b881810cfa0f8c02186530926017c329813304e60b440d24181803e18fc00a805100a60154329844b123101563d68e03115e1a2402d90850df612cc2258d5921f9014e31f844b0ca60054028801f00a601540c083c30b360e44264418190b20c02029c44b00a218fc0298e27003e060427a8fb7003e060427b87af04810606029863f0ca6007c225909900b34c7c0f64053803e015400a86530896189c344805303020654673847e80a7007c225868907220c4c0298ce7059e505c23f4053803e112c344801500a201540298033072200d433e86270d0e194c2b68e1b1a1e096443f847f134e1f4c1438e7280a7112c344931f0c4e18fc02c8195212a45e402984b1228a08a20cac67d0c4e194c06584450626060416782d5058106062cf856880b31a24313865308962f8c23f847900a6032c9a3831319ce263c2b440538cfa194c84a9179236a49947398391050d007e02880150ca6112c31f805900a6007a03dc7d91881014e047913d1f8e18ca00fc053030222bc1b8844b0bbe007c08f807b00aa194c31f8037032a1adc17b86871af60c4a0cac44b00a612cc495807b00aa01443298a7d002a014c0c088af003e016403d805500a204d432982f724ba06541849325030e0f8412a41959ace44dc0fc8bc70b2e09820c0c053003e12cc225818108f25044097418180a6007c5d68194803f12cc5d68051002a194c225863f27d607dc7018ea50fde1a543448379030226bc4af801e80f7014c2598bad00a20054329844b0c7e016403d9085036e4fac0fb87ef0d2a007a0dbc01500b2014403d9085227a014c2598bad0df613dc70a81b70ef60d7494291830a1a307a0dbc44b0ca6014c25984930c7e005403d865300a62eb402886c500b2421489e86fb045a38540ea84f700aa02f4562879d0b2e2eb40ac820a80f7014c2598051002a194c22586870c4e1a246ff8479282204bc08f90c709261e74139405980a612cc5d68051002a194c225863f21fa20b409980590c4e19f46ff93ad228a010c14390dd0f39016602984b3089643f40998bad00a218fc7138a2d00b201ec1168b6b2822065634a894880f7014c259844b21fa04d4099882d0036033c06887f7024646242884059a7d6380c34a8379135e00da029c1fd10fe014c04e843480a707f443f843500a606dc103826300b24cb40fe8055089618fc27a85d706a2325c4d780370266071403d80af032907162eb84f500a218fc1898dad18e2268457f41b780a60164996805500a207f443f8653089618fc21a84f50bae0d444d781b706261b2c40841b78bae26bc329880b130e3bbc408407b84ba202c76c405983fa21fc22580590d2a303423f405980aa07f443f844b00b2503404e81e280b307f443f805500b213d427b81e280b326bc029805100aa194c225863f00f609743b48059038a1a14713881107023cbc0db41c598521a5a03dc63f04b61da44d381c50d2e0c4c03d82cf00850716029805900a2112c31f86851c4e10141c0405380aa166c0fe887f00aa014400a844b0c7e088c27a85d706a2325c0ff8053210a31c429b81d504ae170c0e28ed9067a055a0e2c2f70389014e0fe80550786014a111c1fd10fe10d2029c44b0d0e1a24264847f00a607fa0fec051002a194c225863f03fa1a1c2eb908504461adc142853706ae092a142c05103fa1a1c2eb844b0c7e0a12111c1fd0bae1a1c028844b0c7e088c142ce271a7210d2111c01503fa194c02a85d70b2a1a541119163109e) (ReplayFast.packedGroup 6 0x2a40578aff021e04f44bf83dc821f028c057810f1dca05941ec8411210107f679f80af03a323a40e8816302d649bc1f141f791d2074649d808d010e0fbc3b6876722fe1724044808b0b5a495c4624189831218f40e887110d2d07466c990f1011a022c69e8dc5204e3a846e4414f811a021c04581d1029e33ca0f1c2490b96419a0e8c711166d046608c893f038b12e400041b78baa200208cc1b7038a24fc0e88119000212d447c41d58976000208cc001093202240468d4d1b1e1e2c3cf81d502321fb40f188790bda2d5c6e1888883c7000424c808d0112118c1b284bb10ed07560468089265635320e8c00109321a6c31e8881096a12ec47588cf0e22046c0e888b703aa06ec46f930910050756046808703a9074639a8774838b06dc48988fb0002126425a8b4718ae046c6c741b7927e06dc117800109321a6c31e81c50e222bec6eb84eb03a212ec0dd808d010e1fb43fc87fb023607561b2846b271a0fb20e8c089010e2d1c45086e9100d071600081d100021a6c31e84b50e2206ec6eb87fe836f231434d863d038a1c446eb81b7168e06ec3f641b78112021c04587750e6e1ce43b886eb1ad636d45f885cb036d074625a8c56838b00040e287750e6e1dc46da84b50eea45fc33c8089011623745f88acf1086172c42d41c5800212d443e41b78ff6210c3f341958caa0024146818700aa06dc2e68123001206540e28ab5152e2b0c32285850cb21f2c35a85fd051e274a0e2c1c5036f048c004828d036e2abc0e08ac8836f061c14680090caa01520c3c195051a06dc62b890d030e30240d08585162d06de0ca8b6503a212742c28369036d07460ca828d038a301c5b784a720be1f145b78b2713be28d20e2c1c50b0a1e5a0e2c19516c906de2e38930834b41649b7830f0f4d06560ca81a5030f061c5c690891705061e4f481b70b9a048c0c38adb0afe2db454282831815061e2e6836b030d06de5a39089167506960ca85cd025a048c00c88af1f020d847338af0832b171c146853c830f15fc5334175995212ac32e41738caa0492091c12304721d5a091cca90b9e2a9a082c31f197503762e58a8680a32f5c5a3402580aa2f8c1f9802500aa10145f14025803e014402a85d716ba2f8c258802d0c7e41fc2478025247e037406b40518cfe2752012c4ef00aa00644418b5d17c612c4016801f091e148c91f92830d0a03748768055004a175c016801f089618fc371805106524154576864f2132096a06ec5d700f716bc2dc4055803e0bbc03d8019005a007c02a847527ee4ccc99a835900c6041483e812301ba08d2091ccfb18f204549fd817306120a8484d8b5881bb0ca482a80dc820b072c06b40dda2c61daa02ac019003e015203fc18103d901565f1805480f721fc031c019003e015200cc01909ee01ec0c640198122007c00c82f30349006600f8105024618fc016807b0122037427b844b0bc201fc8d181750baa047c2d78195030e193c0318b79003245d20d2c01f005a01ec04884f70896178403f8105046a309476a859518b5018e00f844b0c7e193c7f080630565065617a81a5032a1b5c2568ec100ee3ca20cac32905ea06520d2c2f5034905d60918105005a13dc03d844b0bc201fc048801f02ea0bd406b81a5865241540cad02d02963ae20bac105005a13dc03d80dd023e007c31f8ac5032a00949fd8175086a04dc2ae4195889601ec2f0811f003e04140918187006e468c0168b9f1301061e22590ed21fa17aa091c44b020a047c03d801f10ea1894184410580f62e7c016826c81df02bc37e407f80fe03bc0c740dd80f6007c22580dd096219f430f867b0cfe2fdc0218b9f2025037630f8744812313dc00f844b096a192c3a293e480f7007c22587a900f612d4438407b80f6047c0908091005a007c31f81050246193c45a80dd21060c4c49181c50566073c2e189370329037600f807b030e04140488121023e048c45a80dd034a035c0db81d10cfe41546f441d1812201ec090811f116a061c00f8923038a0acc0e78254838b0244090811f116a193c3d4816b02c620647af84b108ea21ba0dbd0ad06520c0c49141a58c820962091c123032b2f8c03d818709ee00b421a88d3025303e421a85d70df9048e03d8475020a007c01687a90b2a0f0c7ce4105803e0bca06ec0dd003e1ea4258807b0aba3c4408f8091024201b42ea81870fc216e47179113102612547cb941b0a16091206ec07b023e0244090806d0c7e13dc01385d50cf6061c00f87a908961a7c3f085b904b638bc1498f3f001e193c84c8af880f7112ca06807b192e0084019802d10fe007c3d4863f020a193c73981af21aa24dc0b5851101ba46645de4105805a01ec27b8021020a4f9400f87a90b2a0f0c740410580fe03bc0c9407b9c1e112ca06802d08de0e02031d0990a6a0f1a02acd73025a262a029ca5304ad00b60ca8bad003e00b47c0882d1f3612cc2258ff71b8e42ac6a28fad0d823dfc34793e30f52475401e82f310a6270a016c19506f20d8400f81a5025201540048c93005a014c9f58123020a040c1848ee71e05014e274801f034a04a402a8009032a2eb463c8c9306c241f4029402d80c6112c25987ef023e06541bc8371175a01ec0c0802d105101ee0d2801f0252015400487bb0bce0bcc3a64063889612cc3f784f70252069400f87f70ef6)) (q (ReplayFast.packedGroup 6 0x20409c8135001a03541d9802e8273003404080d101aa185430e82e7067250a2006c00d0272035430d90fd02ab18f4805413981020b7c068868b05aa0d12006c081001a0b540aa8d530d261a2c348813f0272335c5a58aca82ab18f4040800d19520b5406a86190c7e186c7058c5d0bd243f408d85210932109413a81e902aa2a945588cae84eb18fc31e808119523174705802301a218744358e511e4a2f3c15290fb1b02448c29c8c6c801b035404080d10c321a2c6fc80230bd20c840064081810207a491880d10c7a18fc17982771b062a940048a03094a37cc16d80d50d2618640aa82fb2009020606a86930c3218f431f827501020bcc01591591a920bee1dc91108103020406d863d05e60b6e65e86930d161a440a2813f013e0afc6a0408181a20a5414980810d1618f41798cbd068a32b409f8d4084ef1a4c345863d0c7e1a4409382da84eb18f42cf8a310fbd061e5ca875701f32a145a740d181a209dc65a40d18c7a03e41778de704ea1a4452a91f70c32187431f82fb22260c1482a8e77030e1ff406842fb8c7a0bbc6f386930c2e1a2c34880d70e02415213ac63d05de07a43ab8d8281f3185430e863d196a09dc13a925c81a318f42cf8a3105ee37e2017c6930c7e1a4407c80ed01a200bc21c40ed8c321854006856c81ab18f42cb863d14da03b406a8301052618643488ea905f50c0631e8ab681db18f453680d501da18649ea935905f718f42f387bb1c81035630c80d50d22444c7544215838e085465b8cdc85d31774646429ba0b6321206acca90bce390464e82831b960a6c648905b0b4618fc8538ca913d2048c3e287cb0f361ad4a238c4901aa0ba42fc40d58b4632a42d289e902461f143cd854103b2170c3b18af101aa1c6a174c33711850a6e2ee8c8d1952327414d42db91b2027a167d1130fc10b365198b4116490b265308670858f028c0548e1105520c941848eeb02ce01b214dc27313d106de14d81b6858305ac276906d158a21b215cc2991f890ace0498ca685230abc18441a1968e2f2c0d08fc2850f061c2b042858d0222cc2e58ad484e7171c11f426d84e24df2131cb070e9d098631a91a90e9d092e7e0810f1df63c8a124c1e90e1d08fe31a823e848b1ac40c74241807a076439086350e9e37bc3868bb4847f47bc091418b831621aa11ec655184108d60919044810f021c091422d8c6a4a6a114c5cb1689053e45c9141029d088e84d86110d4d03762e380dc843b048c3e2863502eb1d3c33b8128824708740918be306c221fc08a801f19522d54302860102ea2bbc91c87a30e52007c15b8a8e82eb08740918be306c221fc08a8b550c0a17fc3008ca902ea2d3c2e58a2882eb172c84d4123843a007c0ba8122843b32a432e84a51676317c5aa85ff0e2e293210bca4d04171c5c59d412398fe048c57440b99426283c09189c880f701ec05c41fd80f634120fcc07b21dd07de90e8abd051e27720f1cb5d025d073e00f84c482d3189ca0b92df0085053e38b81df270d00e691d803882830324065881c827b077c5c5412998de2cfc52c87170c0e182c1934119823208fc1218db6823335e411e8d7c821f3f04373823f1f8902c60588219044a401a058c21d2051013e0ae804f00e651143468258809f0464058815d23b2043c14a81f9211a00840278d7b0d2a175c2ea819302b200b44d1842f1ede3d647b48e0b03be4b3c62083e91ed904660ae84d30722043e320825c8163476408c810f052a01cc0fc908d009e382c6768129022e046c058815912b22d4452540b19c1e02c44a241299eb23da429d8ca914d1046607b908d009e3dbc0a38ced207d043e32080f712c103be0e08c56817b10748a340ab815e349a048cfc90a2902362e983d5175a116c05586ab034d022e0818f1880f701ec493883b0622224a044c5d3079e107c2d940878f8a18d4873407b8232232c0dc8817127e04640a7807b119602243b78087011621a4449863b03c50226044807b07fe0a444658869011a021c04582490e2a1dcc0fe408980f621a446280890116224c6ed883a810b0fe46ee407b80f6043c044808d012202f203dc10f00f605a4077885d010903be04480870116058c7844085827a2e7c09e863d121e01ec043808b010a3c744b786651e0205047904085a836059c03d810f027a05a427c815f010a03242e188d3114a07b413c80ef26be0dda042c07b021e04f4042842702d213e41f981290fc249bc74e4169811a05a20c4cc5702362d1a09ec13d021f043c03d8189011a021c04583d51e3d0626046808b124e369c49d410f89da01ec087818e82d3021c0458f1e821f043c276807b0baa05a4048825b1c6a064a05ec8c5120e23e46a6878d0e761dd4449407b815e04f403d84ed17e643d203dc1890d1a02f40e7816900f605ac05781f680f702a403d41fd87de23a20e8c5af0395073e057813d8112023404388e90122241c47c83ef1abe353205ec0af1e7e02f40e8410f82d607da05ec10f03123cfc342868d015202bc05e8a8b027a0f642d781cf0ec902f60c48f3f015e07f43428f3f017a18f43258911092e249406d903283fb02bc0c080a9010a058c0b3926f006d043e0c4868d010a07f408781ff814602a405781b502c6059c48084db030216bc3ca410f831207f4087803307b6434c8fb8afe821f06240fe8f3f0d1a) (q (ReplayFast.packedGroup 6 0x3ae17a828d095a12c469c8f5f0c9e3b5206fc00b263e0c5a046c08d005e05ca046c08d001b00345ca408d803202345a7402f81be00bc004808d972a3cb462f402f859a12b4017800901be3dd4731402f859a0024017808d255a20c4004858b15dd023600480df182e4ab47318009182e4ab45f287c509d200bc06f8115011a03ac0c6816b209203a67e18bd0811b045460b80090fee00bc06f808d02a204c47da8ca919fa4002046c0df005e002408a8db906c2305c95680e9011a4f6c5e640eb889a13a401e89831009039e5ca8757150900be0738009005e037c95680e9972a07ec4dd40e7805e002432a92ad1462167c11e80190989038628b81bf033a07e2055c00b09e6217c34e85d701560a5c0578b9f1cfa3ecc812910e805f00bc0058009172a191442f8ca9191a16fc8308283018a1954179402f81be00246548b95005e26ea06fc00913d619542cf82cd0b221954179871905c10356326866a81a3171c018c58300620a3c7b840b78af20b3204fc2c7071d02162e381ea8103199c264407b8b0605fa03cc4a9059901a61b482cc808b16fc111404189de078c9a4403f84e20872018c1df1e8100be08b8e82805714d401882af0522069c960400d9952003415e8645025a19643e28721227226ea006c2bd025a2d3a005c00b0d22003489681e8801b011400583b50056051c017800b001a18f43488d91154a057412e402b80161a4c31f802b0d22003401f825d005e18f4556402f8c7e00bc02089a4805f00bc022c719001500be00586930d161a44020802f19520edc56540418c7e002c34980e0807f0574005402f8c7e049a009c46121f5002e009863d14620104006869104ae00bc01f827d083e004c01180410d261a445d88069008a03cc0058bf3010a037c01085a702ca40da034c0131b1618f40808012808b003408c8cf519d608ec678403f802615bc30c86150c7a158c536402f802615bc30c86150101004e020800d008a004c1ca802f07520ecc05b8e1d19ae378c6ca8e2900d21ae4893920d1752152420a84171c7a2e94720402f8026010431e802f1c6e364401f8596805f052c0174069843e4312017c0450c7a335c2cb861b1a8e43f48f08cbc8027010431e80130b3e335c6ca80ed1c6d004e166863d093201a42cf8013005d01a631e859f19ad0116022806902aa335a034c045001a01a403c83950766378c10f80eb19ba1afc38e80d080f350fc6fc800d0d1618f48ed4069808a010431e900b1b29011604f8549008201141ca8069195e36546c68d91075602dc6c480e9001a35f431e897d1aea050c6c182f305aa34d2034c045072a027c2a4800d00f232e466b8cc119920eac0348cc5069a0354109807b1965035603c804519ae0eac662809f1992003465c83950a92035465982012861035666483ab198a0d340348cc1072a152403dc55b19b6105c1c6914b001a32e40cd807a80f3027c022814b007f0e542a4800d1c6e33446ef8e23075600fc10f80eb1c2e01e41a686b9224e44c41c684171c72156c6d581c723410116020863d059a0354022859f1c6d01161668041001a18fc0768cb9198233241328069072e33141be83f3080a0f9c6668c9f081e01140738243033605e2076c2cd001a18f431f869107460e7c7098dd906fa101412e8d0104862a7a06accaf1b1a0e7c6c8409fa882335c0208d951c1a027c05b80d481a300346f180d11c1903560068de3043e03ac01780790d7e1c74068c6af1b9502de0688cc5009632ba04fc63d013e0eac2ca409f808236547068e2919ae00fc0068de3043e0994349868b0c7e1a440cd809f081e38cc723835507e634247d780b71595027e66b800d1bc603ac04f81fc80830354020409f873e004a020c0410ade186430a809f026a15a204fd42b008102062b4942a808302041ca800d0d261a2c34880ed013e378c70e8e2900820d3407a8acb0276354c09a8db101f61aec4be4135801a1a440e68d6d03d103ee0068de301d61a4c31e863f1b6208646e5873d08da0af407d87a92772236207ac00d1bc618fc6738db11c6a25f407d86bb08da372a04fc63d013e165c8ea80810766003434582f701ea43e41a340f58c3643f2076c08119ae0ecc668863f028e304c6514081859a50fc040409f813e37ac06ac05f001a18fc34881e910b20e142028258813f0764006863d03d2373c65e804101aa37e42cf859707660e542a48ded1be6027c008897d01d31ae4893920c813f1a4c345869119ce052404f40d5993200346e782390c7a18fc1128d311c161aec2fa9171195229a4525836b1dc628fc3678959015e33e2017c071005e2482068c041007e3622040c9c7005f00bc4b88cc8805f0e641d08cc480271a4c345869119ae38dc0a2813f1596004c6a9401b86d6117a006c63d01da402c076801b01a202040068615005e04e409a82bd01aa186431e861b25224e0c2cf839501ea052c6d58e071b2203a4137821481eb441c43581e881db003430a80d50c3215a200dc00d0c2a035430c856902aa02040068615027204d406a86190c364a3c9488279270603b407a908d00363aca076c00d01aa020409c81350d2618fc66881471946049c30980ec805f04e400680d101aa186430a8339005e32f407a879d1a923b4c2b4402f81a20ce400680d50c32185413a802f0ad109d60a58df2805f) (ReplayFast.packedGroup 6 0x195409280e101ae002403080f5010f04a464685bf010d03d606b81230f9e1d2c3e2872100122fec5a791d104ce0c349218bd081c3035c09187c5001233f413040c1803e049204fc1c101c101860048a6a8097175412b80c104b5005e33d815504a500260048175003204b409a80098afe012c25e8017025a05d44f485d51ef60024030809f01ea03e40da8b110cb604a207cc4bd00c2005c004809f16ce03e450b409f8b8e12f400b812d02ea27a42ea8f7b0b42018411c8b770c8a19643e287c30f9e1e6c399872b0e96027c5dd81a51206509a04fcb770c8a06d47ab8128809712f402540179952005c1ef809f02a2079400b81230f9e1d2c3e28ca900c2171c5dd822d055241340ba817d0685027e00b8061013e453c03091a9047d027e09187c50f3632a41a986010c0e027a0a8c01719520f7c030815900c232a409187c50f3605440ec9237189905460f2801702461f1465480610f7e2eec3df81750baa19ec3cd867302a22f2c0ec815b02f108b600b8ca900c20f7c5f041e58cf209ca04fc1230f8a0dac6ab834a802f005c025c0611869005e03081e5045a027c15480170252288c0df401783ca08b404f82a905f2048c3e287ab0f0e1e6c6548175047208dc47a8c6522760efc0258363002e0c242249362846f0794116809f02461f143cd8ca9246e319204fc2a902ea20ac2e381230f8a1e1c3cd8ca90baa1efc184809f036a053417081d902520ef44268540845b171c09187c50c6a3ba43a741e580c2252a0a0c0c70281066627a932311e104d600f817480c3018414681230f8a06640ec81df026a05d42eb87bf052d066614681230f8a32a41a188b2823313e40b3819880c30a3409187c70caa09140f281190b8e08b4094869f00c104662e38245051a08dc6ce8118832312740c841e5851a1efc09181e50f890916146812316ae19d44f1423782461f140ba82c30fa204a20f2ce89161d05d60b9800902461f143cd8ca902ea3b7c91b41758b8e05d40f28bdb13b107962e38173001232a409187c50f3608dc2a0852503ca1f2c35a824502520e742ed8b04848b05cc00485c7010d08de0b980090b8e05d409187c50c6a38548828a788353137409441758352176c0b980091952048c3e283310b9e1e6c31a81e51dbe2e042a08525073a05d20d4c1730012048c3e586b519522a8c3e2833113e1062e828812882a317348cd40f9857a27a42d080090c8a161c32a81250cb208e43e287c30f9e1e6c399872b0e9603e4283815103b235a40d28b1a82a30af44f480090a0e19142c386590f9e1d2c2ea9427163503e607c857f12e903e632286590f8a285458789df17a103165a78aef050229aa05ec0f9172901ce039868704ae01cc7e380af02ba19ec0c5861f0c52265433e81290cf609a43d24073817a01cc344867d0d0a19fc1a3815d048902f618980bd0086054406241979a1e064a0a8c689049a24e40c740c58cfa19ec46993a6817b1a2433e867f048a0ce4272819701461b4c3518ac70cf619fc3148daf19d102ee5e090fb167102ae055815d15ba349a055c0bb0156054458f80c5225e10cc215810505e502ae05d81510156091c14980bd0c3e189c44c818b1fce37f42b1418b8cfa4eb48be40bd85260a5489784f302f209440c7818b017a20520c5c4b7017505462618000817707142799005031606a405182cd015644bc34e82f3046e2c7c05d84e5020a387c40581511462167c0ac884f1d02323c51f86f3219108de0c584f3200a09444058224835313cc062831304a205e20c5c019038a02ac279869d04ca05641be818f27f64014518859f03523b3c81887a905ae139416a8e15046e2c7c22983cd03150b860b381d1039616dc135852d27a906d60b584ed036a0c1c42088cd10710b6e322849d18be00b424542a7995216fc33a90a2852f4c941e04279800a38443f080a7064909de2eb84f102f109d66ea812884df18ec3db4267854e1c32070c517110e45b420c826701c1011633a80448017002c97f41b1801606c2029c00b00a5039600580e484cb002c2b942638016215a086c00b021900ee005803a8463002c1184253801614c2013c00b004d091e005885e8487002c73e40fd801603f211ec00b10a108ee0058986844b002c422421f80161f92030c00b00c1086600588ee842b002c5d0421380161562100c00b121d07f600587e283f7002c47e41f9801626820f1c00b1161072600592ea838f002ca0441c380160a5a0dfc00b145d067600592c48337002c5164195801620420bfc00b1db105e6005916482cb002c8cc41558016389a0a8c00b04a505260059098828f002c34b4145801618ca0a1c9cd0e161bd209fc70b16c102465ec8b59191e2bdc0488c948277072465a40b9817227bc5348a7113b6024629491c70e4a070c15281e101222a8209cc5d510563844123880920b904d68ab88b282632b7c501411982461f1431a82628203002c3298d650c6503ee08d88d1256903b6171830681d713ac094402f81da0234146837d005e03ac0ca82cd0b0a04b406b863514f619743e287cf0f8e1d2c07d8b83167630d4a19934b0b9a4a6c56d81d9025217540da9427178503ee3908cb116ee30fc59740eb811a0654166802f0caa03ac166808d005e2f9c25080f50b0a0a342688be081eb19145b440ed811a0654166802f0caa)))) (q (q (ReplayFast.packedGroup 6 0x334067832d0cf6014c34282eb069106b60d68aa88487192c44642418c6e207a11fc5c71fd108e617e837c846f13d437142358af6211a086c2ad021908b69bd83868457147c7c042278b8e075a10ec5810599084e5108b1517ea2e9c58c8bfc841b0d9c166414991ae282c0de895c80b3052402c419982a207840aa4103a5b63ef2023c02b012602b41fe80370332040c0234209917a00ba0f2c2b126ed001e00389b08177001c05d41d7800e323a0a1c007028502e600380b88123001c048413f800e04fa0e7c0070491072e0038d728393001c64941bf800e2a920dac007132d069e003856a834b001c32141a1800e41f20cbc007217106460038ee6830f001c2e84181800e268a0bfc0070f7505f6003899082f7001c7ca4179800e4e5a0bac007111d05ce003886082b7001c4a04159800e2eaa0aac00715a105460038b2c8283001c4cd4135800e25a2096c0071619048e0038a7481f7001c57340f9800e219207ac0071809038e0038c4e81c3001c5ec40dd800e320a06bc007173903160038c66817b001c5dc40b1800e2aaa046c0071781021e00389c280ff001c51f406b800e2a32030c00712e5017e0038a4a80a7001c5ab8053272e1c5c6474053800e29c2024c0070ec6323a01ec007191500ee0038af6805f001c5ac401585d20a6a007c44d0251003633f82a9028900261478b68800f001c004904b001a0054043803b00c218d42c682350f8a003c671874e801f13e405785c3032e175429a8ee5059e003a00ac007001a021c33d80610012195400a904b005e16342e58125122e174c06b8225050d00be0048aee802b245c04385d3000e0024825801502461f14654800d0cf6195431a8125044a1d3c06e82ff15c63ffc14240158caa049409187c50e420122003c02f0076195400a803d0b2e014c02f8299231e42040f4800d010e01840ac81d7042613e45d68965067e0cf400388a919b1017e01d801500a619542cb803d00c207a4179905280a7083413d941a807b021c2ea800d02f600ec030865514da165c7bd81b5046a1f2c381803d11ce014c469826b00fd014e0ec82390b420a0c149824d044e08ac3f8833901c6405201ec655007600242cb80870baa005401c806105de32242be8b94802b021c006801510563854029402f801a021c0178e15105600f4029c2c7264a012e65a87e0807b00bc00ace1502e50036004800d009603e40438009024600543e2872100a600f40ec80e080a7021c0258015195200ec0048655024e21ec2cb8f6f00a60bdc24c8e1501f5014e004887b024e012c043867b0caa3de47b78c5304ee0bda025c17300c2163401d82350f8a1c8402580498092245a025c0610b1a00ec11a87c50e4200245a7887b0eae0aea024c06100122eb40178e1501ea2d3c1528bd0807f0a241478ab88077002401f803b00c216340c3403b810e012429681cb1dd61754004803f011a19ec327802d00be03a47dd82b100a601ac025803b10b20a7c8908db319a9012e025808680d7193c25b887480bf002401f808d085a021c02483c50cf6195402f81c3015e234c34f833d070d017e004803f011a00b466a4049801200fc0468395010e19ec030805f00d62eb413b8bd1172a31fc62f89090f8a1e1c0248603025206448498153137501263c38779093a0f9c2d0800909f60cd409484fd03223f7c73d89bb0092054c1b7406b810e175402f806b04860564004803f011a412c296867b0c9e114c0a2862b0ade02c427d8b9518fe191416d843e816314b4327867b08a605143ae849680d7021c004803f00be14b40c080c5222215bc05e405f807e021c02f80b1030201ac062c52d041217949ac406b801200fc73b80870a5a01ac94740b180be00fc043867b0caa03140e1869f015e039c1e285d502820a7412c405f810e14b40d3803f001239dc02f806b8bb601840048bfb1952338c035405f9cf2021a01fc0b1122e00fc04380b10542048c3e287210a5a017c10e8def056a0764025c1590095017e02f803f010e0f1405882ad054218c409187c50e42139c07c82b503b200f401383ad15ea0adc08a80648163017c21682cd007e0aa4058812d0012317a096cca9094203ea058c05f09e2021c29682b3007e0ab4155863109621b8a02fc03f0542048c3e2872100c203d402f803f025a007c0048655181e335432a859f010e19ec0e184f90d3e021c2e98ca90cf6018432a81cf0e3240fc76d82cb02fe02c2096c2a9195200245d68c5301f70024825826c81eb00245779365169d017e48b8087007e0ab415582a90c62048c3e287210ca219ec00481a12096090407a815903b200ec0f6805f281a03e43868bbf093a03ea07cc009169d03d601f82a90012048c3e2904b0482021c2ea867b0caa18d434f874f199e09c2074c67b028a3bac0e590910392072a073c52d0566032406c88e0807f021c29681bf0cf6248c01f40e190f60aea06bcbad005d021e04381230f8a002480d8c8c810f021c062c0090019021e06b8009191a03140558c7f01d203840048086818b00245a78c8d01ae32a406280e71c2a2f42074c009191a16fc5a780d701ea048ca1e80e90f8903d628984ed00122d3c06b8ca900c22e5407389090f8a1c8407c80af04ce2f440b5929301ea42a207cc00901ae32a405ec15903b202f207ac6ad0581038600482a681af) (q (ReplayFast.packedGroup 6 0x458c0df81e901221e1407e80928147025401a88af200a025401a88af0ca6007c225831301be027e0df8a310b3e3f6a049ca310b3e02e403b8e96812306fc0f48a310b3e3e1a01ac06b08ea112c495801f011e02540cb8361012601ac090811f022a00d41b988db012100d604a806b023e048400f808f032e0d840498475014a028c329844b036e099c04f80cd006a0d641b88219042a159421b40cd83220d8422588290336072478181d68163236c9ca40a58ca6112c0d984928147023c04a806b023e027c13d818f050a0d8400f81d70196109485b80cd175a0b34029409f8ca6007c5f18ef306da0984406827b031d025600f806b011e04bc5f181d7089606440d29369005d024e0eb8023118e05ec37b8174811f023c0358005025e2f8a047c0051c2a072a035d3e500d502261b08e03041901ae43f801f032e075c329844b27d611fc10e8e4506c2022403580f902e603ec04780a3016219e437b899d01261d843c987b30556027c00181991aee325c41281450a4a28a2049c79b0ea23c3c89d81990392014c64b889a811f06ec09a4089805e112c23f836103ae4fac10e81e11a6e1e8c39482b50c164da203fc2c3114d012e0aa807f02a20a0405e40058096003c70a8005009b29b42cb804985e6073a002c049001e385404784f902be01343d4816301ea0ffc051867f01ce001407f80a503d206fc17980891e2e07e404a408f8146012470a81d701ae048c0ee8583046a0a240e48435047e3e040d3408986823acc0f481bf0185012601781d70146078404480490b9e003c2ec808f0cee0b6416389cd043a0d847d381a6811319fc044408f82d60c240b5829109e6023c31882b104e6024c06e4049801e174c02440db9e9e3cf2051c00f00750226112804a809b2bac00783ff01460a4407a867f021e032c08c818f031a169c6e0800504220534185823b009a18842dc404d91fe041c00281c901b602240a28c9b022e153402681830ed102260368088829b18bc04441198196003c1ff83cf1b81045e3dc8011044215447cc410f831e2fcc00783ff01463cf207ac67f25f608947bd83fe81bb169c01b40a386120c1c3179018811f095c134827280970494007c00f0156028c0b1816701ba03d4029810f0646023c025410f8baa4bec71687dd035103d6051800f015603740b58163029a075c07a8e2d11a6009408c40f58146037400780ab02c64bec1918429001e02ac01281d7014605ac0a6811881bb003c0558025060a028c0b580dd0886031206ec00f014605ac0a680ab03ae03743c480f500a6175417083bd1a9a031207ac6370b824a6a06ec02f01460a840b5814d03ae18dc85f80dd00a60ad43ea81d90b86038a06ed0bf001e00bc15080a301564b4c2ea92fb03fe0e3a051c307001e02ac012800f01564bec27985a7031a2fac94f88c8801f037407181d70c6e028c007825301ea1a7c0138179048e006413981a7092103d60078253014641b45628247022e04a2007c0dd0cee003c02980e3077e075c33b80e30c6e1f6400c81a6801f028c0eb80dd01c6173400785d506120c1c150830d021e082401780f503b244cc1c440a381ba003c0b1816b02b614b42ea80cf1dd616e40518f4f10b20e3a0adc16b029a03740eb80530032046607180c5034e0aca06ec0af03422e7c7308019015e175c08c400f81ba05ac0078b9f01c5003e06e825302d607240eb83e702b6014c0bf817704360ef400781a681bb0374029815b83ae068407185cd0baa0724293815b0cfe29b40d687b30f3648e46b481a703b2333c473869e835b07942ea85f722da176c14181a984d61faa0d0c5d50cfe02bc27c820111a61a7c0fc822c81bb072406e81d70342038c2eb8501005e1df400c889f018906861df81778b42075c0e4852702fe29b42d4411784ca099c436407583f61a6c5d685d7015e3bb412c40678d3a019c278859714da045c13b802702fe179c721406783ae068409181c900ea019c017411780ea075c0e481bf0dfe00ba082cabf005d02d6017803b01c608347d1409b9cba0a9c7b540759eea01d40e28180810306044a2800106260a1c0404075822a01d4055869d09e606340d68d2701e6205425b84b9286a026c70a8105044a101c05a801d022d041669387691015026e279869d05e608cc88f809a80eb045428d869d00ea0d1c69384f3031a06bc34e8e1f02ee0894370801d10ce000497b8cde80eb349c079869d09e6387c897810500ea219a08bc27b035103c60a881170281026e1a4814701e2094404d42cd843a3152165c21d13150b1e31b8b968587075c0ef802e801f003c13942c18ade29b49cc864d058228042c18b8e858315ec2b889fe801b194c00641a9848e06a2159c44307d50aae1d382cc854f0e6c166407780ee0b3214fc39905990a6e1d282cc8527128c166428d89360b32143c58f05990a16263851084f7131c869412989be04a2139c4e3025109c61ea812884db0f64094416d82da04a2134c3db0251099e286812884cb143c09442618a0604a20b7c16f025105ae0b5812884af1164094425389da04a2126c4e9025109262738128848f114c09441b78cfa04a2087c3c5036d025604a810e825f017409741698baa0b3a047c08f058d058630f816880b7016c0b042458b8e4f72067c3c509b503362e985548087024c021891d0cfe) (ReplayFast.packedGroup 6 0xb40888109002e2b64754402d85520c2499292c30baa3dec03681d11d520e2c00b402b804a00841548309264a17547bd800f00560074019816f005a02cc06580da805b00942ea8f7b004200ac15483090222384416880a7027236ba015c00f005a00ac83190c2805b0aa470882d30baa03a40368057052d008601a80211506003c01285d51ef6075c01689011d6a076402b802b20c6206401b830913c205bc0e48677048100b601a800f004a00b40eb8731005e133c04380c501ae2d7c071403580422a0c0128be90fc100860078025005a079c9af8305060e16c4010838f0fc205a457e915f05e1008618282af05624d7c0f38423060e17547bd8035007a05b401080ad03e5008605980211e9d00f618282b126be079c21183070baa033ca01908104e23ad201ac30505620c1c02181e6805b17547bd80350c5e0ac42dc803d060e01040168043818e0284a0182691031010631782af0c620e3c3f08169053a031c02d81ec807b00d431793591dd617542dc8a8312f6033c01691f70fc100b62ea802d020500d62ea832f060a30440648e2d04fe3ad43f085b7005b0f4c0234025807a05e402981d70c6e1d043c78529005e22e40914019800a0062011c24704c205ac094401f84e209ca00cc019005e048c51281d680330604005c023001628c4011801f05e601040118035005a002c00c802503ae01241b08043245606d462a86f900f2014c7f08ed480930104005803508961d6c21a4041806a002c21a8041005a006401287af01390106011801f05e611d4020802d004a012479d90b3009d012601181d706c200942388c5500a619ec225848900b10106011803500c600b201ac02d003200943d7887e805b008c005801f0b3e0122012c02d0096008c0e58025024900b6021802d0bae100c020809c805b008c02181d70016007c225804d17c61d6c04e8115176e3b8415f8041005e00b42e38034805b008c27a800b03fa015412e80ed067600b46004055867e167c6004041822a008c0eb801f032e00ec02086070209013602184050046002c00f82f304b6027a025c04309ea008c005801f0032012c0268231080a43647708193057e1bcc0df8f84809b008c00c844b1aee002c00f8be3013a438477082bf0121012e01180190249010e00584350086008c02a887f022a002c05a81d68087002c011801f086a12c469c809900cd01060cb8143005d00d687d8191027d00b6011859f0017002c259801f08963fdc011802d175a061c0e481d70b2e29b4293802303ae18dc0df81e90a82365c84e400b8966368c1268689089636a40168bad0046007c02686c10c9e3eb441687a9001606c408583fb0a5a0bcc0df805306123f5c1df804a8047008c32584b5003e2e8a011c4b50002007c1768b30803f007c22580230d1e1a2427784f7049a13d401a84b500021c2465f856f008641240a486770ca641d429280410289010e01184ef006a12d400084f7131501063178100806b008c27b84ef089600d40e58e1509aa345c6d74035804613d400f8187213e075c00f84ef008600d40dd80fa806b010c27b824d0cee1cfc85f84f509de0174020803480bb054407892e0806b13bc01a8d60808713dc00f84f500c2010c09a40418cee1d5437581e1012e2d1c0208115011224b2021c14103c200d61268677006901060c281bd02a62c6c575812c806b273416381150111008e0118929004601ac01a9349025e047c02e84b50002007c22580410ade02549e888bf18a201b414c88850bce00545088fd08083008c01a84b50002007c02080430532221450881e91f9d010e01a9349003e010425a8001008607a40cf8a110d99010e02086530896007c06f806b006a4d2409780a3004612d40008299110a28447e286630202051c45f8042808301ac01a9349025e194c8018041117e0eac2cc40438b322eb42ec4041803e00d425a81e926921fa486c844b02021d5c366402380d600d49a4812f06c212d40008115003e112c01185250c1e14a404a808f0fd2010c0518b57056e1c943c7804080874a840218100811f112c01a9349096a01ac0118525012a0004294812f01262d5c04780a2812b194c2b787b10cd21a1408040938046183c0358115006a12d400f844b0a4a0adc392878f0a524d241b080930e12010433d81008127008c294803526920d84035801f107a028c020d3db0db2151a011c0410896007c0358035096a00049a4836100ba07a4011812f023e024c04a80a31616171c3ab880e8147047c02e84b511b601b4831835b06e216e43468a80812b4c6c03683fe812701ac01a93490896007c25a800106c201040f48023025e045405186ef0b8e024c0b580a50ade08742b8822b22ae0252052cfa30a7e3a2c4e440a38896007c0358035096a00049a4836100ba01040f48023022a04bc08f86ef0126062c139835507e602c2049c67726920d8400f844b0b8e024c2b7821d0ae208ac04ad36913ad024e31b891a80470a6408a8023011e171c049408f90e607045a34041806a4d2425a865320061fa402083ab0ac9010600f8035096a1a640f4806b0082047c9a486532006067c2b7805d06c2000408a844b175a119c14c808f112a23cc049c315157e4a62047c373046e20940ca82070cae058201ac0c1012a00d4457808f00d6047c09081150ca6007c22589050146))) (q (ReplayFast.packedGroup 6 0x4109400580ea001201fc001007d035606a800481bf000450840dd800204ea06dc0010665035e4728004819f00040fb40cd940a0012065c7b10009031e00091f6818b000477640c1922a001205ec001225502ee000898a8173482c00240b59dfa0012059c001141502c60008a1c815b00049ea40ab98d20012053c001136502969e7800481473d2c00240a1a1d6001204fc7070009027625d80048137198c00240998d32001204bc64d00090256325800481271924002409189820012047c001131902360008a1e811300045f3408780022f7a042c0010659020e0008b1a8103164c002407f80020a6203cc001144101ce335800480df19bc002406d8cda0012035c00116d1019e0008bfa80c700045ff40618cc2001202fc001174d01760008a1a80b70004176405784a6009a00cc019133d015600284bb00ed014e9e8800480730004101803880a32304032404f83860df2020c077002e3b0a01dc00103ee0ae2019c00103d21d5c0fb82991afd008e00081e90eae07dc14c8fcc803f000400f8a630382289a00fca6b003e290401986770492455c4f88023007500ce0028033003e290453585cd0d3227c401d84f3004e1d5c020820d058d01060028699006629ac00f8a4113e200ec27980270eae2a6c1208a6e8067001400f8a4114d600cc54d8a6f0082093c5264041800200140198a9b14de29ac00f8a410b9a18dc164856f008100ce535801f006627c2022c4b90009007e535801f13e100ee01d895a8083081488b403b807617341b587b4803f002c526801f09e203ac53186770109007e0008a27003e06e44ad401f8b8e007c0028699043e28540058d5b1499007e531800b149a07ac33b91571e2a091c0b5801e80672904019803b80162932019c20d0b9a2e4a017c07700f500b60058c57168e31fc034821d03a64282015c2870b92493a00ec00500ee00bc72e86671cc9006662f801918ae007433b8216803b09d40024019800206f45f34001800a014c01680190016075400e8001140600ec2eb812710f600aa00ec005005a075401981df000300140168287003a00043338077008233b474b4041800a00b4143800b0082007417580010cce304c8ea83911dc2442a016c00500820144002800b008a251400c8a450b8e0104019869b040200ec506802d114d011600281d5000a0064005804118ae29142e3803321f6283434d8435040206ec4a6402d8066002c09840198066006408d80050c161824019927d00010066019811b000a007417580450b96171c00c8a99000a16f4000801d0cce00cc24c8b13209203ac0164019800a00740008667003216f47008499006616fc2e485c7009e2c4c075805380820014028c1d50869013e002801d05d600cc0008499009e03ac6c0889d0f021ca415b82bb054207645c88b5b184e0c12027c005003a0bac5b84045800a000424c8223006500ae002801d0002199c0f8802e803b001400e869b04850076002802b112e0072015c005009e011444b802b0066000424c800b045e256c5268a0700d23e7a027c005008a013c3f48a5a809f00ac02281bb12a501160028897008a0072024c00b18bd011601580330092077c02780330092077c022404d8fd20012022c005001600cc00084990d360d241a2831d0eae317c4948295008a136c6464049800a013444b802b0016049c7ac839100910136005802b006621ec0268607029d013e005887a809b002c01580330e2e21ea00ec0050fd2001434d8ee100de001421a801d08021014770804d169a1a940288ec70056002c49e8171009d0146002802b086a0074200804d169a1a941f984051dc2107467b84ff009f00ac005893d126604ac0f78853049625aa026d0d9003b001434d801d06921bc421a84ff0bae1fd200ec02b0016049c4d2801c80973f547e982a71d1d012603b8e5c80870a941518b6280570124055802b008610d2024c0050056010c34d8c2b0691011e0f487570185010e00281d5000a1a6c020803b09fe0d22020c1c5000900ee002869b00e6070a01bc6870d120c4c3b490d901ee1bf2019c9f1000a00040ea80770066002c24c8b4f167601a42e38035855636fc3b04033800a075410e828713d500be03b82871cd100b600280191c0100ae0ea8004803300140ea80050cfe483c01584c9003201cc36d829f0daa203465040198016049c00c402b800a1a6c26989630105006604085f0802f00142b793cf050d003e7768a2a800f03bc5f34005801600bc002801901c100160028227030243ea002c005002e003c003802b044e01fa015c0050236017a002c005002e02ac007822721f62f2c05d8191093e088a00bc0190076048c11480e0800f046c0464005800e00bc002817d044e43ec0154007824a0014043802f044e005c0c880c5000e047431d87550efe1a0c394891f2686184405e846903ad001e017863b044e005c0c886830e52031408e87550efe4b2400381d7085a01a2003c729002e00140de8006800b089c062802d00760014070802f0452048a016c01701c2356c017402b80320562003c00700a100966b681cd15fd00862a5854f1d8a004413e85ee803b026c7b44017804a005c3f08ad30041005e012802105520c249618e110baa3dec0078017003a0284a01832504da107c2db4017801e0094010802b05520c2499285d51ef6) (q (ReplayFast.packedGroup 6 0xcc000814f19f9005600a801d0236001a00ac025003e003400380090c7600ac2098aef188600542eb80af018e0962012c0070e2e007a00ec0070012007c01780488003000402b40198002035a005c00b137d00560008262802700040e1401180163182006c00b0042003400f801110f6049c0d1801c8023002c006829300310036003800901a2007a004c01f00160004010856f00ce171c0068089000a001c0ef801100d2020400a84f9043e017c03a802700fe07a4004801301690056005802100ce0224008806901020014003808f023a2892008c00b00ce171c010856f000e077c2a387a30e524e74044400d8016019c010856f0112003403480072876007a006c00b004215bc0448005000e020400f813d010d001601880670062009400681b9000e007c00880311376000415e854909e602ac67e802100520b042f38015006a001413740358002070c1db86ec802300c457780cf00fe008400f800703b607a405a814b0021000600080208063001c0d5801e800f001c00f40298b320082003cb4f004200a4003808100661d5c1208b52800f00c403480830052001c010856f0eae08fa018c00b167500a60148021006202040418b531e1e1e8c3cd874b0f6609142ed85dd16ae4744186935f09c22c3a014c00b0042000459d836b165e00dc0148034806f19dc33c80eb03fa2c3a01ac5c7004215bc31b8de08063002c0188069167500c600585c716760084000800f0ade01dc1498031058a30b40278ecc8063002c59d8127134a34ac3a1402d81020082014c28f0105008600580290042046c044805303820622014c053005100860108083004207040298b4680532d1c0e0808280430084029801f144a00960e08c7e8043007c5128066802f088c304860b224900460d18e8c8003026c000400f817e0002006c05b0001001e145828f138900168d480272091000602680050062003c00080070122020409380b1004a005c6854007800a000424c800d0ade002c05880bb00ee171c0088006801b0014018804101610016006800500620c4c0078021005a00d4062843509f200dc16e80390c5a14bc2ab80d5107a002c09981e304723cac01480df009500e600280e5000100de002809702ae15b201ac02d00420034018800f000a025c17282ad260a00043dc8f3b1e32392c01a8c01053617cc06e8eae806b00141898097000201840e3804b086a070c06f402981520952010c001013a003c002803106260034010841f012e0004712843d086a3b8429680f309f208f42e9810d00ca063c78c827b04e2102a010c005012e0004154924d0abe0392006c001013a003c0028001086a00a47708021010a018441e8035040e0314006862d0bd2003c0028035018a0b7c010883d00523b8404284350062389413c8046801b13e4002800d033a14b4240803b07fd00d6000800f004201840148ee1010a001401a800d0a5a159a01ac005000212143114021886a00a47708201010900460348034801f003c000809d000a004475e803701aa3b0c347829f086a008475d80db080a0194045818e8023004401bc001013a1662008c001013a1da4005800501aa1a3c0288001013a002c09380db016e3dbc00589a4801f007c02a8000800b00040088313001e01840028485013a011404a800b1dc200a421a80c5026e059449e91d5178e012c058826301bd003e000809d008a3b840028001012a01cc34780450f52027400582bf031a003a008c005019a0002007c9a5024e03847b74005800202740268039001e024c0088001086a03147708ced006e13e401e85d7015e3cbc5cf8835000a114402c403d83d2235c061403b8bae212a01cc1c10072002c04440398002027422e8011009a000401b8ced086a00e403080411802087404640399e76070c60980b30185003e000809d009a10d400f8011009a00e40078029041d003e18980010076070c030800e807701fc2cc8a2a8073000401c83b90b3100e60ae80110072019405c4039976e0002008c00b002100c66768000805b0274000402580ba3dba008c00119da044a004c03f13ae0a2c03c4001803e00240718001001602942b7801116a6318464481df144a11848504011809a002c074849f167606ac62f40018012000407180ad1bea007c051868d0072034c5a9871719110026000804d0189000600f80010126027c040806d0d1a1a3c04c802d001600241478067011201a41468e6b00fa40ba004c001013e0204049806d0132002c016801f203a374414680088003032c2b7800116a6018c00f8c89051e171c6e88482800300ec00f8025002207d400080c9006201c4035809700da1a344b040318076007c012801103ea000406c80c9178e02f40ec827f0bce00f401888d3014d00f606080ab16062e5401e804322ed0096050868d004a00ea000c00101ce42c406787571f89000600f801103ea03b403780970002279a076c3e501d901ae5818b9500f601aa076c5ef017a007a074cb47035631fa05ec01101d2097a018c01f017a10d421d80e30bde00ec073801101960edc12f803101d308842a891ba806331245a98c8900c61724018403b83d21d5c01d40e7841e42c404b8aff00d9038e040809e80fb41c403e8fd88073008c01c90cf004900261058c5e80030004004400f8002003a003c001000d038600082ca80eb) (ReplayFast.packedGroup 2 0x200b40028007001a322400880030016171c00b4003800e003464480110012000c010800f0b8e007c01181df0026006c624400d82960026004809d000100260048001003e0064003800500f63222000c00d000e007c00a86770c0e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37863 : (runProg 6 (evenMask 217) (s37863,get4 s37863 0) p37863).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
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
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h56 h63 h64 h76 h80 h84 h85 h90 h94 h99 h104 h107 h114 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s37863 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4084,Z7621,(R u1 Z4 1)⟩,⟨Z943,(R Z5097 u84 84),Z943,Z943⟩,⟨(R u104 Z1961 104),Z5648,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u57 Z2939 57),Z6572,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4283 u90 90),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1177 u85 85),(R Z5198 u90 90),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨Z2188,(R (R Z5849 u63 63) u127 127),Z2188,Z2188⟩,⟨(R u62 Z3181 62),Z6762,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4633,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1472 u30 30),(R (R Z5321 u90 90) u114 114),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z6074 u99 99),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3509,(R Z6905 u85 85),Z3509,Z3509⟩⟩,⟨⟨Z657,Z4971,Z657,Z657⟩,⟨(R Z1761 u114 114),Z5471,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u56 Z2678 56),Z6360,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3715,Z7204,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4147 u84 84),(R Z7696 u28 28),(R u65 Z23 65)⟩,⟨Z983,(R Z5122 u84 84),Z983,Z983⟩,⟨(R u71 Z2018 71),(R Z5696 u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2955 121),(R Z6632 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z285,Z4343,Z285,Z285⟩,⟨Z1235,Z5222,Z1235,Z1235⟩,⟨Z2256,Z5956,Z2256,Z2256⟩,⟨Z3317,(R Z6811 u99 99),Z3317,Z3317⟩⟩,⟨⟨Z484,(R Z4686 u114 114),Z484,Z484⟩,⟨Z1585,(R Z5356 u90 90),Z1585,Z1585⟩,⟨(R u104 Z2497 104),Z6136,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3564,(R Z6978 u85 85),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z719 7),Z5017,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1828,Z5510,Z1828,Z1828⟩,⟨Z2719,(R Z6412 u28 28),Z2719,Z2719⟩,⟨Z3782,(R Z7265 u99 99),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4192 u90 90),(R Z7765 u28 28),(R u1 Z39 1)⟩,⟨Z1083,(R (R (R Z5147 u63 63) u84 84) u127 127),Z1083,Z1083⟩,⟨Z2083,(R Z5741 u114 114),Z2083,Z2083⟩,⟨Z3018,Z6710,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z317 7),Z4416,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1358,Z5250,Z1358,Z1358⟩,⟨Z2282,Z5994,Z2282,Z2282⟩,⟨Z3359,(R Z6844 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u16 (R u12 Z553 12) 16),(R (R Z4732 u63 63) u127 127),(R u16 (R u12 Z553 12) 16),(R u16 (R u12 Z553 12) 16)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5397 u90 90) u114 114),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2582,(R Z6194 u28 28),Z2582,Z2582⟩,⟨Z3611,(R Z7046 u99 99),Z3611,Z3611⟩⟩,⟨⟨(R u16 (R u12 Z777 12) 16),(R (R Z5053 u63 63) u127 127),(R u16 (R u12 Z777 12) 16),(R u16 (R u12 Z777 12) 16)⟩,⟨Z1885,Z5549,Z1885,Z1885⟩,⟨(R u62 Z2777 62),(R Z6464 u85 85),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3854,(R (R Z7502 u28 28) u85 85),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z88,Z4245,Z88,Z88⟩,⟨(R u7 Z1132 7),(R Z5176 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2151,(R (R Z5782 u63 63) u127 127),Z2151,Z2151⟩,⟨Z3114,Z6740,Z3114,Z3114⟩⟩,⟨⟨Z334,(R Z4530 u114 114),Z334,Z334⟩,⟨Z1386,(R (R Z5291 u63 63) u127 127),Z1386,Z1386⟩,⟨Z2345,Z6030,Z2345,Z2345⟩,⟨Z3443,Z6885,Z3443,Z3443⟩⟩,⟨⟨Z626,Z4925,Z626,Z626⟩,⟨Z1712,Z5429,Z1712,Z1712⟩,⟨Z2657,(R Z6255 u28 28),Z2657,Z2657⟩,⟨Z3653,(R Z7097 u28 28),Z3653,Z3653⟩⟩,⟨⟨Z882,(R (R Z5075 u84 84) u90 90),Z882,Z882⟩,⟨Z1921,(R (R Z5607 u63 63) u127 127),Z1921,Z1921⟩,⟨(R u56 Z2829 56),Z6524,(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨Z3879,Z7566,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4098 u114 114),Z7629,(R u1 Z11 1)⟩,⟨(R Z964 u84 84),(R Z5102 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1969,Z5656,Z1969,Z1969⟩,⟨(R u57 Z2943 57),Z6588,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4291 u90 90) u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u56 Z1195 56),(R Z5203 u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u107 Z2225 107),(R (R (R Z5856 u63 63) u114 114) u127 127),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u126 Z3198 126),Z6793,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4648 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1498 u85 85) u94 94),(R Z5335 u90 90),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R u107 Z2432 107),Z6094,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3519,(R Z6920 u85 85),Z3519,Z3519⟩⟩,⟨⟨Z687,Z4983,Z687,Z687⟩,⟨Z1771,Z5489,Z1771,Z1771⟩,⟨Z2682,Z6370,Z2682,Z2682⟩,⟨Z3737,(R Z7215 u85 85),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4166 u84 84) u114 114),Z7728,(R u65 Z27 65)⟩,⟨(R Z994 u28 28),(R Z5127 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u104 Z2058 104),Z5703,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u121 Z2959 121),(R Z6646 u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z290,Z4352,Z290,Z290⟩,⟨(R u121 Z1274 121),Z5231,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u12 Z2260 12),Z5962,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3321,(R Z6820 u85 85),Z3321,Z3321⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4692 u63 63) u114 114) u127 127),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1601 u127 127),(R (R Z5367 u90 90) u114 114),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u57 Z2512 57),Z6148,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3570,(R Z6997 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z725 7),Z5034,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u104 Z1855 104),Z5517,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2740,Z6428,Z2740,Z2740⟩,⟨Z3801,(R Z7275 u99 99),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4206,Z7804,(R u1 Z44 1)⟩,⟨(R Z1100 u30 30),(R Z5153 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u57 Z2102 57),(R (R Z5746 u63 63) u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3046 121),Z6715,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4422,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1365 u28 28),Z5261,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2308,(R Z6002 u99 99),Z2308,Z2308⟩,⟨Z3378,(R Z6856 u99 99),Z3378,Z3378⟩⟩,⟨⟨(R u12 Z561 12),(R Z4908 u84 84),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R Z5403 u90 90) u114 114),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2613,Z6204,Z2613,Z2613⟩,⟨Z3617,Z7055,Z3617,Z3617⟩⟩,⟨⟨(R u1 Z817 1),(R Z5059 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1895,(R (R Z5565 u63 63) u127 127),Z1895,Z1895⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6484 u85 85),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3861,(R Z7515 u99 99),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4251 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5181 u84 84) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2161 u46 46),Z5819,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3118,Z6746,Z3118,Z3118⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R (R Z4551 u63 63) u127 127),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1393,(R (R Z5297 u63 63) u127 127),Z1393,Z1393⟩,⟨(R u126 Z2380 126),Z6040,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3454,Z6890,Z3454,Z3454⟩⟩,⟨⟨Z632,Z4935,Z632,Z632⟩,⟨Z1726,(R (R Z5442 u63 63) u127 127),Z1726,Z1726⟩,⟨(R Z2663 u99 99),(R Z6268 u99 99),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3665,(R Z7129 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5081 u84 84) u90 90),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1931,Z5628,Z1931,Z1931⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z6536 u28 28),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,⟨Z4056,Z7586,Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4106,(R (R (R Z7645 u28 28) u85 85) u99 99),(R u1 Z15 1)⟩,⟨Z969,(R Z5111 u84 84),Z969,Z969⟩,⟨(R u7 Z1992 7),Z5668,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),Z6600,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4310 u63 63) u90 90) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1203,Z5208,Z1203,Z1203⟩,⟨(R u107 Z2238 107),(R (R Z5865 u63 63) u127 127),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z3204 126),Z6797,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4666,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1574,(R Z5341 u90 90),Z1574,Z1574⟩,⟨(R Z2451 u127 127),Z6114,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3530,Z6926,Z3530,Z3530⟩⟩,⟨⟨(R Z703 u94 94),Z4989,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1790 u43 43),(R Z5495 u114 114),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2686,Z6386,Z2686,Z2686⟩,⟨Z3756,(R Z7227 u85 85),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4175 u84 84),(R Z7746 u28 28),(R u65 Z31 65)⟩,⟨Z1044,(R Z5136 u84 84),Z1044,Z1044⟩,⟨(R u104 Z2071 104),Z5712,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 Z2963 121),Z6664,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z294,(R (R Z4366 u63 63) u127 127),Z294,Z294⟩,⟨(R u121 Z1280 121),Z5237,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2269 107),Z5976,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3328,Z6830,Z3328,Z3328⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4707 u63 63) u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1605 u127 127),(R Z5375 u90 90),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2548 121),Z6168,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3589,Z7037,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z748 71),Z5040,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1860,Z5527,Z1860,Z1860⟩,⟨Z2757,Z6442,Z2757,Z2757⟩,⟨Z3823,(R Z7322 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4221,(R Z7827 u99 99),(R u65 Z64 65)⟩,⟨Z1118,(R (R Z5166 u84 84) u114 114),Z1118,Z1118⟩,⟨(R u121 Z2119 121),(R (R Z5767 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3059 121),Z6731,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4486,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1373,Z5266,Z1373,Z1373⟩,⟨(R Z2320 u46 46),Z6014,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3385,(R Z6863 u99 99),Z3385,Z3385⟩⟩,⟨⟨Z606,(R Z4914 u84 84),Z606,Z606⟩,⟨(R u1 Z1672 1),(R Z5408 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,Z6224,Z2632,Z2632⟩,⟨Z3635,Z7064,Z3635,Z3635⟩⟩,⟨⟨(R u65 Z847 65),(R Z5065 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1902,(R (R (R Z5576 u63 63) u114 114) u127 127),Z1902,Z1902⟩,⟨(R u62 Z2792 62),(R Z6495 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3866,Z7521,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z141,(R Z4260 u90 90),Z141,Z141⟩,⟨(R u7 Z1148 7),(R Z5188 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2173,Z5828,Z2173,Z2173⟩,⟨Z3123,(R Z6752 u85 85),Z3123,Z3123⟩⟩,⟨⟨(R u71 Z363 71),Z4582,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5306 u63 63) u127 127),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u126 Z2388 126),(R Z6054 u85 85),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3473,(R Z6894 u99 99),Z3473,Z3473⟩⟩,⟨⟨Z646,(R Z4948 u90 90),Z646,Z646⟩,⟨Z1740,(R Z5458 u114 114),Z1740,Z1740⟩,⟨(R u56 Z2667 56),Z6288,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3675,Z7141,Z3675,Z3675⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R (R Z1950 u40 40) u46 46),Z5634,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R Z2877 u127 127),(R Z6548 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨Z4062,(R Z7591 u28 28),Z4062,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4123 u84 84),(R Z7688 u28 28),(R u65 Z19 65)⟩,⟨Z976,(R Z5117 u84 84),Z976,Z976⟩,⟨(R u7 Z1997 7),(R (R Z5686 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2951 121),Z6616,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z268,Z4326,Z268,Z268⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5216 u114 114),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2242,(R Z5915 u28 28),Z2242,Z2242⟩,⟨(R u126 Z3302 126),Z6805,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4674 u114 114),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1580,(R Z5350 u90 90),Z1580,Z1580⟩,⟨(R u104 Z2482 104),(R Z6124 u85 85),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3545,Z6955,Z3545,Z3545⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z5006 u114 114),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1821,(R (R Z5502 u63 63) u127 127),Z1821,Z1821⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6400,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3775,(R (R Z7250 u28 28) u99 99),Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4186 u63 63) u84 84) u127 127),(R (R Z7753 u28 28) u99 99),Z35⟩,⟨Z1076,(R Z5141 u84 84),Z1076,Z1076⟩,⟨(R (R u104 Z2079 104) u120 120),Z5733,(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6698,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z304 7),Z4392,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1312 u28 28),Z5242,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2274 107),Z5986,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3351,(R Z6839 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u16 (R u12 Z547 12) 16),(R (R Z4717 u63 63) u127 127),(R u16 (R u12 Z547 12) 16),(R u16 (R u12 Z547 12) 16)⟩,⟨Z1637,(R Z5380 u90 90),Z1637,Z1637⟩,⟨Z2572,Z6182,Z2572,Z2572⟩,⟨Z3595,Z7042,Z3595,Z3595⟩⟩,⟨⟨(R u16 (R u12 Z770 12) 16),(R Z5045 u114 114),(R u16 (R u12 Z770 12) 16),(R u16 (R u12 Z770 12) 16)⟩,⟨Z1864,Z5540,Z1864,Z1864⟩,⟨(R Z2770 u85 85),(R Z6452 u85 85),(R Z2770 u85 85),(R Z2770 u85 85)⟩,⟨Z3830,Z7497,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4230 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1126 u85 85) u94 94),(R (R (R Z5171 u63 63) u84 84) u127 127),(R (R Z1126 u85 85) u94 94),(R (R Z1126 u85 85) u94 94)⟩,⟨(R u121 Z2126 121),(R Z5774 u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6736 u85 85),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4510 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1378,Z5275,Z1378,Z1378⟩,⟨Z2336,Z6024,Z2336,Z2336⟩,⟨Z3424,Z6870,Z3424,Z3424⟩⟩,⟨⟨Z620,(R Z4919 u84 84),Z620,Z620⟩,⟨(R u65 Z1695 65),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2644,Z6240,Z2644,Z2644⟩,⟨Z3645,(R Z7085 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z864,(R Z5069 u84 84),Z864,Z864⟩,⟨Z1911,(R (R Z5586 u63 63) u127 127),Z1911,Z1911⟩,⟨(R (R Z2821 u114 114) u120 120),(R Z6506 u99 99),(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩,⟨Z3875,(R Z7527 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z164,(R Z4271 u90 90),Z164,Z164⟩,⟨(R u71 Z1165 71),(R Z5194 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2183,(R (R Z5837 u63 63) u127 127),Z2183,Z2183⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6757 u99 99),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4587 u63 63) u127 127),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1447,(R Z5313 u90 90),Z1447,Z1447⟩,⟨(R u126 Z2394 126),(R Z6062 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3501,Z6899,Z3501,Z3501⟩⟩,⟨⟨Z651,(R (R Z4965 u63 63) u127 127),Z651,Z651⟩,⟨Z1753,Z5466,Z1753,Z1753⟩,⟨(R u56 Z2672 56),(R Z6354 u85 85),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3708,Z7168,Z3708,Z3708⟩⟩,⟨⟨Z938,(R Z5092 u84 84),Z938,Z938⟩,⟨(R u104 Z1954 104),(R Z5641 u114 114),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6562 u28 28),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,⟨Z4075,(R Z7596 u28 28),Z4075,Z4075⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4091,Z7622,(R u1 Z5 1)⟩,⟨Z954,(R Z5098 u84 84),Z954,Z954⟩,⟨(R u104 Z1962 104),(R (R Z5649 u63 63) u127 127),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u57 Z2940 57),(R Z6576 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4286 u90 90),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1182,(R Z5200 u90 90),Z1182,Z1182⟩,⟨(R u107 Z2216 107),(R (R Z5852 u63 63) u127 127),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6765,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4636,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1485,(R (R (R Z5326 u63 63) u90 90) u127 127),Z1485,Z1485⟩,⟨(R u107 Z2428 107),(R Z6076 u99 99),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3512,Z6906,Z3512,Z3512⟩⟩,⟨⟨(R u16 Z663 16),Z4975,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R Z1762 u114 114),(R (R Z5472 u63 63) u127 127),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u56 Z2679 56),(R Z6362 u28 28),(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3725,(R Z7205 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4149 u84 84),Z7708,(R u65 Z24 65)⟩,⟨Z986,(R Z5123 u84 84),Z986,Z986⟩,⟨(R u71 Z2019 71),(R (R (R Z5697 u63 63) u114 114) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2956 121),(R Z6638 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z287,Z4344,Z287,Z287⟩,⟨(R u57 Z1239 57),Z5223,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u12 Z2257 12),Z5958,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3318,Z6814,Z3318,Z3318⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4688 u114 114),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1590,(R Z5359 u90 90),Z1590,Z1590⟩,⟨(R Z2503 u80 80),Z6139,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3566,(R Z6982 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z720 7),Z5019,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1833,Z5511,Z1833,Z1833⟩,⟨Z2723,Z6416,Z2723,Z2723⟩,⟨Z3783,Z7268,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4194,(R Z7768 u28 28),(R u1 Z40 1)⟩,⟨Z1088,(R Z5149 u84 84),Z1088,Z1088⟩,⟨(R u57 Z2089 57),(R (R (R Z5742 u63 63) u114 114) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3020 57),Z6712,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4418 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1359,Z5251,Z1359,Z1359⟩,⟨Z2285,Z5996,Z2285,Z2285⟩,⟨Z3372,(R Z6846 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u12 Z555 12),(R Z4904 u84 84),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R Z1654 u94 94),(R Z5399 u90 90),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2584,(R Z6195 u28 28),Z2584,Z2584⟩,⟨Z3613,Z7049,Z3613,Z3613⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z5056 u63 63) u127 127),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1888,(R (R Z5550 u63 63) u127 127),Z1888,Z1888⟩,⟨(R u62 Z2780 62),(R (R Z6468 u85 85) u99 99),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3858,(R Z7508 u85 85),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4246,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2157 u46 46),Z5784,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3115,(R Z6741 u99 99),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z335 7),(R Z4532 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1389,(R Z5292 u114 114),Z1389,Z1389⟩,⟨Z2346,Z6031,Z2346,Z2346⟩,⟨Z3445,Z6887,Z3445,Z3445⟩⟩,⟨⟨Z628,Z4929,Z628,Z628⟩,⟨Z1718,(R (R Z5430 u63 63) u127 127),Z1718,Z1718⟩,⟨(R Z2660 u99 99),(R Z6256 u28 28),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3658,Z7098,Z3658,Z3658⟩⟩,⟨⟨Z884,(R (R Z5077 u84 84) u90 90),Z884,Z884⟩,⟨Z1922,Z5613,Z1922,Z1922⟩,⟨Z2863,Z6526,Z2863,Z2863⟩,⟨Z3881,(R (R Z7568 u28 28) u85 85),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4100 u114 114),Z7632,(R u1 Z12 1)⟩,⟨(R Z966 u84 84),(R Z5104 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1975,Z5661,Z1975,Z1975⟩,⟨(R u57 Z2944 57),Z6592,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4294 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u56 Z1197 56),(R Z5204 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u107 Z2228 107),(R Z5858 u114 114),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3200 126),(R Z6794 u85 85),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4652 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1499 u85 85),(R Z5336 u90 90),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u107 Z2434 107),Z6100,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3521,(R Z6922 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4985 u114 114),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R Z1787 u43 43),Z5490,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u56 Z2683 56),Z6372,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3738,Z7216,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4168 u84 84) u114 114),(R (R Z7734 u28 28) u99 99),(R u65 Z28 65)⟩,⟨(R Z996 u28 28),(R Z5128 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u104 Z2061 104),(R (R Z5704 u63 63) u127 127),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u121 Z2960 121),(R Z6648 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z291,Z4356,Z291,Z291⟩,⟨(R u121 Z1276 121),Z5233,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u12 Z2261 12),Z5964,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3322,(R (R Z6822 u85 85) u99 99),Z3322,Z3322⟩⟩,⟨⟨(R Z491 u90 90),Z4696,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1602 u127 127),(R Z5368 u90 90),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u57 Z2518 57),Z6155,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3572,(R Z6999 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z742 71),(R Z5036 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u104 Z1856 104),Z5519,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2741,Z6434,Z2741,Z2741⟩,⟨Z3803,(R Z7276 u99 99),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4208,Z7812,(R u1 Z45 1)⟩,⟨(R Z1101 u30 30),(R Z5155 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5748,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6722,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4467 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1369,(R Z5262 u114 114),Z1369,Z1369⟩,⟨Z2310,(R Z6004 u99 99),Z2310,Z2310⟩,⟨Z3380,Z6857,Z3380,Z3380⟩⟩,⟨⟨(R u16 (R u12 Z564 12) 16),(R Z4910 u84 84),(R u16 (R u12 Z564 12) 16),(R u16 (R u12 Z564 12) 16)⟩,⟨Z1659,(R (R Z5404 u90 90) u114 114),Z1659,Z1659⟩,⟨Z2619,(R Z6208 u99 99),Z2619,Z2619⟩,⟨Z3619,(R Z7058 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u1 Z823 1),(R Z5060 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1897,(R (R Z5571 u63 63) u127 127),Z1897,Z1897⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6486 u85 85),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3862,Z7516,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4254 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1143 7),(R (R (R (R Z5182 u63 63) u84 84) u114 114) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2162 u46 46),(R Z5824 u114 114),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3119,Z6748,Z3119,Z3119⟩⟩,⟨⟨(R u7 Z340 7),Z4559,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1427,(R Z5299 u114 114),Z1427,Z1427⟩,⟨(R u126 Z2382 126),Z6046,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3456,(R Z6891 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z635,(R (R Z4936 u63 63) u127 127),Z635,Z635⟩,⟨Z1729,Z5450,Z1729,Z1729⟩,⟨(R Z2664 u99 99),Z6272,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3666,(R (R Z7130 u28 28) u99 99),Z3666,Z3666⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R (R (R Z5082 u84 84) u90 90) u114 114),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R Z5631 u63 63) u127 127),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R Z2874 u120 120),(R Z6538 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩,⟨(R Z4058 u90 90),(R Z7588 u28 28),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4114,(R (R Z7648 u28 28) u85 85),(R u1 Z16 1)⟩,⟨Z971,(R Z5113 u84 84),Z971,Z971⟩,⟨(R u7 Z1993 7),Z5670,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2948 57),(R Z6602 u99 99),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4311 u63 63) u90 90) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1210,Z5211,Z1210,Z1210⟩,⟨(R u107 (R Z2239 u99 99) 107),(R (R Z5868 u63 63) u127 127),(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨(R u126 Z3205 126),(R Z6799 u99 99),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z436,Z4667,Z436,Z436⟩,⟨(R Z1577 u63 63),(R (R Z5346 u90 90) u114 114),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2454,Z6116,Z2454,Z2454⟩,⟨Z3531,Z6928,Z3531,Z3531⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z4990 u63 63) u127 127),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R Z1791 u43 43),(R Z5497 u114 114),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2700,Z6392,Z2700,Z2700⟩,⟨Z3759,(R Z7238 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4176 u84 84),(R (R Z7748 u28 28) u99 99),(R u65 Z32 65)⟩,⟨Z1046,(R (R (R Z5137 u63 63) u84 84) u127 127),Z1046,Z1046⟩,⟨(R u104 Z2074 104),Z5715,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u121 Z2964 121),Z6666,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z295,Z4369,Z295,Z295⟩,⟨(R Z1282 u90 90),Z5239,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u107 Z2270 107),Z5978,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3333,(R Z6832 u99 99),Z3333,Z3333⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4708 u63 63) u127 127),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1606,(R (R Z5376 u90 90) u114 114),Z1606,Z1606⟩,⟨(R u121 Z2550 121),Z6172,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3591,Z7039,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5041 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u104 Z1861 104),(R (R Z5531 u63 63) u127 127),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2766,Z6444,Z2766,Z2766⟩,⟨Z3827,(R Z7358 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4224,Z7842,(R u65 Z65 65)⟩,⟨Z1121,(R Z5167 u84 84),Z1121,Z1121⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5768 u114 114),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6732,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4496,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1374,Z5270,Z1374,Z1374⟩,⟨Z2323,Z6016,Z2323,Z2323⟩,⟨Z3386,(R Z6865 u99 99),Z3386,Z3386⟩⟩,⟨⟨Z609,(R (R Z4915 u84 84) u114 114),Z609,Z609⟩,⟨(R u1 Z1674 1),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2635,Z6226,Z2635,Z2635⟩,⟨Z3641,Z7082,Z3641,Z3641⟩⟩,⟨⟨(R u65 Z851 65),(R Z5066 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1903,Z5577,Z1903,Z1903⟩,⟨(R u126 Z2806 126),(R Z6496 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3868,(R Z7523 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z157,(R Z4264 u90 90),Z157,Z157⟩,⟨(R u7 Z1149 7),(R (R (R Z5189 u63 63) u84 84) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2175,(R (R Z5831 u63 63) u127 127),Z2175,Z2175⟩,⟨Z3124,Z6753,Z3124,Z3124⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4584,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5308,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2390 126),(R Z6056 u85 85),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3489,Z6895,Z3489,Z3489⟩⟩,⟨⟨Z647,(R Z4950 u90 90),Z647,Z647⟩,⟨Z1743,Z5459,Z1743,Z1743⟩,⟨Z2668,Z6292,Z2668,Z2668⟩,⟨Z3677,Z7148,Z3677,Z3677⟩⟩,⟨⟨Z922,(R Z5088 u84 84),Z922,Z922⟩,⟨(R u104 Z1951 104),(R (R Z5637 u63 63) u127 127),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u56 Z2885 56),(R Z6554 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨Z4064,(R Z7593 u28 28),Z4064,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4124 u84 84),(R (R Z7690 u28 28) u99 99),(R u65 Z20 65)⟩,⟨Z977,(R Z5119 u84 84),Z977,Z977⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5687 u114 114),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2952 121),Z6620,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z269,Z4330,Z269,Z269⟩,⟨(R (R Z1231 u84 84) u120 120),Z5218,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2253,Z5930,Z2253,Z2253⟩,⟨(R u126 Z3303 126),(R Z6806 u85 85),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4676 u114 114),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1581,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1581,Z1581⟩,⟨(R u104 Z2485 104),Z6128,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3546,(R Z6961 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z5010,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1822,(R (R Z5505 u63 63) u127 127),Z1822,Z1822⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z6404 u85 85),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,⟨Z3776,(R Z7253 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4187 u63 63) u84 84) u127 127),(R Z7757 u28 28),(R u1 Z36 1)⟩,⟨Z1077,(R (R Z5142 u84 84) u114 114),Z1077,Z1077⟩,⟨(R (R u104 Z2080 104) u120 120),(R (R Z5737 u63 63) u127 127),(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6700,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z311 7),Z4396,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5245,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2276 107),Z5988,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3352,(R Z6840 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z4719 u63 63) u127 127),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1639,(R (R (R Z5381 u63 63) u90 90) u127 127),Z1639,Z1639⟩,⟨Z2576,Z6184,Z2576,Z2576⟩,⟨Z3596,(R Z7043 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u16 (R u12 Z771 12) 16),(R (R (R Z5046 u63 63) u114 114) u127 127),(R u16 (R u12 Z771 12) 16),(R u16 (R u12 Z771 12) 16)⟩,⟨(R Z1868 u99 99),(R (R Z5541 u63 63) u127 127),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R Z2771 u85 85),(R (R Z6455 u28 28) u85 85),(R Z2771 u85 85),(R Z2771 u85 85)⟩,⟨Z3833,Z7499,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4231 u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1127 u85 85) u94 94),(R (R Z5172 u84 84) u114 114),(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,⟨(R u121 Z2128 121),(R Z5775 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6737,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4512 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1379,(R (R Z5276 u63 63) u127 127),Z1379,Z1379⟩,⟨Z2339,Z6026,Z2339,Z2339⟩,⟨Z3425,Z6879,Z3425,Z3425⟩⟩,⟨⟨Z621,(R (R (R Z4920 u63 63) u84 84) u127 127),Z621,Z621⟩,⟨(R u65 Z1703 65),(R Z5425 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2646,Z6244,Z2646,Z2646⟩,⟨Z3647,Z7086,Z3647,Z3647⟩⟩,⟨⟨Z875,(R Z5071 u84 84),Z875,Z875⟩,⟨Z1914,Z5594,Z1914,Z1914⟩,⟨Z2825,(R Z6508 u99 99),Z2825,Z2825⟩,⟨Z3876,(R Z7529 u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4274 u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1172 71),(R Z5195 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2185,(R Z5838 u114 114),Z2185,Z2185⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6758,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z387,Z4623,Z387,Z387⟩,⟨Z1461,(R Z5316 u90 90),Z1461,Z1461⟩,⟨Z2401,Z6068,Z2401,Z2401⟩,⟨Z3503,Z6900,Z3503,Z3503⟩⟩,⟨⟨Z652,Z4967,Z652,Z652⟩,⟨Z1756,(R Z5467 u114 114),Z1756,Z1756⟩,⟨(R u56 Z2673 56),(R Z6356 u85 85),(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3710,(R Z7178 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z940,(R Z5094 u84 84),Z940,Z940⟩,⟨Z1955,(R (R (R Z5642 u63 63) u114 114) u127 127),Z1955,Z1955⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),(R Z6563 u28 28),(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩,⟨Z4079,Z7608,Z4079,Z4079⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4092,Z7627,(R u1 Z6 1)⟩,⟨Z956,(R Z5100 u84 84),Z956,Z956⟩,⟨(R u104 Z1963 104),(R (R Z5652 u63 63) u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z2941 57),Z6580,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z194,(R Z4288 u90 90),Z194,Z194⟩,⟨(R u56 Z1189 56),(R Z5201 u90 90),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u107 Z2219 107),(R Z5853 u114 114),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u126 Z3195 126),(R Z6769 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4644,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5329 u90 90),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2429,Z6080,Z2429,Z2429⟩,⟨Z3515,Z6918,Z3515,Z3515⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4978 u63 63) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1763 u114 114),(R (R Z5487 u63 63) u127 127),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2680,(R Z6364 u28 28),Z2680,Z2680⟩,⟨Z3733,Z7211,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4150 u84 84),(R Z7715 u99 99),(R u65 Z25 65)⟩,⟨Z989,(R Z5125 u84 84),Z989,Z989⟩,⟨(R u71 Z2023 71),Z5700,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2957 121),(R Z6640 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z288,(R Z4346 u114 114),Z288,Z288⟩,⟨(R u57 Z1242 57),Z5227,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u12 Z2258 12),Z5959,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3319,Z6816,Z3319,Z3319⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4690 u63 63) u114 114) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1591,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1591,Z1591⟩,⟨Z2507,Z6140,Z2507,Z2507⟩,⟨Z3568,Z6988,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5020 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1834,Z5513,Z1834,Z1834⟩,⟨Z2732,Z6420,Z2732,Z2732⟩,⟨Z3784,Z7270,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4196,Z7796,(R u1 Z41 1)⟩,⟨Z1095,(R (R Z5151 u84 84) u114 114),Z1095,Z1095⟩,⟨(R u57 Z2093 57),Z5743,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3022 57),Z6713,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4419 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1363 u28 28),Z5254,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2294 u76 76),Z5998,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3373,(R Z6847 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u16 (R u12 Z557 12) 16),(R (R Z4905 u84 84) u90 90),(R u16 (R u12 Z557 12) 16),(R u16 (R u12 Z557 12) 16)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5401 u90 90),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2585,(R Z6196 u28 28),Z2585,Z2585⟩,⟨Z3615,Z7051,Z3615,Z3615⟩⟩,⟨⟨Z811,(R (R Z5057 u84 84) u90 90),Z811,Z811⟩,⟨Z1893,Z5561,Z1893,Z1893⟩,⟨(R u62 Z2781 62),(R Z6472 u85 85),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3859,(R Z7512 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4248,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5178 u84 84) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2159 u46 46),(R (R Z5785 u63 63) u127 127),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3116,Z6744,Z3116,Z3116⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4539,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1390,Z5294,Z1390,Z1390⟩,⟨Z2347,Z6032,Z2347,Z2347⟩,⟨Z3446,Z6888,Z3446,Z3446⟩⟩,⟨⟨Z629,(R Z4931 u114 114),Z629,Z629⟩,⟨Z1723,Z5431,Z1723,Z1723⟩,⟨Z2661,Z6260,Z2661,Z2661⟩,⟨Z3661,(R Z7100 u99 99),Z3661,Z3661⟩⟩,⟨⟨Z887,(R (R Z5078 u84 84) u90 90),Z887,Z887⟩,⟨Z1923,Z5615,Z1923,Z1923⟩,⟨Z2864,Z6532,Z2864,Z2864⟩,⟨Z4054,(R Z7578 u28 28),Z4054,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4104,(R (R Z7633 u28 28) u85 85),(R u1 Z13 1)⟩,⟨(R Z967 u84 84),(R Z5105 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1977,(R (R Z5662 u63 63) u127 127),Z1977,Z1977⟩,⟨(R u57 Z2945 57),Z6594,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4306 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u56 Z1198 56),(R Z5206 u90 90),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u107 (R Z2236 u99 99) 107),(R (R (R Z5859 u63 63) u114 114) u127 127),(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨(R u126 Z3201 126),Z6795,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4658,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1553,(R Z5338 u90 90),Z1553,Z1553⟩,⟨(R u107 Z2438 107),Z6104,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3522,Z6924,Z3522,Z3522⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4986,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1788,(R (R Z5493 u63 63) u127 127),Z1788,Z1788⟩,⟨(R u56 Z2684 56),(R Z6374 u99 99),(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3741,(R Z7217 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4170 u84 84),(R Z7737 u28 28),(R u65 Z29 65)⟩,⟨Z1032,(R (R Z5132 u84 84) u114 114),Z1032,Z1032⟩,⟨(R u104 Z2067 104),(R (R Z5707 u63 63) u127 127),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u121 Z2961 121),(R Z6652 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z292,Z4362,Z292,Z292⟩,⟨(R u121 Z1277 121),(R (R Z5234 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u12 Z2262 12),Z5968,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3324,(R Z6825 u85 85),Z3324,Z3324⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4704,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1603 u127 127),(R Z5371 u90 90),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2544 121),Z6162,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3574,Z7012,Z3574,Z3574⟩⟩,⟨⟨(R u71 Z745 71),Z5037,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u104 Z1857 104),(R (R Z5520 u63 63) u127 127),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2744,Z6436,Z2744,Z2744⟩,⟨Z3805,Z7287,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4211,(R Z7821 u99 99),(R u65 Z62 65)⟩,⟨Z1114,(R (R (R Z5156 u63 63) u84 84) u127 127),Z1114,Z1114⟩,⟨(R u121 Z2115 121),(R (R Z5749 u63 63) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3048 121),(R Z6724 u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4474,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1370,Z5263,Z1370,Z1370⟩,⟨(R Z2316 u46 46),Z6006,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3382,Z6859,Z3382,Z3382⟩⟩,⟨⟨Z599,(R Z4911 u84 84),Z599,Z599⟩,⟨(R u1 Z1663 1),(R (R Z5406 u90 90) u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2620,Z6212,Z2620,Z2620⟩,⟨Z3620,Z7060,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z840 65),(R Z5062 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1899,(R Z5573 u114 114),Z1899,Z1899⟩,⟨(R u62 Z2789 62),(R Z6492 u85 85),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3863,Z7518,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4256 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5185 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2166,(R Z5826 u114 114),Z2166,Z2166⟩,⟨Z3120,Z6750,Z3120,Z3120⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4564,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5301 u114 114),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2384 126),Z6048,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3469,Z6892,Z3469,Z3469⟩⟩,⟨⟨Z641,(R Z4937 u90 90),Z641,Z641⟩,⟨Z1734,(R (R Z5453 u63 63) u127 127),Z1734,Z1734⟩,⟨(R Z2665 u99 99),Z6280,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3671,(R Z7131 u28 28),Z3671,Z3671⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5084 u84 84) u90 90),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z5632 u114 114),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R (R Z2875 u120 120) u127 127),(R (R Z6542 u28 28) u99 99),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,⟨(R Z4059 u90 90),(R Z7589 u28 28),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4116,(R (R Z7650 u28 28) u85 85),(R u1 Z17 1)⟩,⟨Z973,(R (R (R Z5114 u63 63) u84 84) u127 127),Z973,Z973⟩,⟨(R u7 Z1995 7),(R (R Z5671 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2949 121),(R Z6604 u99 99),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z247,(R (R (R Z4312 u63 63) u90 90) u127 127),Z247,Z247⟩,⟨Z1222,Z5212,Z1222,Z1222⟩,⟨(R u107 (R Z2240 u99 99) 107),(R (R Z5871 u63 63) u127 127),(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨(R u126 Z3207 126),Z6802,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z440,(R (R Z4670 u63 63) u127 127),Z440,Z440⟩,⟨(R Z1578 u63 63),(R Z5347 u90 90),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u16 Z2461 16),Z6118,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3533,Z6948,Z3533,Z3533⟩⟩,⟨⟨Z705,Z4994,Z705,Z705⟩,⟨Z1818,(R (R (R Z5498 u63 63) u114 114) u127 127),Z1818,Z1818⟩,⟨(R (R Z2713 u114 114) u120 120),Z6394,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3760,Z7244,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4182 u84 84),(R (R Z7750 u28 28) u99 99),(R u65 Z33 65)⟩,⟨Z1048,(R Z5138 u84 84),Z1048,Z1048⟩,⟨(R (R u104 Z2077 104) u120 120),(R (R Z5716 u63 63) u127 127),(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6672,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z296,Z4382,Z296,Z296⟩,⟨(R (R Z1310 u28 28) u30 30),Z5240,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2271 107),Z5980,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3335,Z6835,Z3335,Z3335⟩⟩,⟨⟨(R u107 Z538 107),Z4714,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u16 Z1614 16),(R Z5377 u90 90),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u121 Z2551 121),Z6178,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3593,Z7040,Z3593,Z3593⟩⟩,⟨⟨(R u71 Z751 71),(R Z5042 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u104 Z1862 104),(R Z5536 u114 114),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R Z2767 u85 85),Z6448,(R Z2767 u85 85),(R Z2767 u85 85)⟩,⟨Z3828,Z7490,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4226,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1123 u85 85) u94 94),(R Z5168 u84 84),(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5772,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3071,Z6734,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z328 71),Z4498,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1375,(R Z5271 u114 114),Z1375,Z1375⟩,⟨Z2325,Z6020,Z2325,Z2325⟩,⟨Z3388,(R Z6866 u99 99),Z3388,Z3388⟩⟩,⟨⟨Z615,(R Z4916 u84 84),Z615,Z615⟩,⟨(R u65 Z1692 65),(R Z5413 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2640,Z6228,Z2640,Z2640⟩,⟨Z3642,(R Z7083 u85 85),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5067 u84 84) u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1905,(R (R Z5580 u63 63) u127 127),Z1905,Z1905⟩,⟨(R u126 Z2807 126),Z6500,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3873,(R (R Z7524 u28 28) u99 99),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4266 u90 90),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u71 Z1161 71),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2177,Z5833,Z2177,Z2177⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6754 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4585 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5309 u63 63) u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2391 126),Z6058,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3498,Z6897,Z3498,Z3498⟩⟩,⟨⟨Z649,(R (R (R Z4951 u63 63) u90 90) u127 127),Z649,Z649⟩,⟨Z1749,Z5460,Z1749,Z1749⟩,⟨Z2670,Z6350,Z2670,Z2670⟩,⟨Z3679,Z7149,Z3679,Z3679⟩⟩,⟨⟨Z926,(R Z5089 u84 84),Z926,Z926⟩,⟨(R u104 Z1952 104),(R Z5638 u114 114),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u56 Z2891 56),(R Z6555 u28 28),(R u56 Z2891 56),(R u56 Z2891 56)⟩,⟨Z4066,(R Z7594 u28 28),Z4066,Z4066⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4126 u84 84) u90 90),(R Z7693 u28 28),(R u65 Z21 65)⟩,⟨Z980,(R Z5120 u84 84),Z980,Z980⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5691,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2953 121),Z6622,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z270,Z4332,Z270,Z270⟩,⟨(R (R Z1233 u84 84) u120 120),Z5220,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2254,Z5947,Z2254,Z2254⟩,⟨(R u126 Z3306 126),Z6807,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z459,(R Z4679 u114 114),Z459,Z459⟩,⟨Z1582,(R Z5353 u90 90),Z1582,Z1582⟩,⟨(R u104 Z2488 104),(R Z6130 u28 28),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3550,(R (R Z6972 u28 28) u85 85),Z3550,Z3550⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R Z5011 u63 63) u127 127),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1826,(R (R Z5508 u63 63) u127 127),Z1826,Z1826⟩,⟨(R (R Z2717 u84 84) u120 120),Z6408,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3778,(R Z7255 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4188 u63 63) u84 84) u127 127),(R Z7758 u28 28),(R u1 Z37 1)⟩,⟨Z1079,(R Z5143 u84 84),Z1079,Z1079⟩,⟨(R (R u104 Z2081 104) u120 120),(R Z5738 u114 114),(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6702,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4400 u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1341,(R (R Z5246 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2279,(R Z5990 u28 28),Z2279,Z2279⟩,⟨Z3353,(R (R Z6841 u28 28) u99 99),Z3353,Z3353⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z4730 u63 63) u127 127),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1641,(R Z5393 u90 90),Z1641,Z1641⟩,⟨Z2579,(R Z6188 u85 85),Z2579,Z2579⟩,⟨Z3609,Z7044,Z3609,Z3609⟩⟩,⟨⟨(R u16 Z774 16),Z5047,(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1871,Z5544,Z1871,Z1871⟩,⟨Z2772,(R (R Z6456 u28 28) u85 85),Z2772,Z2772⟩,⟨Z3835,Z7500,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4239,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1128 u94 94),(R Z5173 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2136,(R Z5777 u114 114),Z2136,Z2136⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6738 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4515,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1381,Z5287,Z1381,Z1381⟩,⟨Z2342,Z6028,Z2342,Z2342⟩,⟨Z3427,Z6883,Z3427,Z3427⟩⟩,⟨⟨Z623,(R Z4921 u90 90),Z623,Z623⟩,⟨(R u65 Z1704 65),Z5426,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2648,(R Z6248 u85 85),Z2648,Z2648⟩,⟨Z3649,Z7091,Z3649,Z3649⟩⟩,⟨⟨Z877,(R (R (R Z5072 u63 63) u84 84) u127 127),Z877,Z877⟩,⟨Z1919,(R (R Z5597 u63 63) u127 127),Z1919,Z1919⟩,⟨(R u56 Z2826 56),Z6512,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3877,Z7542,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4275 u90 90),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1174 71),(R Z5196 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2186,(R Z5841 u114 114),Z2186,Z2186⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6760,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4624,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1469 u30 30),(R Z5317 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2403,Z6071,Z2403,Z2403⟩,⟨Z3505,Z6903,Z3505,Z3505⟩⟩,⟨⟨(R u16 Z653 16),Z4968,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R Z1759 u114 114),Z5468,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2675,Z6358,Z2675,Z2675⟩,⟨Z3712,Z7202,Z3712,Z3712⟩⟩,⟨⟨Z941,(R Z5095 u84 84),Z941,Z941⟩,⟨Z1957,Z5643,Z1957,Z1957⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),(R Z6564 u28 28),(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩,⟨Z4082,(R Z7612 u99 99),Z4082,Z4082⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4095,Z7628,(R u1 Z7 1)⟩,⟨Z958,(R (R (R Z5101 u63 63) u84 84) u127 127),Z958,Z958⟩,⟨(R u104 Z1966 104),Z5653,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z2942 57),Z6586,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4290 u90 90) u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1193,(R (R Z5202 u90 90) u114 114),Z1193,Z1193⟩,⟨(R u107 Z2222 107),(R Z5855 u114 114),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u126 Z3197 126),(R Z6772 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4647 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5332 u90 90),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨Z2431,Z6092,Z2431,Z2431⟩,⟨Z3517,Z6919,Z3517,Z3517⟩⟩,⟨⟨Z683,Z4979,Z683,Z683⟩,⟨(R Z1764 u114 114),(R Z5488 u114 114),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2681,Z6368,Z2681,Z2681⟩,⟨Z3735,Z7213,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4151 u84 84),Z7727,(R u65 Z26 65)⟩,⟨(R Z992 u28 28),(R (R (R Z5126 u63 63) u84 84) u127 127),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u104 Z2057 104),(R (R Z5701 u63 63) u127 127),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u121 Z2958 121),(R Z6644 u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z289,(R Z4348 u114 114),Z289,Z289⟩,⟨(R u57 Z1248 57),(R Z5229 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2259,Z5960,Z2259,Z2259⟩,⟨Z3320,Z6817,Z3320,Z3320⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z4691 u63 63) u114 114) u127 127),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1600,(R Z5363 u90 90),Z1600,Z1600⟩,⟨(R u57 Z2509 57),(R Z6144 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3569,(R (R Z6994 u28 28) u99 99),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z723 7),Z5032,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1844 u40 40),Z5516,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2735,(R Z6424 u99 99),Z2735,Z2735⟩,⟨Z3789,(R Z7274 u99 99),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4200,(R Z7800 u99 99),(R u1 Z42 1)⟩,⟨(R Z1098 u30 30),(R Z5152 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2100 57),Z5745,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3033 57),Z6714,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4420 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1364 u28 28),(R (R Z5257 u63 63) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2295,Z6000,Z2295,Z2295⟩,⟨Z3375,(R Z6849 u99 99),Z3375,Z3375⟩⟩,⟨⟨(R u16 (R u12 Z559 12) 16),(R Z4906 u84 84),(R u16 (R u12 Z559 12) 16),(R u16 (R u12 Z559 12) 16)⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R (R Z5402 u63 63) u90 90) u127 127),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2586,Z6200,Z2586,Z2586⟩,⟨Z3616,Z7054,Z3616,Z3616⟩⟩,⟨⟨(R u1 Z814 1),(R Z5058 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1894,Z5562,Z1894,Z1894⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6480 u85 85),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3860,Z7513,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4250 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5179 u84 84) u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2160,(R (R Z5788 u63 63) u127 127),Z2160,Z2160⟩,⟨Z3117,Z6745,Z3117,Z3117⟩⟩,⟨⟨(R u7 Z337 7),Z4548,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1391,Z5296,Z1391,Z1391⟩,⟨(R u126 Z2377 126),Z6036,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3447,(R Z6889 u85 85),Z3447,Z3447⟩⟩,⟨⟨Z631,Z4933,Z631,Z631⟩,⟨Z1724,Z5432,Z1724,Z1724⟩,⟨(R Z2662 u99 99),Z6264,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3663,Z7103,Z3663,Z3663⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5080 u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1924,(R (R Z5616 u63 63) u127 127),Z1924,Z1924⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z6534 u28 28),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,⟨Z4055,Z7584,Z4055,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4105,(R Z7639 u85 85),(R u1 Z14 1)⟩,⟨(R Z968 u84 84),(R (R Z5109 u84 84) u114 114),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1990 7),(R Z5666 u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2946 57),Z6596,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4308 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u56 Z1200 56),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u107 (R Z2237 u99 99) 107),(R (R (R Z5862 u63 63) u114 114) u127 127),(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨(R u126 Z3202 126),(R Z6796 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4660,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1554,(R (R (R Z5339 u63 63) u90 90) u127 127),Z1554,Z1554⟩,⟨(R u107 Z2440 107),Z6108,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3524,(R Z6925 u99 99),Z3524,Z3524⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4987,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R Z1789 u43 43),(R Z5494 u114 114),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u56 Z2685 56),Z6380,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3754,Z7223,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4172 u84 84),(R Z7744 u28 28),(R u65 Z30 65)⟩,⟨Z1034,(R Z5133 u84 84),Z1034,Z1034⟩,⟨(R u104 Z2069 104),Z5710,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u121 Z2962 121),Z6660,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z293,Z4364,Z293,Z293⟩,⟨(R u121 Z1279 121),Z5236,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2263 u43 43),Z5974,(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨Z3326,(R Z6829 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z493,(R (R Z4706 u63 63) u127 127),Z493,Z493⟩,⟨(R Z1604 u127 127),(R (R (R Z5372 u63 63) u90 90) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2547 121),Z6164,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3577,Z7031,Z3577,Z3577⟩⟩,⟨⟨(R u71 Z746 71),Z5038,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1859,Z5524,Z1859,Z1859⟩,⟨Z2746,Z6440,Z2746,Z2746⟩,⟨Z3806,Z7309,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4216,(R Z7822 u99 99),(R u65 Z63 65)⟩,⟨Z1115,(R Z5165 u84 84),Z1115,Z1115⟩,⟨(R u121 Z2117 121),(R (R Z5752 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6727,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4483,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1372,Z5264,Z1372,Z1372⟩,⟨(R Z2318 u46 46),Z6008,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3384,Z6861,Z3384,Z3384⟩⟩,⟨⟨Z605,(R Z4913 u84 84),Z605,Z605⟩,⟨(R u1 Z1666 1),(R (R (R (R Z5407 u63 63) u90 90) u114 114) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2623,Z6220,Z2623,Z2623⟩,⟨Z3632,(R Z7061 u99 99),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z845 65),(R Z5063 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1900,(R Z5575 u114 114),Z1900,Z1900⟩,⟨(R u62 Z2790 62),(R Z6494 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3864,Z7520,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4258 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2171,(R (R (R Z5827 u63 63) u114 114) u127 127),Z2171,Z2171⟩,⟨Z3121,Z6751,Z3121,Z3121⟩⟩,⟨⟨(R u71 Z361 71),Z4570,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5302 u63 63) u114 114) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2386 126),Z6052,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3472,Z6893,Z3472,Z3472⟩⟩,⟨⟨Z644,(R (R Z4946 u90 90) u114 114),Z644,Z644⟩,⟨Z1735,Z5454,Z1735,Z1735⟩,⟨Z2666,Z6284,Z2666,Z2666⟩,⟨Z3674,(R Z7135 u28 28),Z3674,Z3674⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R Z5086 u84 84) u90 90),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R (R Z1948 u40 40) u46 46),Z5633,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z6544 u28 28) u99 99),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨(R Z4060 u90 90),(R (R Z7590 u28 28) u99 99),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4119 u63 63) u127 127),(R Z7663 u85 85),(R u1 Z18 1)⟩,⟨Z974,(R Z5116 u84 84),Z974,Z974⟩,⟨(R u7 Z1996 7),Z5683,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2950 121),Z6614,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z267,Z4316,Z267,Z267⟩,⟨(R Z1229 u84 84),Z5215,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 (R Z2241 u99 99) 107),Z5890,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨(R u126 (R Z3210 u94 94) 126),Z6804,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z4672 u63 63) u127 127),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R Z1579 u63 63),(R Z5348 u90 90),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6120,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3534,(R Z6949 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R Z5001 u63 63) u127 127),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1820,Z5499,Z1820,Z1820⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6395,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3763,(R Z7249 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4184 u84 84),(R (R Z7752 u28 28) u99 99),(R u65 Z34 65)⟩,⟨Z1049,(R Z5140 u84 84),Z1049,Z1049⟩,⟨(R u104 Z2078 104),(R Z5732 u114 114),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6694,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z297,Z4391,Z297,Z297⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5241 u114 114),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 Z2273 107),(R Z5984 u85 85),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3337,Z6837,Z3337,Z3337⟩⟩,⟨⟨(R Z540 u76 76),Z4716,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5378 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2556 u114 114),Z6180,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3594,(R Z7041 u85 85),Z3594,Z3594⟩⟩,⟨⟨(R Z754 u80 80),(R Z5043 u114 114),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u104 Z1863 104),Z5537,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2769 u85 85),(R Z6450 u85 85),(R Z2769 u85 85),(R Z2769 u85 85)⟩,⟨Z3829,(R Z7491 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4228,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1124 u85 85) u94 94),(R Z5170 u84 84),(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5773 u63 63) u127 127),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z3092 u64 64),Z6735,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4508,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1377,Z5273,Z1377,Z1377⟩,⟨Z2334,Z6022,Z2334,Z2334⟩,⟨Z3390,(R Z6868 u99 99),Z3390,Z3390⟩⟩,⟨⟨Z618,(R Z4917 u84 84),Z618,Z618⟩,⟨(R u65 Z1694 65),(R (R (R Z5414 u63 63) u90 90) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2643,Z6232,Z2643,Z2643⟩,⟨Z3644,Z7084,Z3644,Z3644⟩⟩,⟨⟨(R Z859 u85 85),(R Z5068 u84 84),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1908,(R (R Z5583 u63 63) u127 127),Z1908,Z1908⟩,⟨(R u126 Z2818 126),Z6504,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3874,(R Z7525 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4267 u90 90),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u71 Z1163 71),(R Z5193 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2180,(R (R Z5834 u63 63) u127 127),Z2180,Z2180⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6756,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4586 u63 63) u127 127),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5312 u63 63) u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2393 126),Z6060,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3500,Z6898,Z3500,Z3500⟩⟩,⟨⟨Z650,(R Z4960 u114 114),Z650,Z650⟩,⟨Z1751,(R (R Z5463 u63 63) u127 127),Z1751,Z1751⟩,⟨(R u56 Z2671 56),Z6352,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3707,(R Z7154 u99 99),Z3707,Z3707⟩⟩,⟨⟨Z932,(R Z5091 u84 84),Z932,Z932⟩,⟨(R u104 Z1953 104),(R Z5639 u114 114),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),(R Z6560 u28 28),(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩,⟨Z4068,(R Z7595 u28 28),Z4068,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4136 u84 84),(R Z7695 u28 28),(R u65 Z22 65)⟩,⟨Z982,(R (R Z5121 u84 84) u114 114),Z982,Z982⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R Z5692 u63 63) u127 127),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z2954 121),Z6628,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z284,Z4340,Z284,Z284⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5221 u63 63) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u12 Z2255 12),Z5954,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6808 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z473,(R Z4680 u114 114),Z473,Z473⟩,⟨Z1584,(R Z5355 u90 90),Z1584,Z1584⟩,⟨(R u104 Z2491 104),(R Z6132 u28 28),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3563,(R Z6976 u85 85),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z716 7),(R Z5015 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1827,Z5509,Z1827,Z1827⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z6410 u28 28),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,⟨Z3780,(R Z7256 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4190 u90 90),(R Z7764 u28 28),(R u1 Z38 1)⟩,⟨Z1082,(R Z5146 u84 84),Z1082,Z1082⟩,⟨(R (R u104 Z2082 104) u120 120),(R Z5739 u114 114),(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6708,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4404,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1352,Z5248,Z1352,Z1352⟩,⟨Z2280,(R Z5992 u28 28),Z2280,Z2280⟩,⟨Z3357,(R Z6842 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u16 (R u12 Z551 12) 16),(R (R Z4731 u63 63) u127 127),(R u16 (R u12 Z551 12) 16),(R u16 (R u12 Z551 12) 16)⟩,⟨Z1650,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1650,Z1650⟩,⟨Z2581,Z6192,Z2581,Z2581⟩,⟨Z3610,Z7045,Z3610,Z3610⟩⟩,⟨⟨(R u16 (R u12 Z776 12) 16),(R (R Z5050 u63 63) u127 127),(R u16 (R u12 Z776 12) 16),(R u16 (R u12 Z776 12) 16)⟩,⟨Z1879,(R Z5545 u114 114),Z1879,Z1879⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6460 u85 85),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3840,(R Z7501 u85 85),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4240,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1129,(R Z5174 u84 84),Z1129,Z1129⟩,⟨Z2145,(R (R (R Z5778 u63 63) u114 114) u127 127),Z2145,Z2145⟩,⟨Z3106,Z6739,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z333 71),Z4523,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1384,Z5288,Z1384,Z1384⟩,⟨Z2344,Z6029,Z2344,Z2344⟩,⟨Z3428,Z6884,Z3428,Z3428⟩⟩,⟨⟨Z625,Z4923,Z625,Z625⟩,⟨(R Z1706 u99 99),Z5427,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2652,Z6252,Z2652,Z2652⟩,⟨Z3651,Z7096,Z3651,Z3651⟩⟩,⟨⟨Z879,(R (R Z5073 u84 84) u90 90),Z879,Z879⟩,⟨Z1920,Z5603,Z1920,Z1920⟩,⟨(R u56 Z2828 56),Z6518,(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3878,Z7561,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4276 u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1175 71),(R Z5197 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2187,(R (R (R Z5842 u63 63) u114 114) u127 127),Z2187,Z2187⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6761,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4632,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1470 u30 30),(R Z5320 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2425 u63 63),Z6072,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3506,Z6904,Z3506,Z3506⟩⟩,⟨⟨(R u16 Z654 16),Z4969,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1760,Z5469,Z1760,Z1760⟩,⟨(R u56 Z2677 56),Z6359,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3713,(R Z7203 u85 85),Z3713,Z3713⟩⟩,⟨⟨Z942,(R (R Z5096 u84 84) u114 114),Z942,Z942⟩,⟨Z1960,(R (R Z5646 u63 63) u127 127),Z1960,Z1960⟩,⟨(R u57 Z2938 57),(R Z6568 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z4083,(R Z7616 u99 99),Z4083,Z4083⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37863 ok37863)
