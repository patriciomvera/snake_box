import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s32608 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 900819990360948790) (lf 90117) (lf 90117)) (node (lf 10625756950164884652048) (lf 1008918478931623990) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 128107132035209) (lf 1130507971215212582) (lf 128107132035209) (lf 128107132035209)) (node (lf 2023635) (lf 8191048005539336503318) (lf 2023635) (lf 2023635))) (node (node (lf 9887580933094851559428) (lf 85766202359836) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 102816082665643) (lf 954873077803057216) (lf 102816082665643) (lf 102816082665643)) (node (lf 6107603027) (lf 630578720528236552) (lf 6107603027) (lf 6107603027)) (node (lf 3449251) (lf 7674593220167616217120) (lf 3449251) (lf 3449251))) (node (node (lf 7748434236364146507923) (lf 15302098972) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578662) (lf 119860995244116) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101305045) (lf 8781532959386884407304) (lf 15101305045) (lf 15101305045)) (node (lf 3522871) (lf 8781695105466144456742) (lf 3522871) (lf 3522871))) (node (node (lf 120409073901723) (lf 1008908577555300404) (lf 120409073901723) (lf 120409073901723)) (node (lf 5033730115) (lf 1130491477332590612) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012188368994) (lf 7231979437793722482700) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3457393) (lf 8560226106682844512324) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1335435) (lf 12482723847) (lf 1335435) (lf 1335435)) (node (lf 11208532131) (lf 8486511180285328752694) (lf 11208532131) (lf 11208532131)) (node (lf 112713566560397) (lf 138002266718282) (lf 112713566560397) (lf 112713566560397)) (node (lf 974903) (lf 7674701301061115166742) (lf 974903) (lf 974903))) (node (node (lf 139271) (lf 8264961085922410414108) (lf 139271) (lf 139271)) (node (lf 103915460010125) (lf 1035944469373550656) (lf 103915460010125) (lf 103915460010125)) (node (lf 1531272257522516036) (lf 7010456377123196321800) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3211535) (lf 8781505950983259668512) (lf 3211535) (lf 3211535))) (node (node (lf 14295408773) (lf 1008908582655885370) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651925142) (lf 1117018066544164954) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025195727) (lf 792714907673067532) (lf 123710025195727) (lf 123710025195727)) (node (lf 3547567) (lf 104465416519742) (lf 3547567) (lf 3547567))) (node (node (lf 1279039888305586188) (lf 1035937872303685684) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1459212463387459588) (lf 1130507970141470742) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1908841) (lf 8559964871516177481748) (lf 1908841) (lf 1908841)) (lf 3359103))) (node (node (node (lf 4630814725) (lf 112163608944712) (lf 4630814725) (lf 4630814725)) (node (lf 125355869642914) (lf 7822320309438543102010) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449731147) (lf 134705745166440) (lf 7449731147) (lf 7449731147)) (node (lf 136905775456441) (lf 7010483408616565243930) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 927837191354318986) (lf 954848888547180572) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 16040468655) (lf 16643981376) (lf 16040468655) (lf 16040468655)) (node (lf 2023575) (lf 7674584199774221926408) (lf 2023575) (lf 2023575)) (node (lf 3195163) (lf 1044936279626416164) (lf 3195163) (lf 3195163))) (node (node (lf 10134659209) (lf 1671340) (lf 10134659209) (lf 10134659209)) (node (lf 9224227824150620029098) (lf 1130493675550572552) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123710025212065) (lf 8781325796003048243212) (lf 123710025212065) (lf 123710025212065)) (node (lf 3391829) (lf 1071984266475061352) (lf 3391829) (lf 3391829))) (node (node (lf 8117414155484147122316) (lf 125359358738484) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8412670172896167502018) (lf 1130525562596212762) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136355080077512) (lf 828753600833699860) (lf 136355080077512) (lf 136355080077512)) (lf 85771235622940))) (node (node (node (lf 4899086345) (lf 125359358738443) (lf 4899086345) (lf 4899086345)) (node (lf 126456052375714) (lf 116560715481146) (lf 126456052375714) (lf 126456052375714)) (node (lf 5436416017) (lf 1103509466014089296) (lf 5436416017) (lf 5436416017)) (node (lf 1810621) (lf 7453340374375221149722) (lf 1810621) (lf 1810621))) (node (node (lf 11879587985) (lf 13691486236) (lf 11879587985) (lf 11879587985)) (node (lf 3557187619) (lf 136352864600136) (lf 3557187619) (lf 3557187619)) (node (lf 122610379350171) (lf 855785093397463048) (lf 122610379350171) (lf 122610379350171)) (node (lf 3309863) (lf 855785095410728998) (lf 3309863) (lf 3309863))) (node (node (lf 32437673631771) (lf 837769590141796404) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341815) (lf 1130484879725854732) (lf 4228341815) (lf 4228341815)) (node (lf 15369789635) (lf 6125057699778824273932) (lf 15369789635) (lf 15369789635)) (node (lf 3211615) (lf 1071984267011932264) (lf 3211615) (lf 3211615))) (node (node (lf 14966595743) (lf 8486340043499488362550) (lf 14966595743) (lf 14966595743)) (node (lf 57730333745221) (lf 1130494776941264932) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449944145) (lf 8560145015501272629268) (lf 7449944145) (lf 7449944145)) (lf 1409163)))) (node (node (node (node (lf 155655) (lf 981884783653765174) (lf 155655) (lf 155655)) (node (lf 123705863954589) (lf 1117004869988712502) (lf 123705863954589) (lf 123705863954589)) (node (lf 1486230763019452426) (lf 1103509463195516966) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 2056371) (lf 8781388851895389683734) (lf 2056371) (lf 2056371))) (node (node (lf 95118293082253) (lf 981870486713958428) (lf 95118293082253) (lf 95118293082253)) (node (lf 837765199746654346) (lf 1035937872303685696) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1745107) (lf 5903624711100845686792) (lf 1745107) (lf 1745107)) (node (lf 3383707) (lf 936845490254381088) (lf 3383707) (lf 3383707))) (node (node (lf 46732801122323) (lf 15302230068) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015777091763) (lf 123159530176596) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832803997) (lf 8191291192222633558024) (lf 14832803997) (lf 14832803997)) (node (lf 3506491) (lf 101166478983210) (lf 3506491) (lf 3506491))) (node (node (lf 8043618172539944263818) (lf 109955995140148) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14161584323) (lf 1130507970007253012) (lf 14161584323) (lf 14161584323)) (node (lf 16040927463) (lf 8560145011103226118156) (lf 16040927463) (lf 16040927463)) (node (lf 3424627) (lf 8191291228506517274698) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1597603) (lf 109960491499584) (lf 1597603) (lf 1597603)) (node (lf 11476983971) (lf 15302311990) (lf 11476983971) (lf 11476983971)) (node (lf 121510062301325) (lf 138003608895582) (lf 121510062301325) (lf 121510062301325)) (node (lf 16712130743) (lf 7674728322658879438870) (lf 16712130743) (lf 16712130743))) (node (node (lf 647215) (lf 9150404801462079504412) (lf 647215) (lf 647215)) (node (lf 846771849111306380) (lf 125358956036160) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 117112149942421) (lf 8559982879317617229832) (lf 117112149942421) (lf 117112149942421)) (node (lf 3457297) (lf 792724804888477732) (lf 3457297) (lf 3457297))) (node (node (lf 10256632915856606773254) (lf 119858310889536) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16711622839) (lf 1035953273654001760) (lf 16711622839) (lf 16711622839)) (node (lf 14967070879) (lf 7453151215494289850380) (lf 14967070879) (lf 14967070879)) (node (lf 3260741) (lf 1044942877501489220) (lf 3260741) (lf 3260741))) (node (node (lf 86322065875085) (lf 123158993305652) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907840311491) (lf 1130534358420930582) (lf 125907840311491) (lf 125907840311491)) (node (lf 8121032807) (lf 7010456383720266088468) (lf 8121032807) (lf 8121032807)) (lf 3473791))) (node (node (node (lf 13221568645) (lf 123158993305611) (lf 13221568645) (lf 13221568645)) (node (lf 125355869642884) (lf 109963645616186) (lf 125355869642884) (lf 125355869642884)) (node (lf 14966989007) (lf 1130517868430622782) (lf 14966989007) (lf 14966989007)) (node (lf 1121531563521933496) (lf 828753601236353050) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5435957261) (lf 1035913683047809052) (lf 5435957261) (lf 5435957261)) (node (lf 12819226791) (lf 1117004871196672072) (lf 12819226791) (lf 12819226791)) (node (lf 66526426865737) (lf 828753600028393480) (lf 66526426865737) (lf 66526426865737)) (node (lf 3391773) (lf 936838888352776228) (lf 3391773) (lf 3391773))) (node (node (lf 12416376969) (lf 1117009267364134996) (lf 12416376969) (lf 12416376969)) (node (lf 9224227823600260169882) (lf 138000521560072) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890896033) (lf 7010456379322219577356) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178841) (lf 1071961177267748926) (lf 3178841) (lf 3178841))) (node (node (lf 2214846487) (lf 126459138850868) (lf 2214846487) (lf 2214846487)) (node (lf 8412670172895966150788) (lf 1130494776672829472) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927727) (lf 936845489449074708) (lf 7449927727) (lf 7449927727)) (lf 1008892087766876188))) (node (node (node (lf 13490069641) (lf 1867787) (lf 13490069641) (lf 13490069641)) (node (lf 7046750245) (lf 119859250413626) (lf 7046750245) (lf 7046750245)) (node (lf 123709085573321) (lf 138004682096728) (lf 123709085573321) (lf 123709085573321)) (node (lf 210014640652350) (lf 8560145018799807512602) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1204243) (lf 1026937273742688284) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 1035947774753685594) (lf 12282388643) (lf 12282388643)) (node (lf 122610245066907) (lf 999900281473581064) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244331) (lf 101166210547750) (lf 3244331) (lf 3244331))) (node (node (lf 50031738724379) (lf 954863182198259764) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911309471) (lf 1130491476795719692) (lf 105015911309471) (lf 105015911309471)) (node (lf 1035953273856082082) (lf 828753600296828940) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342687) (lf 8781532989073698357310) (lf 3342687) (lf 3342687))) (node (node (lf 12819095703) (lf 954863182198341686) (lf 12819095703) (lf 12819095703)) (node (lf 48933703852041) (lf 134702523777060) (lf 48933703852041) (lf 48933703852041)) (node (lf 974899) (lf 7674755343157132083220) (lf 974899) (lf 974899)) (lf 4295393291)))) (node (node (node (node (lf 548883) (lf 12214951990) (lf 548883) (lf 548883)) (node (lf 123705863938193) (lf 8486457137089800208438) (lf 123705863938193) (lf 123705863938193)) (node (lf 120410416455883) (lf 1130507971483648042) (lf 120410416455883) (lf 120410416455883)) (node (lf 9224480056518695862450) (lf 8560054944608236683286) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 112710479093893) (lf 10469408796) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915728511147) (lf 119860458373184) (lf 103915728511147) (lf 103915728511147)) (node (lf 1794259) (lf 666607517547266056) (lf 1794259) (lf 1794259)) (node (lf 3260681) (lf 855785095008075808) (lf 3260681) (lf 3260681))) (node (node (lf 46732801122309) (lf 900819992575541302) (lf 46732801122309) (lf 46732801122309)) (node (lf 101717107859607) (lf 1117018066141511764) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332690034767) (lf 8560289124092278980616) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309887) (lf 999892582073565226) (lf 3309887) (lf 3309887))) (node (node (lf 18143888236565) (lf 123151745286196) (lf 18143888236565) (lf 18143888236565)) (node (lf 1859779) (lf 1130488178931875862) (lf 1859779) (lf 1859779)) (node (lf 16040911075) (lf 1044912086343942156) (lf 16040911075) (lf 16040911075)) (node (lf 3424633) (lf 999913472794493008) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1409359877) (lf 116557561364544) (lf 1409359877) (lf 1409359877)) (node (lf 15235113123) (lf 112162668806202) (lf 15235113123) (lf 15235113123)) (node (lf 990906280989769868) (lf 138004682637422) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2039929) (lf 999881586957287446) (lf 2039929) (lf 2039929))) (node (node (lf 1433745) (lf 7822257242551085383708) (lf 1433745) (lf 1433745)) (node (lf 4228243499) (lf 125359358738496) (lf 4228243499) (lf 4228243499)) (node (lf 1098995421161226388) (lf 828750301493461000) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3326229) (lf 7231889378995314442276) (lf 3326229) (lf 3326229))) (node (node (lf 10256632915856606773254) (lf 112163609215048) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1414164371814629418) (lf 15436906598) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332690018337) (lf 8559955859918876213260) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244363) (lf 1071967773800644682) (lf 3244363) (lf 3244363))) (node (node (lf 88521223348365) (lf 981901273039798324) (lf 88521223348365) (lf 88521223348365)) (node (lf 112713432342661) (lf 1130494776270176282) (lf 112713432342661) (lf 112713432342661)) (node (lf 8121032777) (lf 828750302298767380) (lf 8121032777) (lf 8121032777)) (lf 1138695))) (node (node (node (lf 11074183301) (lf 1008922874092453972) (lf 11074183301) (lf 11074183301)) (node (lf 6912663591) (lf 1008918479200059450) (lf 6912663591) (lf 6912663591)) (node (lf 16040714443) (lf 1130531062570352702) (lf 16040714443) (lf 16040714443)) (node (lf 2105595) (lf 7010528444612839030810) (lf 2105595) (lf 2105595))) (node (node (lf 10035389081661512712200) (lf 8265042150715703230492) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 97318457409680) (lf 9150539933640156676168) (lf 97318457409680) (lf 97318457409680)) (node (lf 1549304248486494280) (lf 8781397851398063046664) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3178785) (lf 8781695104366632828964) (lf 3178785) (lf 3178785))) (node (node (lf 12416458889) (lf 1117012565899018330) (lf 12416458889) (lf 12416458889)) (node (lf 103916332482716) (lf 1103489669972656136) (lf 103916332482716) (lf 103916332482716)) (node (lf 1153045214564941984) (lf 8781343810401557757964) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293529) (lf 936859785516154954) (lf 3293529) (lf 3293529))) (node (node (lf 4228112411) (lf 16643981364) (lf 4228112411) (lf 4228112411)) (node (lf 1892553) (lf 1130507970812559392) (lf 1892553) (lf 1892553)) (node (lf 16040902862) (lf 936849887495585812) (lf 16040902862) (lf 16040902862)) (lf 1116978478823964700))) (node (node (node (lf 221195) (lf 16643981323) (lf 221195) (lf 221195)) (node (lf 1333122666856742920) (lf 123157785346106) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 123709085524113) (lf 5534653800828964536328) (lf 123709085524113) (lf 123709085524113)) (node (lf 17249009888) (lf 936833390794637338) (lf 17249009888) (lf 17249009888))) (node (node (lf 10134659219) (lf 1026940572277620764) (lf 10134659219) (lf 10134659219)) (node (lf 837769598262853778) (lf 15034056800) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9224371956933029675162) (lf 855758701897170952) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3391797) (lf 7231979452087373643814) (lf 3391797) (lf 3391797))) (node (node (lf 85232590957989897477251082) (lf 1035927976698888244) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015844126878) (lf 138000521592844) (lf 105015844126878) (lf 105015844126878)) (node (lf 128108474179749) (lf 8560036924712169029644) (lf 128108474179749) (lf 128108474179749)) (node (lf 3514795) (lf 8560226103384309628990) (lf 3514795) (lf 3514795))) (node (node (lf 1318945) (lf 1035927976698970166) (lf 1318945) (lf 1318945)) (node (lf 15638012101) (lf 1130525563267301412) (lf 15638012101) (lf 15638012101)) (node (lf 1666396739890462770) (lf 8781587009179482718228) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 123151745187851)))) (node (node (node (node (lf 1204357) (lf 112162669420602) (lf 1204357) (lf 1204357)) (node (lf 2617548835) (lf 1026940574022451254) (lf 2617548835) (lf 2617548835)) (node (lf 981897982156300426) (lf 1130534359763107882) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 991351) (lf 1071953478404653078) (lf 991351) (lf 991351))) (node (node (lf 7526974222789667537028) (lf 7379517370382741323804) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915460059277) (lf 136353133035584) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698569875) (lf 5903651732698609958920) (lf 14698569875) (lf 14698569875)) (node (lf 3244301) (lf 7674701306558673305632) (lf 3244301) (lf 3244301))) (node (node (lf 14295408787) (lf 125356540788790) (lf 14295408787) (lf 14295408787)) (node (lf 105015642742935) (lf 8486511200076538052698) (lf 105015642742935) (lf 105015642742935)) (node (lf 6376087631) (lf 5903624713299868942348) (lf 6376087631) (lf 6376087631)) (node (lf 3440961) (lf 12349472856) (lf 3440961) (lf 3440961))) (node (node (lf 10477894764999764770828) (lf 136347495432244) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 46734143692867) (lf 1130494776001740822) (lf 46734143692867) (lf 46734143692867)) (node (lf 135805726941351) (lf 5682272796012252938260) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539321) (lf 1044957166320730200) (lf 3539321) (lf 3539321)))) (node (node (node (lf 2483134469) (lf 123154631229504) (lf 2483134469) (lf 2483134469)) (node (lf 3557072901) (lf 125356808339514) (lf 3557072901) (lf 3557072901)) (node (lf 5436465227) (lf 138002266783818) (lf 5436465227) (lf 5436465227)) (node (lf 206716307161176) (lf 8781695096670051434518) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1695883) (lf 102265050841116) (lf 1695883) (lf 1695883)) (node (lf 7449600047) (lf 126459138850880) (lf 7449600047) (lf 7449600047)) (node (lf 1728663) (lf 8560009900915381501960) (lf 1728663) (lf 1728663)) (node (lf 3277079) (lf 1044931881579905060) (lf 3277079) (lf 3277079))) (node (node (lf 1499287) (lf 13423181896) (lf 1499287) (lf 1499287)) (node (lf 105016045559963) (lf 1130480481410842632) (lf 105016045559963) (lf 105016045559963)) (node (lf 1585320401457315872) (lf 6272568601973985820684) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3244369) (lf 1071971072335528016) (lf 3244369) (lf 3244369))) (node (node (lf 6936696433977169445004) (lf 1008926169741606964) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 125908377247941) (lf 1130507970409906202) (lf 125908377247941) (lf 125908377247941)) (node (lf 136904835899593) (lf 8560009907512451268628) (lf 136904835899593) (lf 136904835899593)) (lf 819740903416971292))) (node (node (node (lf 73735) (lf 1008926172627337306) (lf 73735) (lf 73735)) (node (lf 127005875298467) (lf 8043735281518988918842) (lf 127005875298467) (lf 127005875298467)) (node (lf 1712209) (lf 1130517869235929162) (lf 1712209) (lf 1712209)) (node (lf 2105565) (lf 855785094605422618) (lf 2105565) (lf 2105565))) (node (node (lf 14026940557) (lf 954875281658249244) (lf 14026940557) (lf 14026940557)) (node (lf 11879678096) (lf 1035953272043389000) (lf 11879678096) (lf 11879678096)) (node (lf 1558297154224275530) (lf 936845488643768328) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326241) (lf 855780697364217894) (lf 3326241) (lf 3326241))) (node (node (lf 101165137297544) (lf 1117015864433901664) (lf 101165137297544) (lf 101165137297544)) (node (lf 4362592311) (lf 1103509461182251016) (lf 4362592311) (lf 4362592311)) (node (lf 1859683) (lf 7010483400919983849484) (lf 1859683) (lf 1859683)) (node (lf 3440987) (lf 1071971072872398928) (lf 3440987) (lf 3440987))) (node (node (lf 6375858207) (lf 7822257256844736544822) (lf 6375858207) (lf 6375858207)) (node (lf 1646665) (lf 1130517866417356832) (lf 1646665) (lf 1646665)) (node (lf 131407076245678) (lf 7453340371076686266388) (lf 131407076245678) (lf 131407076245678)) (lf 123156845821963))) (node (node (node (lf 1269899) (lf 125355869569052) (lf 1269899) (lf 1269899)) (node (lf 1342097980609806346) (lf 1117018064396681274) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1008921229322190992) (lf 6124949611188743929864) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3252619) (lf 1071941381092212762) (lf 3252619) (lf 3252619))) (node (node (lf 10403111059) (lf 8486511165991677591580) (lf 10403111059) (lf 10403111059)) (node (lf 1387137825643986964) (lf 16644669560) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101305051) (lf 7674728314962298044424) (lf 15101305051) (lf 15101305051)) (node (lf 3522869) (lf 8191291208715307974694) (lf 3522869) (lf 3522869))) (node (node (lf 102814874558611) (lf 900822184887795764) (lf 102814874558611) (lf 102814874558611)) (node (lf 175926223028256) (lf 1130525561656688652) (lf 175926223028256) (lf 175926223028256)) (node (lf 1099004218327990436) (lf 96766419206156) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457383) (lf 7674755369545411149892) (lf 3457383) (lf 3457383))) (node (node (lf 53328528777233) (lf 8486403093894271664182) (lf 53328528777233) (lf 53328528777233)) (node (lf 15638012041) (lf 134701986922534) (lf 15638012041) (lf 15638012041)) (node (lf 2007251) (lf 8781695095570539806740) (lf 2007251) (lf 2007251)) (lf 1138740))))) (node (node (node (node (node (lf 155653) (lf 112162400985142) (lf 155653) (lf 155653)) (node (lf 10625756967207516225564) (lf 125358017265718) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1044949476249731208) (lf 1130514568285077542) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2023603) (lf 720658409657204758) (lf 2023603) (lf 2023603))) (node (node (lf 9887580933094851559428) (lf 900805692213329948) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 102815948431523) (lf 981894675969933376) (lf 102815948431523) (lf 102815948431523)) (node (lf 5704933443) (lf 8559919828922833928200) (lf 5704933443) (lf 5704933443)) (node (lf 3482023) (lf 747685504979615776) (lf 3482023) (lf 3482023))) (node (node (lf 1220629) (lf 126454307012636) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578646) (lf 9150566961834990714964) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101305037) (lf 7674755336560062316552) (lf 15101305037) (lf 15101305037)) (node (lf 3359035) (lf 936845490925469738) (lf 3359035) (lf 3359035))) (node (node (lf 120409073868947) (lf 125356808290356) (lf 120409073868947) (lf 120409073868947)) (node (lf 6644342851) (lf 1130496974890811412) (lf 6644342851) (lf 6644342851)) (node (lf 108203214782563847118798886) (lf 7453340366678639755276) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3482023) (lf 8781587035567761784900) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597579) (lf 12482723851) (lf 1597579) (lf 1597579)) (node (lf 11476967587) (lf 123157516910646) (lf 11476967587) (lf 11476967587)) (node (lf 121509793849485) (lf 134704134488144) (lf 121509793849485) (lf 121509793849485)) (node (lf 7986798647) (lf 855766398478565398) (lf 7986798647) (lf 7986798647))) (node (node (lf 253969) (lf 1026920781068025884) (lf 253969) (lf 253969)) (node (lf 846773498580123812) (lf 14227767360) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1531272257522515988) (lf 7231817306008113594376) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3244303) (lf 8560172043696106668064) (lf 3244303) (lf 3244303))) (node (node (lf 117108525670533) (lf 12483657786) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076626847213796245654) (lf 126458467762266) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321423) (lf 828743704692031500) (lf 15101321423) (lf 15101321423)) (node (lf 3178821) (lf 1044939578966605886) (lf 3178821) (lf 3178821))) (node (node (lf 88521223397525) (lf 13422362676) (lf 88521223397525) (lf 88521223397525)) (node (lf 1459212463588810756) (lf 1130514567211335702) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 8121032807) (lf 6125012668180596998164) (lf 8121032807) (lf 8121032807)) (lf 3383707))) (node (node (node (lf 9463472261) (lf 1008916274136809483) (lf 9463472261) (lf 9463472261)) (node (lf 1026915284114751620) (lf 8043681238323460374586) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449862223) (lf 138004682702958) (lf 7449862223) (lf 7449862223)) (node (lf 141303956185273) (lf 7674566195271317061658) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1187857) (lf 981870486714056732) (lf 1187857) (lf 1187857)) (node (lf 11745452199) (lf 954875284611039304) (lf 11745452199) (lf 11745452199)) (node (lf 135254830104726) (lf 8560027915313891016712) (lf 135254830104726) (lf 135254830104726)) (node (lf 3244315) (lf 7453340379872779288612) (lf 3244315) (lf 3244315))) (node (node (lf 12416376981) (lf 1008922876307046484) (lf 12416376981) (lf 12416376981)) (node (lf 9224227824150620029082) (lf 1130494775062216712) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345490641) (lf 6125012663782550487052) (lf 141302345490641) (lf 141302345490641)) (node (lf 3424597) (lf 936853188446388286) (lf 3424597) (lf 3424597))) (node (node (lf 8117414157133615890572) (lf 1035951066443415604) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 7822338331541218279556) (lf 1130534358689366042) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1957999) (lf 7010510426915794632724) (lf 1957999) (lf 1957999)) (lf 900805696709787676))) (node (node (node (lf 9740205138888510980100) (lf 15033171979) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 126456052433063) (lf 9150539925943575281722) (lf 126456052433063) (lf 126456052433063)) (node (lf 12396644407632502259728) (lf 1130534362313244752) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1153058959936684220) (lf 7674701303260138422298) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 14027071633) (lf 1117004868243882012) (lf 14027071633) (lf 14027071633)) (node (lf 3959873587) (lf 14228750420) (lf 3959873587) (lf 3959873587)) (node (lf 121510733439131) (lf 882806691161735176) (lf 121510733439131) (lf 121510733439131)) (node (lf 3457321) (lf 882806693175001126) (lf 3457321) (lf 3457321))) (node (node (lf 50029859676187) (lf 100059853537332) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228309039) (lf 1103466580496564236) (lf 4228309039) (lf 4228309039)) (node (lf 15369789603) (lf 738667310608580620) (lf 15369789603) (lf 15369789603)) (node (lf 3244383) (lf 7674728344649111994430) (lf 3244383) (lf 3244383))) (node (node (lf 10671579287) (lf 102266795671606) (lf 10671579287) (lf 10671579287)) (node (lf 48933166948361) (lf 1130496975964553252) (lf 48933166948361) (lf 48933166948361)) (node (lf 860241) (lf 8781505944386189901844) (lf 860241) (lf 860241)) (lf 136350985707640)))) (node (node (node (node (lf 155659) (lf 1008906378532012043) (lf 155659) (lf 155659)) (node (lf 15100813471) (lf 8043735279319965663286) (lf 15100813471) (lf 15100813471)) (node (lf 1486237360290619402) (lf 1130534359494672422) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1859795) (lf 828753600967917590) (lf 1859795) (lf 1859795))) (node (node (lf 112710479126669) (lf 1008892084880834588) (lf 112710479126669) (lf 112710479126669)) (node (lf 837764100167843978) (lf 13422362688) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14698586323) (lf 792714907404632072) (lf 14698586323) (lf 14698586323)) (node (lf 3178761) (lf 96767761383456) (lf 3178761) (lf 3178761))) (node (node (lf 29139004465157) (lf 1409076) (lf 29139004465157) (lf 29139004465157)) (node (lf 101717107957927) (lf 9150593983432754987092) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832738461) (lf 8560226073697495678984) (lf 14832738461) (lf 14832738461)) (node (lf 3522875) (lf 1044936280029069354) (lf 3522875) (lf 3522875))) (node (node (lf 8043618171440365453450) (lf 13690732596) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15235326147) (lf 1130517865612050452) (lf 15235326147) (lf 15235326147)) (node (lf 131407277777063) (lf 8560172032700990390284) (lf 131407277777063) (lf 131407277777063)) (node (lf 3252619) (lf 8560226109981379395658) (lf 3252619) (lf 3252619)))) (node (node (node (lf 873787397950750852) (lf 13691347008) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 12013854883) (lf 126456051843126) (lf 12013854883) (lf 12013854883)) (node (lf 121509793800333) (lf 134705745100904) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023655) (lf 8560172038198548529174) (lf 2023655) (lf 2023655))) (node (node (lf 81605370723245044590002182) (lf 837755296893321244) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 846773498580074636) (lf 1035947767908483136) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121510330671253) (lf 8781343808202534502408) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178773) (lf 828753601907441700) (lf 3178773) (lf 3178773))) (node (node (lf 1252017190627065862) (lf 15302230080) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 16644513974) (lf 15302656096) (lf 16644513974) (lf 16644513974)) (node (lf 1008928926708908190) (lf 7674512144379207122956) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3342661) (lf 936859784979284042) (lf 3342661) (lf 3342661))) (node (node (lf 103914386186389) (lf 15302492212) (lf 103914386186389) (lf 103914386186389)) (node (lf 125908377182403) (lf 1103469879971020826) (lf 125908377182403) (lf 125908377182403)) (node (lf 8121032777) (lf 7674539170375017906196) (lf 8121032777) (lf 8121032777)) (lf 3506559))) (node (node (node (lf 10000375941) (lf 15302492299) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 9150485882748046737466) (lf 1368103) (lf 1368103)) (node (lf 16040730831) (lf 138001460691006) (lf 16040730831) (lf 16040730831)) (node (lf 1153058410180968632) (lf 7010510430214329516058) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 2214731785) (lf 10469507100) (lf 2214731785) (lf 2214731785)) (node (lf 16040452263) (lf 8043735289215570313288) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769417) (lf 7010510420318724866056) (lf 66526963769417) (lf 66526963769417)) (node (lf 3440925) (lf 8560226089090658467876) (lf 3440925) (lf 3440925))) (node (node (lf 10805747849) (lf 125358956707930) (lf 10805747849) (lf 10805747849)) (node (lf 12685107373) (lf 134702523547656) (lf 12685107373) (lf 12685107373)) (node (lf 141302345375905) (lf 7674539165976971395084) (lf 141302345375905) (lf 141302345375905)) (node (lf 3211609) (lf 936856486981271620) (lf 3211609) (lf 3211609))) (node (node (lf 4228128799) (lf 1867828) (lf 4228128799) (lf 4228128799)) (node (lf 8412670172896167501956) (lf 1130496975696117792) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 909359) (lf 96766956077076) (lf 909359) (lf 909359)) (lf 125354795687964))) (node (node (node (lf 109960827576452) (lf 15435874315) (lf 109960827576452) (lf 109960827576452)) (node (lf 7046750217) (lf 9150566947541339553850) (lf 7046750217) (lf 7046750217)) (node (lf 123709085556937) (lf 1130534363252768862) (lf 123709085556937) (lf 123709085556937)) (node (lf 210014640521278) (lf 7674728324857902694426) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1543675923) (lf 8486457122796149047324) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 14631403610) (lf 12282388627) (lf 12282388627)) (node (lf 122610245001371) (lf 1044936277747367944) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260715) (lf 999900283486847014) (lf 3260715) (lf 3260715))) (node (node (lf 50031738740763) (lf 981884780365135924) (lf 50031738740763) (lf 50031738740763)) (node (lf 860289795624386718) (lf 1103472078054785036) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 128108474425541) (lf 7010510422517748121612) (lf 128108474425541) (lf 128108474425541)) (node (lf 3408225) (lf 909831584239665214) (lf 3408225) (lf 3408225))) (node (node (lf 14966579351) (lf 981884780365217846) (lf 14966579351) (lf 14966579351)) (node (lf 57729796874249) (lf 138001058660388) (lf 57729796874249) (lf 57729796874249)) (node (lf 811091) (lf 936830092259754004) (lf 811091) (lf 811091)) (lf 9328656436)))) (node (node (node (node (lf 548899) (lf 1116992772475125814) (lf 548899) (lf 548899)) (node (lf 15100813457) (lf 116560447045686) (lf 15100813457) (lf 15100813457)) (node (lf 120410282221763) (lf 1130514568553513002) (lf 120410282221763) (lf 120410282221763)) (node (lf 2040053) (lf 936845489583292438) (lf 2040053) (lf 2040053))) (node (node (lf 112711552835717) (lf 1116978477548339228) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292621) (lf 123158993305664) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728707) (lf 5903633718300100444168) (lf 1728707) (lf 1728707)) (node (lf 3326217) (lf 101165807894560) (lf 3326217) (lf 3326217))) (node (node (lf 10182836931262867980292) (lf 954863188104085558) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135802102669479) (lf 126458065109076) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510338139) (lf 8781695088973470040072) (lf 6510338139) (lf 6510338139)) (node (lf 3350935) (lf 1044928579018358826) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236557) (lf 15301345332) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161633475) (lf 1130491477466808342) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526567) (lf 1071933684510818316) (lf 131407143526567) (lf 131407143526567)) (node (lf 3449251) (lf 1044949469739286608) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483101701) (lf 119856096297024) (lf 2483101701) (lf 2483101701)) (node (lf 8338730055520019054755) (lf 954865381221597242) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 990904631520952460) (lf 134702926594110) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 66528440295513) (lf 1044917583902081046) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1695889) (lf 8043618171436002656284) (lf 1695889) (lf 1695889)) (node (lf 7449468971) (lf 1035951066443415616) (lf 7449468971) (lf 7449468971)) (node (lf 9003002017000365523092) (lf 7010483398720960593928) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162391) (lf 101166882258980) (lf 3162391) (lf 3162391))) (node (node (lf 12282159251) (lf 954873083708735560) (lf 12282159251) (lf 12282159251)) (node (lf 1414164371814629402) (lf 1117019166726881382) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332689952801) (lf 8781316788803793485836) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260747) (lf 114361021169744) (lf 3260747) (lf 3260747))) (node (node (lf 103914654638221) (lf 1008922871206674484) (lf 103914654638221) (lf 103914654638221)) (node (lf 125908377215173) (lf 1130496975293464602) (lf 125908377215173) (lf 125908377215173)) (node (lf 136904835916005) (lf 7010483405318030360596) (lf 136904835916005) (lf 136904835916005)) (lf 94568469200907))) (node (node (node (lf 13221666949) (lf 125358553784404) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 125358017298490) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1827023) (lf 1130534361105285182) (lf 1827023) (lf 1827023)) (node (lf 2056413) (lf 765696604954247194) (lf 2056413) (lf 2056413))) (node (node (lf 9731940489) (lf 8486403079600620503068) (lf 9731940489) (lf 9731940489)) (node (lf 11879694508) (lf 8265123239698251857992) (lf 11879694508) (lf 11879694508)) (node (lf 1549304248956297288) (lf 101166882029576) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3211553) (lf 828755801064947750) (lf 3211553) (lf 3211553))) (node (node (lf 828750302433935496) (lf 125359359361120) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1564735) (lf 1130514566271811592) (lf 1564735) (lf 1564735)) (node (lf 9445746397716005126304) (lf 6272613637970259607564) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3342681) (lf 114361558040656) (lf 3342681) (lf 3342681))) (node (node (lf 6375596059) (lf 837769590544482358) (lf 6375596059) (lf 6375596059)) (node (lf 1892547) (lf 1103489671583268896) (lf 1892547) (lf 1892547)) (node (lf 16040902830) (lf 101165002588180) (lf 16040902830) (lf 16040902830)) (lf 100067101294603))) (node (node (node (lf 352267) (lf 16644137080) (lf 352267) (lf 352267)) (node (lf 162734700527624) (lf 9150593969139103825978) (lf 162734700527624) (lf 162734700527624)) (node (lf 1008921229322191048) (lf 5682227753418909384712) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3162371) (lf 8560226083593100328986) (lf 3162371) (lf 3162371))) (node (node (lf 10403094675) (lf 8486484144393913319452) (lf 10403094675) (lf 10403094675)) (node (lf 29140480991253) (lf 1117015866581385312) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956933029609626) (lf 8560145008904202862600) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3424565) (lf 7674701309857208188966) (lf 3424565) (lf 3424565))) (node (node (lf 85232590957989897410068490) (lf 12214255668) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015575691422) (lf 1130507969470382092) (lf 105015575691422) (lf 105015575691422)) (node (lf 1099005867797004484) (lf 765688908372852748) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3539297) (lf 999903577189843006) (lf 3539297) (lf 3539297))) (node (node (lf 35736342749213) (lf 12214337590) (lf 35736342749213) (lf 35736342749213)) (node (lf 13490495625) (lf 1103509463061299236) (lf 13490495625) (lf 13490495625)) (node (lf 2023669) (lf 1044916484390453268) (lf 2023669) (lf 2023669)) (lf 123154631229492)))) (node (node (node (node (lf 1335429) (lf 954865384912748602) (lf 1335429) (lf 1335429)) (node (lf 2885984291) (lf 119858981978166) (lf 2885984291) (lf 2885984291)) (node (lf 981897982089117834) (lf 16443179184) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121147495) (lf 101165136805910) (lf 8121147495) (lf 8121147495))) (node (node (lf 7527046280383705464964) (lf 918834390011133980) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915728511141) (lf 981901273039798336) (lf 103915728511141) (lf 103915728511141)) (node (lf 1744981) (lf 6125012661583527231496) (lf 1744981) (lf 1744981)) (node (lf 3260685) (lf 855771896036704288) (lf 3260685) (lf 3260685))) (node (node (lf 117108525670547) (lf 12215222326) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802505322663) (lf 123159932829786) (lf 135802505322663) (lf 135802505322663)) (node (lf 6376087583) (lf 6051198665889813790732) (lf 6376087583) (lf 6376087583)) (node (lf 3473729) (lf 122058140155998) (lf 3473729) (lf 3473729))) (node (node (lf 1279039888305635348) (lf 954873077803057204) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 11953868501719538221060) (lf 1130496975025029142) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16040911015) (lf 7010438369321756573716) (lf 16040911015) (lf 16040911015)) (node (lf 3187075) (lf 1071984262045827160) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 524299) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565667) (lf 1035930175722225722) (lf 125905692565667) (lf 125905692565667)) (node (lf 6376005711) (lf 134704134553680) (lf 6376005711) (lf 6376005711)) (node (lf 206716307046488) (lf 6125039693076896153626) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1433759) (lf 9150422815860589019164) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 1867840) (lf 11879702699) (lf 11879702699)) (node (lf 2023647) (lf 8781370829800298774536) (lf 2023647) (lf 2023647)) (node (lf 3293463) (lf 1071953479344177188) (lf 3293463) (lf 3293463))) (node (node (lf 12282159251) (lf 1117002670294368328) (lf 12282159251) (lf 12282159251)) (node (lf 105015911276699) (lf 1130485978969063432) (lf 105015911276699) (lf 105015911276699)) (node (lf 1585320401457250336) (lf 7010438364923710062604) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260753) (lf 122057602613336) (lf 3260753) (lf 3260753))) (node (node (lf 8117288054694580748428) (lf 125358956036148) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 117111747289221) (lf 1130514567479771162) (lf 117111747289221) (lf 117111747289221)) (node (lf 136355080093924) (lf 7010501419716539875348) (lf 136355080093924) (lf 136355080093924)) (lf 837755296490422279))) (node (node (node (lf 188423) (lf 14630469643) (lf 188423) (lf 188423)) (node (lf 127005875364007) (lf 8265096210403906191418) (lf 127005875364007) (lf 127005875364007)) (node (lf 53331750412361) (lf 1130525565817438282) (lf 53331750412361) (lf 53331750412361)) (node (lf 2105533) (lf 936849887898239002) (lf 2105533) (lf 2105533))) (node (node (lf 10805715081) (lf 1008918477186793500) (lf 10805715081) (lf 10805715081)) (node (lf 1466419) (lf 15302459464) (lf 1466419) (lf 1466419)) (node (lf 1558297154224275482) (lf 96766150770696) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211559) (lf 936845490657034278) (lf 3211559) (lf 3211559))) (node (node (lf 101165808402568) (lf 1867948) (lf 101165808402568) (lf 101165808402568)) (node (lf 4362592303) (lf 1130531058946473992) (lf 4362592303) (lf 4362592303)) (node (lf 6913024067) (lf 7674566187574735667212) (lf 6913024067) (lf 6913024067)) (node (lf 3490139) (lf 127555697705048) (lf 3490139) (lf 3490139))) (node (node (lf 10805829787) (lf 8043618185729653817398) (lf 10805829787) (lf 10805829787)) (node (lf 48933703852101) (lf 1130525562998865952) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407076245678) (lf 7674701299961603538964) (lf 131407076245678) (lf 131407076245678)) (lf 15302230027))) (node (node (node (lf 1400971) (lf 11544002588) (lf 1400971) (lf 1400971)) (node (lf 1342104577880973322) (lf 126456320278586) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 1008921229322158224) (lf 792710509358055432) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3260675) (lf 792724804620042272) (lf 3260675) (lf 3260675))) (node (node (lf 12013723795) (lf 123155772080156) (lf 12013723795) (lf 12013723795)) (node (lf 169328347742228) (lf 8265123246295321624660) (lf 169328347742228) (lf 169328347742228)) (node (lf 14832853205) (lf 882780299661443080) (lf 14832853205) (lf 14832853205)) (node (lf 3359031) (lf 8560226090190170095654) (lf 3359031) (lf 3359031))) (node (node (lf 120407060603027) (lf 112162668757044) (lf 120407060603027) (lf 120407060603027)) (node (lf 175926223028256) (lf 1103509461450686476) (lf 175926223028256) (lf 175926223028256)) (node (lf 1099005867796758692) (lf 1044931879969292300) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3285391) (lf 8560199085085080240196) (lf 3285391) (lf 3285391))) (node (node (lf 53330676293661) (lf 109963377180726) (lf 53330676293661) (lf 53330676293661)) (node (lf 128107132035269) (lf 138000521805862) (lf 128107132035269) (lf 128107132035269)) (node (lf 2007219) (lf 5903651740395191353366) (lf 2007219) (lf 2007219)) (lf 837769595577647158))))) (node (node (node (node (node (lf 286725) (lf 954863185889493046) (lf 286725) (lf 286725)) (node (lf 10625756967207516225552) (lf 1035940076695896118) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1663051) (lf 1130517866820010022) (lf 1663051) (lf 1663051)) (node (lf 2056419) (lf 7674584207470803320854) (lf 2056419) (lf 2056419))) (node (node (lf 1206973497100812292) (lf 112160655441948) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 102816082649251) (lf 1008916274136809536) (lf 102816082649251) (lf 102816082649251)) (node (lf 6107586627) (lf 8781280757807751200776) (lf 6107586627) (lf 6107586627)) (node (lf 3514795) (lf 765699903489130528) (lf 3514795) (lf 3514795))) (node (node (lf 29139004465171) (lf 136349911810076) (lf 29139004465171) (lf 29139004465171)) (node (lf 11437512780695877238806) (lf 1026943874570649684) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101304989) (lf 8560199052099731406856) (lf 15101304989) (lf 15101304989)) (node (lf 3391803) (lf 96768432472106) (lf 3391803) (lf 3391803))) (node (node (lf 6862900449933387776138) (lf 12482723892) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1614019) (lf 134701986775060) (lf 1614019) (lf 1614019)) (node (lf 13208400242012188368934) (lf 7674701295563557027852) (lf 13208400242012188368934) (lf 13208400242012188368934)) (node (lf 3359091) (lf 1044942872669519940) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1335443) (lf 12483387450) (lf 1335443) (lf 1335443)) (node (lf 12013838499) (lf 9150593966940080570422) (lf 12013838499) (lf 12013838499)) (node (lf 121510062301381) (lf 138002669371472) (lf 121510062301381) (lf 121510062301381)) (node (lf 16712130791) (lf 8191210135125922136086) (lf 16712130791) (lf 16712130791))) (node (node (lf 385041) (lf 8486322014807327686684) (lf 385041) (lf 385041)) (node (lf 792728653582860428) (lf 1117009263874179136) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1531270608053633044) (lf 7674539163777948139528) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260687) (lf 1044923081460219936) (lf 3260687) (lf 3260687))) (node (node (lf 954848892909928580) (lf 109962706092096) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651826838) (lf 9150621008329054142554) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101321375) (lf 7010429357724455305228) (lf 15101321375) (lf 15101321375)) (node (lf 3195205) (lf 1071961176730878014) (lf 3195205) (lf 3195205))) (node (node (lf 88521223397517) (lf 1117002666804314164) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907571876035) (lf 1130517865746268182) (lf 125907571876035) (lf 125907571876035)) (node (lf 7047274569) (lf 6272586620770541846548) (lf 7047274569) (lf 7047274569)) (lf 3408255))) (node (node (node (lf 10000343173) (lf 1117002668079775816) (lf 10000343173) (lf 10000343173)) (node (lf 125355399856260) (lf 8265042167208377647162) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027448523) (lf 1130511271360757822) (lf 14027448523) (lf 14027448523)) (node (lf 1153058410315284712) (lf 720660608680460314) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1140957193) (lf 1008892084880932892) (lf 1140957193) (lf 1140957193)) (node (lf 12819226795) (lf 1035940077903855688) (lf 12819226795) (lf 12819226795)) (node (lf 53332287332425) (lf 8781388844198808289288) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277083) (lf 7674728330355460833316) (lf 3277083) (lf 3277083))) (node (node (lf 10805764233) (lf 125358554054740) (lf 10805764233) (lf 10805764233)) (node (lf 9224227824150619963546) (lf 1130496974085505032) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123710025113761) (lf 6272586616372495335436) (lf 123710025113761) (lf 123710025113761)) (node (lf 3490133) (lf 104465953390654) (lf 3490133) (lf 3490133))) (node (node (lf 1302559) (lf 15033172020) (lf 1302559) (lf 1302559)) (node (lf 8412634141899923931268) (lf 1103472079396962336) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909415) (lf 7674593213570546450452) (lf 909415) (lf 909415)) (lf 954848892238331932))) (node (node (node (lf 9731907717) (lf 15033524320) (lf 9731907717) (lf 9731907717)) (node (lf 1035927981531652258) (lf 8265123232001670463546) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 114912858317001) (lf 138003608223832) (lf 114912858317001) (lf 114912858317001)) (node (lf 7449862207) (lf 855768597501820954) (lf 7449862207) (lf 7449862207))) (node (node (lf 14027202705) (lf 8043735265026314502172) (lf 14027202705) (lf 14027202705)) (node (lf 3959840803) (lf 1117009269511618644) (lf 3959840803) (lf 3959840803)) (node (lf 121510733373595) (lf 936849886690279432) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162411) (lf 909828290939273254) (lf 3162411) (lf 3162411))) (node (node (lf 32437539397651) (lf 900819985864507444) (lf 32437539397651) (lf 32437539397651)) (node (lf 96111964126363120197550110) (lf 1130488178260787212) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504007363) (lf 8560027917512914272268) (lf 15504007363) (lf 15504007363)) (node (lf 3277151) (lf 882809986475393086) (lf 3277151) (lf 3277151))) (node (node (lf 12819095707) (lf 9150422830154240180278) (lf 12819095707) (lf 12819095707)) (node (lf 57729259970569) (lf 134701986906148) (lf 57729259970569) (lf 57729259970569)) (node (lf 202317522337872) (lf 7674728321559367811092) (lf 202317522337872) (lf 202317522337872)) (lf 100064886702132)))) (node (node (node (node (lf 286731) (lf 1008906381418037302) (lf 286731) (lf 286731)) (node (lf 10805813393) (lf 8265096208204882935862) (lf 10805813393) (lf 10805813393)) (node (lf 12175256455500754599946) (lf 138000521838634) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1859763) (lf 7674593214670058078230) (lf 1859763) (lf 1859763))) (node (node (lf 112711552868493) (lf 125354794975260) (lf 112711552868493) (lf 112711552868493)) (node (lf 837765199679471754) (lf 1117002666804314176) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14295916739) (lf 7010429355525432049672) (lf 14295916739) (lf 14295916739)) (node (lf 3211529) (lf 1044931881311469600) (lf 3211529) (lf 3211529))) (node (node (lf 46731190509573) (lf 837769597792239670) (lf 46731190509573) (lf 46731190509573)) (node (lf 105015777091751) (lf 1035953272848695380) (lf 105015777091751) (lf 105015777091751)) (node (lf 8265136760400524181660) (lf 8781587002582412951560) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3244351) (lf 909820589123387434) (lf 3244351) (lf 3244351))) (node (node (lf 8043618172539877081226) (lf 116553870213172) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1663171) (lf 1103509461987557396) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 8781532961585907662860) (lf 16577798375) (lf 16577798375)) (node (lf 3375481) (lf 8781587038866296668234) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1089541) (lf 116553870213127) (lf 1089541) (lf 1089541)) (node (lf 15235080355) (lf 136351656640566) (lf 15235080355) (lf 15235080355)) (node (lf 990906280989769924) (lf 138004279984232) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16577781943) (lf 909809594007109654) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187979) (lf 7379535384781250838556) (lf 1187979) (lf 1187979)) (node (lf 1433647) (lf 14630469696) (lf 1433647) (lf 1433647)) (node (lf 1098999269653364932) (lf 6125039683181291503624) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3195157) (lf 7674593222366639472676) (lf 3195157) (lf 3195157))) (node (node (lf 1252030384766599174) (lf 1409088) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 1531963) (lf 126458870415456) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 666609716570521612) (lf 1843297) (lf 1843297)) (node (lf 3162443) (lf 111062486286410) (lf 3162443) (lf 3162443))) (node (node (lf 121506572230805) (lf 1671220) (lf 121506572230805) (lf 121506572230805)) (node (lf 117111747322053) (lf 1130491477735243802) (lf 117111747322053) (lf 117111747322053)) (node (lf 991337) (lf 693635712381304852) (lf 991337) (lf 991337)) (lf 3539327))) (node (node (node (lf 11074117765) (lf 1671179) (lf 11074117765) (lf 11074117765)) (node (lf 3691372583) (lf 954875283671515194) (lf 3691372583) (lf 3691372583)) (node (lf 1695947) (lf 1130525565012131902) (lf 1695947) (lf 1695947)) (node (lf 2056411) (lf 7674593216869081333786) (lf 2056411) (lf 2056411))) (node (node (lf 5435957257) (lf 1116978477548437532) (lf 5435957257) (lf 5435957257)) (node (lf 16040583343) (lf 8265096218100487585864) (lf 16040583343) (lf 16040583343)) (node (lf 1549291054346960968) (lf 7231871349203642138632) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3490077) (lf 999889283538681892) (lf 3490077) (lf 3490077))) (node (node (lf 12416458901) (lf 1035947772606201946) (lf 12416458901) (lf 12416458901)) (node (lf 12685107357) (lf 138001058430984) (lf 12685107357) (lf 12685107357)) (node (lf 1153045214564942032) (lf 693631314334793740) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3227993) (lf 107764488273988) (lf 3227993) (lf 3227993))) (node (node (lf 6375612447) (lf 136354743648308) (lf 6375612447) (lf 6375612447)) (node (lf 1646787) (lf 138000521756704) (lf 1646787) (lf 1646787)) (node (lf 7449927759) (lf 1044931880506163220) (lf 7449927759) (lf 7449927759)) (lf 10469212171))) (node (node (node (lf 1138699) (lf 1117019160754192486) (lf 1138699) (lf 1138699)) (node (lf 7046733833) (lf 1026943872825819194) (lf 7046733833) (lf 7046733833)) (node (lf 114912724066449) (lf 1103512766159634536) (lf 114912724066449) (lf 114912724066449)) (node (lf 210014103650366) (lf 8560172040397571784730) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1812111379) (lf 9150539909450900865052) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 1117012568046501978) (lf 12550824099) (lf 12550824099)) (node (lf 120410684874907) (lf 7231979435594699227144) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309867) (lf 1044936279760633894) (lf 3309867) (lf 3309867))) (node (node (lf 85231410240267290920763402) (lf 1008906378532012084) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015844192430) (lf 1130494775330652172) (lf 105015844192430) (lf 105015844192430)) (node (lf 128108474425509) (lf 7674593209172499939340) (lf 128108474425509) (lf 128108474425509)) (node (lf 3440993) (lf 936853182003937342) (lf 3440993) (lf 3440993))) (node (node (lf 14966841503) (lf 1008906378532094006) (lf 14966841503) (lf 14966841503)) (node (lf 57730333745161) (lf 1130507971080994852) (lf 57730333745161) (lf 57730333745161)) (node (lf 811059) (lf 8191291198819703324692) (lf 811059) (lf 811059)) (lf 119856096297012)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102263910039610) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1008894837821505680) (lf 9150539923744552026166) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8043708269824413548682) (lf 1130517867088445482) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007269) (lf 96767090294806) (lf 2007269) (lf 2007269))) (node (node (lf 112711552966797) (lf 6863008536317934354460) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915460059301) (lf 15302492224) (lf 103915460059301) (lf 103915460059301)) (node (lf 1728659) (lf 7674521149379438624776) (lf 1728659) (lf 1728659)) (node (lf 3178765) (lf 1044936279357980704) (lf 3178765) (lf 3178765))) (node (node (lf 10182981046450943836164) (lf 981884785868357686) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015642841255) (lf 136353669906516) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332690034719) (lf 5534689831825006821388) (lf 53332690034719) (lf 53332690034719)) (node (lf 3375425) (lf 104465954111550) (lf 3375425) (lf 3375425))) (node (node (lf 15944730714125) (lf 126450682822708) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 1103472078725873686) (lf 15235375299) (lf 15235375299)) (node (lf 15504007335) (lf 8560289126291302236172) (lf 15504007335) (lf 15504007335)) (node (lf 3473785) (lf 1071971067906162768) (lf 3473785) (lf 3473785)))) (node (node (node (lf 4630585349) (lf 123151745286151) (lf 4630585349) (lf 4630585349)) (node (lf 1351717) (lf 981886979388473402) (lf 1351717) (lf 1351717)) (node (lf 990906280989720716) (lf 138001461477438) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1693419988264484952) (lf 1071939182068957206) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1302667) (lf 8264979100320919928860) (lf 1302667) (lf 1302667)) (node (lf 4228243495) (lf 15033172032) (lf 4228243495) (lf 4228243495)) (node (lf 1098999269653250196) (lf 7674566185375712411656) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3211543) (lf 936845490522816548) (lf 3211543) (lf 3211543))) (node (node (lf 1237139) (lf 1008916279237279816) (lf 1237139) (lf 1237139)) (node (lf 1414164371814563866) (lf 16644866168) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332287299617) (lf 5682272791614206427148) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178833) (lf 999913478297469008) (lf 3178833) (lf 3178833))) (node (node (lf 103914386137229) (lf 14227767348) (lf 103914386137229) (lf 103914386137229)) (node (lf 117111478853765) (lf 138000521707546) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108608659657) (lf 7674566191972782178324) (lf 128108608659657) (lf 128108608659657)) (lf 94568470110236))) (node (node (node (lf 13221798021) (lf 14227767307) (lf 13221798021) (lf 13221798021)) (node (lf 100617059360931) (lf 13691732026) (lf 100617059360931) (lf 100617059360931)) (node (lf 1958095) (lf 134703328460868) (lf 1958095) (lf 1958095)) (node (lf 2056381) (lf 96767358730266) (lf 2056381) (lf 2056381))) (node (node (lf 10805715085) (lf 109961632350236) (lf 10805715085) (lf 10805715085)) (node (lf 97318457409680) (lf 119860189937736) (lf 97318457409680) (lf 97318457409680)) (node (lf 1794139) (lf 855780695350951944) (lf 1794139) (lf 1794139)) (node (lf 3244321) (lf 7674611237864660615206) (lf 3244321) (lf 3244321))) (node (node (lf 87970997764232) (lf 1035951071141085280) (lf 87970997764232) (lf 87970997764232)) (node (lf 35738356244535) (lf 1130517864806744072) (lf 35738356244535) (lf 35738356244535)) (node (lf 1153045214564843680) (lf 792721504742932492) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3359067) (lf 999913478834339920) (lf 3359067) (lf 3359067))) (node (node (lf 4228112407) (lf 7379535399074901999670) (lf 4228112407) (lf 4228112407)) (node (lf 1892559) (lf 1130511269347491872) (lf 1892559) (lf 1892559)) (node (lf 131407076245678) (lf 1044936278552674324) (lf 131407076245678) (lf 131407076245678)) (lf 100067101990966))) (node (node (node (lf 614411) (lf 981879287236476956) (lf 614411) (lf 614411)) (node (lf 1400875) (lf 1035953271103864890) (lf 1400875) (lf 1400875)) (node (lf 8265082710607389065360) (lf 5903588682303826657288) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3187075) (lf 999883785980543002) (lf 3187075) (lf 3187075))) (node (node (lf 12013707411) (lf 119857237147676) (lf 12013707411) (lf 12013707411)) (node (lf 169328347856932) (lf 1867980) (lf 169328347856932) (lf 169328347856932)) (node (lf 9224362949183415074970) (lf 8781505937789120135176) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3473717) (lf 7674728331454972461094) (lf 3473717) (lf 3473717))) (node (node (lf 87421711769747) (lf 1116992771199516724) (lf 87421711769747) (lf 87421711769747)) (node (lf 860289795624386718) (lf 1130514566540247052) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1099005867797004452) (lf 8560054939110678544396) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3408231) (lf 1044939574134636606) (lf 3408231) (lf 3408231))) (node (node (lf 53330676293663) (lf 1116992771199598646) (lf 53330676293663) (lf 53330676293663)) (node (lf 15638077641) (lf 1130534359360454692) (lf 15638077641) (lf 15638077641)) (node (lf 2056437) (lf 1071938082557329428) (lf 2056437) (lf 2056437)) (lf 425991)))) (node (node (node (node (lf 1597573) (lf 981886982677020730) (lf 1597573) (lf 1597573)) (node (lf 2886000675) (lf 9150566945342316298294) (lf 2886000675) (lf 2886000675)) (node (lf 114912724082885) (lf 16845832368) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121147447) (lf 1044936278686892054) (lf 8121147447) (lf 8121147447))) (node (node (lf 7527046286980775231620) (lf 7822239228152575868956) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318390243469) (lf 1008922871206674496) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972369429) (lf 792718205939564552) (lf 48933972369429) (lf 48933972369429)) (node (lf 3326221) (lf 8191210140623480274976) (lf 3326221) (lf 3326221))) (node (node (lf 10537312389) (lf 102266124632122) (lf 10537312389) (lf 10537312389)) (node (lf 7010591510958326464662) (lf 9150593986731289870426) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12913153249393756454942) (lf 6124985642184786214924) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3506497) (lf 127555698294888) (lf 3506497) (lf 3506497))) (node (node (lf 1279039888305635340) (lf 981894675969933364) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1459205866317692932) (lf 138000521674774) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16577781927) (lf 7674521155976508391444) (lf 16577781927) (lf 16577781927)) (lf 3219847))) (node (node (node (lf 2483200005) (lf 1138752) (lf 2483200005) (lf 2483200005)) (node (lf 125905692565637) (lf 12482773050) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449747535) (lf 138002669437008) (lf 7449747535) (lf 7449747535)) (node (lf 141303956300009) (lf 6272613645666841002010) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1695903) (lf 900805692213428252) (lf 1695903) (lf 1695903)) (node (lf 11879702695) (lf 136354743648320) (lf 11879702695) (lf 11879702695)) (node (lf 1826967) (lf 792723703497785352) (lf 1826967) (lf 1826967)) (node (lf 3326231) (lf 936849888569327652) (lf 3326231) (lf 3326231))) (node (node (lf 12282224791) (lf 119860459044954) (lf 12282224791) (lf 12282224791)) (node (lf 105015911211163) (lf 1130488177992351752) (lf 105015911211163) (lf 105015911211163)) (node (lf 1585320401054597152) (lf 675616915825278988) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3342673) (lf 127555160834136) (lf 3342673) (lf 3342673))) (node (node (lf 8117414157133615939732) (lf 14630469684) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125907840311429) (lf 1130517866014703642) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108541542600) (lf 7674584206371291693076) (lf 128108541542600) (lf 128108541542600)) (lf 837755301926486044))) (node (node (node (lf 319495) (lf 14630871130) (lf 319495) (lf 319495)) (node (lf 100067236438178) (lf 1026937275755954234) (lf 100067236438178) (lf 100067236438178)) (node (lf 6510223439) (lf 1130534361910591562) (lf 6510223439) (lf 6510223439)) (node (lf 2007261) (lf 101165405241370) (lf 2007261) (lf 2007261))) (node (node (lf 11879456905) (lf 125358017052700) (lf 11879456905) (lf 11879456905)) (node (lf 3691421747) (lf 1117018065336205384) (lf 3691421747) (lf 3691421747)) (node (lf 1558297154224209946) (lf 1044931879700856840) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227943) (lf 96768164036646) (lf 3227943) (lf 3227943))) (node (node (lf 101165808386184) (lf 15436447846) (lf 101165808386184) (lf 101165808386184)) (node (lf 4362592287) (lf 1130534357481406472) (lf 4362592287) (lf 4362592287)) (node (lf 6913024035) (lf 720652912099065868) (lf 6913024035) (lf 6913024035)) (node (lf 3539291) (lf 130854232637528) (lf 3539291) (lf 3539291))) (node (node (lf 10805829783) (lf 8264979114614571089974) (lf 10805829783) (lf 10805829783)) (node (lf 57729796874309) (lf 1103509462792863776) (lf 57729796874309) (lf 57729796874309)) (node (lf 909417) (lf 855765298966937620) (lf 909417) (lf 909417)) (lf 1409031))) (node (node (node (lf 1663115) (lf 819740897712701468) (lf 1663115) (lf 1663115)) (node (lf 10994520702000933650442) (lf 136351925076026) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1008921229187940496) (lf 7010393326728413020168) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3293443) (lf 828753601639006240) (lf 3293443) (lf 3293443))) (node (node (lf 12013756563) (lf 9150593952646429409308) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 1026940576035717204) (lf 1499191) (lf 1499191)) (node (lf 14832853197) (lf 8191237149027105013768) (lf 14832853197) (lf 14832853197)) (node (lf 3408183) (lf 8781587019075087368230) (lf 3408183) (lf 3408183))) (node (node (lf 120409073885339) (lf 954865381221548084) (lf 120409073885339) (lf 120409073885339)) (node (lf 21475368992) (lf 1130534357749841932) (lf 21475368992) (lf 21475368992)) (node (lf 1892455) (lf 855785093665898508) (lf 1892455) (lf 1892455)) (node (lf 3375473) (lf 936856480538820676) (lf 3375473) (lf 3375473))) (node (node (lf 53330676293649) (lf 954875283403079734) (lf 53330676293649) (lf 53330676293649)) (node (lf 114912455598217) (lf 134702523793446) (lf 114912455598217) (lf 114912455598217)) (node (lf 2056439) (lf 7010456384819777716246) (lf 2056439) (lf 2056439)) (lf 100059853537291))))) (node (node (node (node (node (lf 548869) (lf 981884780365135879) (lf 548869) (lf 548869)) (node (lf 10805829789) (lf 13691699254) (lf 10805829789) (lf 10805829789)) (node (lf 12175256455500754599946) (lf 1130525563401519142) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2056403) (lf 738672808166719510) (lf 2056403) (lf 2056403))) (node (node (lf 1206980094170578948) (lf 954848888547082268) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 783720904639398026) (lf 125357747929152) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6107586579) (lf 5682263782215928414216) (lf 6107586579) (lf 6107586579)) (node (lf 3547567) (lf 101166882226208) (lf 3547567) (lf 3547567))) (node (node (lf 46731190509587) (lf 119858310889524) (lf 46731190509587) (lf 46731190509587)) (node (lf 93696104730988573316399126) (lf 8486511196778003169364) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14832804045) (lf 936823495189987336) (lf 14832804045) (lf 14832804045)) (node (lf 3440955) (lf 1071953479746830378) (lf 3440955) (lf 3440955))) (node (node (lf 8043492070650799079562) (lf 1116994970222805044) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13624713411) (lf 138000521658388) (lf 13624713411) (lf 13624713411)) (node (lf 15638257891) (lf 855760900920426508) (lf 15638257891) (lf 15638257891)) (node (lf 3391859) (lf 8560289157077627813956) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1597587) (lf 1116994971498381370) (lf 1597587) (lf 1597587)) (node (lf 15235063971) (lf 1035953270835429430) (lf 15235063971) (lf 15235063971)) (node (lf 114912724033677) (lf 16443113560) (lf 114912724033677) (lf 114912724033677)) (node (lf 2040055) (lf 8560145016600784257046) (lf 2040055) (lf 2040055))) (node (node (lf 647185) (lf 100066027552796) (lf 647185) (lf 647185)) (node (lf 846773498580123788) (lf 1008926169741606976) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1531272257522401300) (lf 693629115311538184) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3293455) (lf 8560289137286418513952) (lf 3293455) (lf 3293455))) (node (node (lf 1237015) (lf 116559775957056) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 136354072559706) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967070927) (lf 7231790286609372577804) (lf 14967070927) (lf 14967070927)) (node (lf 3227973) (lf 107763951403076) (lf 3227973) (lf 3227973))) (node (node (lf 103914654638235) (lf 119860458373172) (lf 103914654638235) (lf 103914654638235)) (node (lf 117111747289283) (lf 1103509462121775126) (lf 117111747289283) (lf 117111747289283)) (node (lf 860263) (lf 828747003763834900) (lf 860263) (lf 860263)) (lf 3441023))) (node (node (node (lf 11074084997) (lf 119860458774618) (lf 11074084997) (lf 11074084997)) (node (lf 1026915284114751620) (lf 1026930678686089274) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1712335) (lf 1130514569895690302) (lf 1712335) (lf 1712335)) (node (lf 1153058410315284664) (lf 738675007189975066) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 2214731789) (lf 125354795073564) (lf 2214731789) (lf 2214731789)) (node (lf 16040452267) (lf 13691846728) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769429) (lf 792724803009429512) (lf 66526963769429) (lf 66526963769429)) (node (lf 3375389) (lf 909817290588504100) (lf 3375389) (lf 3375389))) (node (node (lf 12416458903) (lf 14228488276) (lf 12416458903) (lf 12416458903)) (node (lf 9224218816401005428890) (lf 134701986676744) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 141302345490593) (lf 828747003226963980) (lf 141302345490593) (lf 141302345490593)) (node (lf 3539285) (lf 1044939579503476798) (lf 3539285) (lf 3539285))) (node (node (lf 2214846491) (lf 1117015860944044084) (lf 2214846491) (lf 2214846491)) (node (lf 8412670170696942895236) (lf 1130493677161185312) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927759) (lf 7010528441314304147476) (lf 7449927759) (lf 7449927759)) (lf 981870490002604060))) (node (node (node (lf 13490004101) (lf 1117015862219309152) (lf 13490004101) (lf 13490004101)) (node (lf 2617548809) (lf 1026940574290886714) (lf 2617548809) (lf 2617548809)) (node (lf 123709085573325) (lf 134705744511064) (lf 123709085573325) (lf 123709085573325)) (node (lf 210014640652382) (lf 8191210137324945391642) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 7674638256168252833928) (lf 8265096193911231774748) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12550856883) (lf 125358956970074) (lf 12550856883) (lf 12550856883)) (node (lf 122610245066955) (lf 101164197281800) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195179) (lf 936849888703545382) (lf 3195179) (lf 3195179))) (node (node (lf 50029725442067) (lf 112162400288820) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015911309487) (lf 1103469879031496716) (lf 105015911309487) (lf 105015911309487)) (node (lf 15504007331) (lf 792724803277864972) (lf 15504007331) (lf 15504007331)) (node (lf 3318163) (lf 8560172060188781084734) (lf 3318163) (lf 3318163))) (node (node (lf 14966579355) (lf 112162400370742) (lf 14966579355) (lf 14966579355)) (node (lf 57730333810761) (lf 138000521789476) (lf 57730333810761) (lf 57730333810761)) (node (lf 974931) (lf 882786896731209748) (lf 974931) (lf 974931)) (lf 102263909990452)))) (node (node (node (node (lf 286739) (lf 125356540518454) (lf 286739) (lf 286739)) (node (lf 15100813469) (lf 1026937275487518774) (lf 15100813469) (lf 15100813469)) (node (lf 113813212455107) (lf 138001058709546) (lf 113813212455107) (lf 113813212455107)) (node (lf 1728691) (lf 765694405930991638) (lf 1728691) (lf 1728691))) (node (node (lf 95118293049477) (lf 1035913683047710748) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292645) (lf 116561923440704) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916691) (lf 7674512142180183867400) (lf 14295916691) (lf 14295916691)) (node (lf 3227913) (lf 1071953479075741728) (lf 3227913) (lf 3227913))) (node (node (lf 46732801187861) (lf 100067101376566) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091735) (lf 15302557780) (lf 105015777091735) (lf 105015777091735)) (node (lf 1826911) (lf 1044909887320686600) (lf 1826911) (lf 1826911)) (node (lf 3277119) (lf 936842186887659562) (lf 3277119) (lf 3277119))) (node (node (lf 1286173) (lf 119852807749684) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 1130531059751780372) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 936825694213242892) (lf 15638257831) (lf 15638257831)) (node (lf 3408249) (lf 1044946171204403274) (lf 3408249) (lf 3408249)))) (node (node (node (lf 872488965) (lf 116553870213131) (lf 872488965) (lf 872488965)) (node (lf 12013887651) (lf 900822184887844922) (lf 12013887651) (lf 12013887651)) (node (lf 936861435992506508) (lf 134706147754094) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023607) (lf 936831191771381782) (lf 2023607) (lf 2023607))) (node (node (lf 1302673) (lf 918836589034422300) (lf 1302673) (lf 1302673)) (node (lf 3154468903) (lf 1117012562409111616) (lf 3154468903) (lf 3154468903)) (node (lf 1098999269653364884) (lf 792721504474497032) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3227925) (lf 8781397866791225835556) (lf 3227925) (lf 3227925))) (node (node (lf 1252030385236402182) (lf 136350985551936) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 34638576050203) (lf 136354475212896) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690018385) (lf 8191020978444014092300) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195211) (lf 1044946176036372554) (lf 3195211) (lf 3195211))) (node (node (lf 121506572230797) (lf 136353133035572) (lf 121506572230797) (lf 121506572230797)) (node (lf 125907840344261) (lf 1130493676758532122) (lf 125907840344261) (lf 125907840344261)) (node (lf 860233) (lf 6272613642368306118676) (lf 860233) (lf 860233)) (lf 9328656391))) (node (node (node (lf 13221601413) (lf 136353133191288) (lf 13221601413) (lf 13221601413)) (node (lf 6912598055) (lf 981896881435787322) (lf 6912598055) (lf 6912598055)) (node (lf 14966972619) (lf 1103509464806129726) (lf 14966972619) (lf 14966972619)) (node (lf 2056379) (lf 747682206444732442) (lf 2056379) (lf 2056379))) (node (node (lf 5436088337) (lf 7822320292945868685340) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959783715651750) (lf 8486457146985404858440) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1549304248956297300) (lf 7674593206973476683784) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 3522845) (lf 1044925280483475492) (lf 3522845) (lf 3522845))) (node (node (lf 12416360585) (lf 14631141466) (lf 12416360585) (lf 12416360585)) (node (lf 12684992669) (lf 1130507969201946632) (lf 12684992669) (lf 12684992669)) (node (lf 1013431976714698912) (lf 8559982881516640485388) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3277145) (lf 1044942878038360132) (lf 3277145) (lf 3277145))) (node (node (lf 2080595991) (lf 15435874356) (lf 2080595991) (lf 2080595991)) (node (lf 1695945) (lf 138001058627616) (lf 1695945) (lf 1695945)) (node (lf 7449927727) (lf 855785094202769428) (lf 7449927727) (lf 7449927727)) (lf 10470121500))) (node (node (node (lf 106507) (lf 16643981319) (lf 106507) (lf 106507)) (node (lf 162734700544036) (lf 8486511182484352008250) (lf 162734700544036) (lf 162734700544036)) (node (lf 123709085556881) (lf 5460866824533992112136) (lf 123709085556881) (lf 123709085556881)) (node (lf 17249018081) (lf 909811793030365210) (lf 17249018081) (lf 17249018081))) (node (node (lf 1812127763) (lf 8265123215508996046876) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 125359359623264) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956933029675210) (lf 7674701293364533772296) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3375413) (lf 1071957877524906022) (lf 3375413) (lf 3375413))) (node (node (lf 85232590831888008332066826) (lf 125356539822132) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015844192414) (lf 1130496974353940492) (lf 105015844192414) (lf 105015844192414)) (node (lf 125909316706469) (lf 747674509863337996) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490145) (lf 8191291221909447508030) (lf 3490145) (lf 3490145))) (node (node (lf 8191210140627843104918) (lf 125356539904054) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14027399365) (lf 1130514568150859812) (lf 14027399365) (lf 14027399365)) (node (lf 679987) (lf 8560226080294565445652) (lf 679987) (lf 679987)) (lf 123151745187847)))) (node (node (node (node (lf 1138821) (lf 900822189384204346) (lf 1138821) (lf 1138821)) (node (lf 1335331) (lf 8265123229802647207990) (lf 1335331) (lf 1335331)) (node (lf 927853687049044106) (lf 1130525563669954602) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007253) (lf 1044931880640380950) (lf 2007253) (lf 2007253))) (node (node (lf 6346382602072256233604) (lf 819740898383806492) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 1671232) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569923) (lf 675614716802023432) (lf 14698569923) (lf 14698569923)) (node (lf 3195149) (lf 7231979448788838760480) (lf 3195149) (lf 3195149))) (node (node (lf 10537312403) (lf 1008906383632629814) (lf 10537312403) (lf 10537312403)) (node (lf 100617327796375) (lf 1026943874973302874) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510338127) (lf 5682263784414951669772) (lf 6510338127) (lf 6510338127)) (node (lf 3408193) (lf 114361558761552) (lf 3408193) (lf 3408193))) (node (node (lf 18143888187405) (lf 524340) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 1130493676490096662) (lf 1613893) (lf 1613893)) (node (lf 16577847527) (lf 8781695091172493295628) (lf 16577847527) (lf 16577847527)) (node (lf 3506553) (lf 8560289163674697580624) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1409392645) (lf 123151745286155) (lf 1409392645) (lf 1409392645)) (node (lf 3557072931) (lf 1008908577555349562) (lf 3557072931) (lf 3557072931)) (node (lf 1695823) (lf 134703329247300) (lf 1695823) (lf 1695823)) (node (lf 206716307161192) (lf 8560289131788860375062) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1433739) (lf 1026922980091314204) (lf 1433739) (lf 1433739)) (node (lf 7449468967) (lf 1117015860944044096) (lf 7449468967) (lf 7449468967)) (node (lf 1827027) (lf 720650713075810312) (lf 1827027) (lf 1827027)) (node (lf 3227927) (lf 96768029818916) (lf 3227927) (lf 3227927))) (node (node (lf 1302679) (lf 1035937877001551944) (lf 1302679) (lf 1302679)) (node (lf 1414162721943142426) (lf 136354877866086) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1585320401457315920) (lf 6124994649384040972300) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211601) (lf 1044949474571255888) (lf 3211601) (lf 3211601))) (node (node (lf 121506572181645) (lf 1117009263874179124) (lf 121506572181645) (lf 121506572181645)) (node (lf 125907571875973) (lf 138001058578458) (lf 125907571875973) (lf 125907571875973)) (node (lf 136904835915977) (lf 720657310145576980) (lf 136904835915977) (lf 136904835915977)) (lf 85771235524636))) (node (node (node (lf 7231862348606289805445) (lf 1008926169741606923) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127005338427555) (lf 1117004870257147962) (lf 127005338427555) (lf 127005338427555)) (node (lf 16040845519) (lf 1103509465208782916) (lf 16040845519) (lf 16040845519)) (node (lf 2105589) (lf 1071953478673088538) (lf 2105589) (lf 2105589))) (node (node (lf 11879456909) (lf 9150485866255372320796) (lf 11879456909) (lf 11879456909)) (node (lf 11879694480) (lf 8486511190180933402696) (lf 11879694480) (lf 11879694480)) (node (lf 52232909840411) (lf 882802293115224072) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277089) (lf 101166882275366) (lf 3277089) (lf 3277089))) (node (node (lf 101165808402580) (lf 15033794656) (lf 101165808402580) (lf 101165808402580)) (node (lf 4362592315) (lf 1130525561388253192) (lf 4362592315) (lf 4362592315)) (node (lf 1153045214430625952) (lf 828750301761896460) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3391835) (lf 1044949475108126800) (lf 3391835) (lf 3391835))) (node (node (lf 6375596055) (lf 918836590779252790) (lf 6375596055) (lf 6375596055)) (node (lf 126457663258818) (lf 1130514567882424352) (lf 126457663258818) (lf 126457663258818)) (node (lf 16040706222) (lf 7231979442191768993812) (lf 16040706222) (lf 16040706222)) (lf 11543248907))) (node (node (node (lf 1155211) (lf 1008900885000749084) (lf 1155211) (lf 1155211)) (node (lf 10994520702000933650442) (lf 15302344762) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 941365585509941392) (lf 6051162634893771505672) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3195139) (lf 1044919782925336602) (lf 3195139) (lf 3195139))) (node (node (lf 14161191059) (lf 1026943870812553244) (lf 14161191059) (lf 14161191059)) (node (lf 169328347856916) (lf 15436709990) (lf 169328347856916) (lf 169328347856916)) (node (lf 9224371956382669815962) (lf 7453367386077380771848) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3506485) (lf 936839987864404006) (lf 3506485) (lf 3506485))) (node (node (lf 102815008792731) (lf 102258876825652) (lf 102815008792731) (lf 102815008792731)) (node (lf 21475369022) (lf 1130517865075179532) (lf 21475369022) (lf 21475369022)) (node (lf 9003056068993060733092) (lf 882802293383659532) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3424615) (lf 8560289153779092930622) (lf 3424615) (lf 3424615))) (node (node (lf 35736342732817) (lf 8265042165009354391606) (lf 35736342732817) (lf 35736342732817)) (node (lf 14027399305) (lf 1130496976098770982) (lf 14027399305) (lf 14027399305)) (node (lf 2007267) (lf 8560289130689348747284) (lf 2007267) (lf 2007267)) (lf 425995)))) (node (node (node (node (lf 1204363) (lf 125356808953914) (lf 1204363) (lf 1204363)) (node (lf 6644129827) (lf 1026943872557383734) (lf 6644129827) (lf 6644129827)) (node (lf 114912724082829) (lf 138001461411902) (lf 114912724082829) (lf 114912724082829)) (node (lf 974951) (lf 7231979443291280621590) (lf 974951) (lf 974951))) (node (node (lf 139275) (lf 8043600157037493141532) (lf 139275) (lf 139275)) (node (lf 103915728511117) (lf 125358553333824) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933972254741) (lf 828747002958528520) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162383) (lf 8560145022098342395936) (lf 3162383) (lf 3162383))) (node (node (lf 14295474325) (lf 981886984891613242) (lf 14295474325) (lf 14295474325)) (node (lf 9076653869361651925158) (lf 15302606938) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101321435) (lf 6272559594774731063308) (lf 15101321435) (lf 15101321435)) (node (lf 3522881) (lf 130854233178222) (lf 3522881) (lf 3522881))) (node (node (lf 1279038238836817932) (lf 1008916274136809524) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11953868501719538221060) (lf 138001058545686) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9076870068535266394278) (lf 675621313871790100) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3416479))) (node (node (node (lf 4630683653) (lf 136348770959424) (lf 4630683653) (lf 4630683653)) (node (lf 94569074278532) (lf 1116994970222854202) (lf 94569074278532) (lf 94569074278532)) (node (lf 6375989323) (lf 134705074077790) (lf 6375989323) (lf 6375989323)) (node (lf 141303956299961) (lf 828750302701420570) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1695919) (lf 112160655540252) (lf 1695919) (lf 1695919)) (node (lf 12819243183) (lf 15435874368) (lf 12819243183) (lf 12819243183)) (node (lf 16577716375) (lf 828752500516749320) (lf 16577716375) (lf 16577716375)) (node (lf 3162395) (lf 101166076330020) (lf 3162395) (lf 3162395))) (node (node (lf 10805764245) (lf 126457528811622) (lf 10805764245) (lf 10805764245)) (node (lf 102816351084699) (lf 1130491476527284232) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025212113) (lf 8559964867118130970636) (lf 123710025212113) (lf 123710025212113)) (node (lf 3375445) (lf 130853695766616) (lf 3375445) (lf 3375445))) (node (node (lf 8117414157133615939724) (lf 1117012562409111604) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125908377182341) (lf 137999044771866) (lf 125908377182341) (lf 125908377182341)) (node (lf 136355080093896) (lf 792724803814735892) (lf 136355080093896) (lf 136355080093896)) (lf 85766202163211))) (node (node (node (lf 1122313) (lf 1117012563684425818) (lf 1122313) (lf 1122313)) (node (lf 126455515504802) (lf 8486457139288823463994) (lf 126455515504802) (lf 126455515504802)) (node (lf 6510223433) (lf 1130525566220091472) (lf 6510223433) (lf 6510223433)) (node (lf 2007229) (lf 1044936278955327514) (lf 2007229) (lf 2007229))) (node (node (lf 14026940553) (lf 1035940074951065628) (lf 14026940553) (lf 14026940553)) (node (lf 3959857203) (lf 126457259802696) (lf 3959857203) (lf 3959857203)) (node (lf 1558295504352788506) (lf 1071953477465128968) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260711) (lf 1044931881714122790) (lf 3260711) (lf 3260711))) (node (node (lf 1269787) (lf 16644407416) (lf 1269787) (lf 1269787)) (node (lf 34638576148527) (lf 1103463281961631756) (lf 34638576148527) (lf 34638576148527)) (node (lf 15504023779) (lf 8781370831999322030092) (lf 15504023779) (lf 15504023779)) (node (lf 3162463) (lf 1044957171689521246) (lf 3162463) (lf 3162463))) (node (node (lf 12819112095) (lf 1026922981836144694) (lf 12819112095) (lf 12819112095)) (node (lf 44535120437257) (lf 1130534359092019232) (lf 44535120437257) (lf 44535120437257)) (node (lf 909393) (lf 8191210134026410508308) (lf 909393) (lf 909393)) (lf 1409035))) (node (node (node (lf 1155085) (lf 837755296490618908) (lf 1155085) (lf 1155085)) (node (lf 96218878664867) (lf 112163608395840) (lf 96218878664867) (lf 96218878664867)) (node (lf 1728595) (lf 7674476113383164837896) (lf 1728595) (lf 1728595)) (node (lf 3318163) (lf 7010510433512864399392) (lf 3318163) (lf 3318163))) (node (node (lf 14161240211) (lf 1035953269090598940) (lf 14161240211) (lf 14161240211)) (node (lf 34638307581975) (lf 8486484175180238897236) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853149) (lf 8560172030501967134728) (lf 14832853149) (lf 14832853149)) (node (lf 3424567) (lf 1044926379995103270) (lf 3424567) (lf 3424567))) (node (node (lf 102815008776339) (lf 981886979388424244) (lf 102815008776339) (lf 102815008776339)) (node (lf 1597507) (lf 1130488178797658132) (lf 1597507) (lf 1597507)) (node (lf 61029942616103) (lf 101164465717260) (lf 61029942616103) (lf 61029942616103)) (node (lf 3408241) (lf 8191291225207982391364) (lf 3408241) (lf 3408241))) (node (node (lf 10625612834976808796176) (lf 981896881167351862) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 128106595131529) (lf 138001058676774) (lf 128106595131529) (lf 128106595131529)) (node (lf 2023651) (lf 693636811892932630) (lf 2023651) (lf 2023651)) (lf 100064886784054))))))
set_option maxRecDepth 524288 in
private def p32608 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x447e2cf911d88aa175a88dc35913c5446616f82f4a22f311c2208c52a22b07941ba4fe183c63f82889c0790c9a193c07981a90315444617183610665443e22585d68d5b1ab43ce868c9f8f3f1c59e510d88ae175a885c44b0181442621f90eaa1ab034c86a5107859a175a882c0f32105440e110823e97032e048818b6103222d92881c19703262dfa5c0cb81175a06545b451018c9e0ca41b650ff817a175a874c2df21d1437e86f8b91038e2e4a87ec12901de03ac5bf45cd80ba1a9436f80ab0b9a094a87dc0ab21361b9a372c79b0dc943e63269007182543de0178082a1eb1e2c36e50f38daa1a3e3c5868ea1e319348038b52a193193c036807100e62ec45fb81e5219143be02d812aa1db193422090eba00e300a098c05b0261439607480ef21c943a617a90310665439e3d18702a1cb420c5d850e38b8a2afa870d04b0c6d437e0e481cf17591a5e3ce8696a1bb12f462f50db809a025a86cc79d0dcd435e34f879b0d29435603b8043012d434e3278a7aa1a319543298145028206f2867c6550ca6010c02281c09fdf11147f750cd8d4602aa7f7c0770c9a3fba865c64f00e201cc5da8c0d219341841628025051942c632790b08493071c0e48bb504922e72863c64d088243168038c209fc301e41244875808e3f82399c73310ea307285cc07d088a030243ad0a505921954329864f0c9a0c34846837504ba02d405e81ed03ca00a40df841b179a2ed45b88c291842064c26b88748e670b243998221217119e633c80aaa1871e2c35b46798d6e1e2c351413181561a8c33c86b7026143060388073176542fe026823ea17b2ed40e78b9ca1771e6c35947338e660b2485cc25d061a3072844c05b211141de05590770d1542de164830d04b91cce32a82c900ee42d41518c430c9a006c01490b9015e02f40e281ed012e106c0c78c0d004a420c03990b7176a30a461080ef0886135c205873302dd1b163bd86c4a1730b2485450b78592193c85b8375061a0c645cf50b783d22e7285ac64f04520a32859c64f061a0db2858c2fd06d942be0e78128a15b0b2419150ab834a424233ac6750d6604aa854c64f06e1429e3ce86c0a14b195432782a7055601ec162909ea147193c832c0af20c94286155909f84460a3284ec6c121371e74350509983be425e3279095857e0dc2399c6c50ef61cca849c6d104014246327864d211f01e40c4508d8c9e422e0ef8370a11303bc843c0ab0d46421633c86b70255420e0f29060a1031ae43bd86dea0ff1acc3cd868aa0fb1b4c83cc79d0d593fbe20f84188dc301f47f7467f8cfe1b82124c64f0c9a41e2120c2410036092283dc07920f303e40c650778f361a7a83ac64d087e416e8038c5c9887416c621864f06ea07b40f490738c0e152a838c64f20df02bc836c0b106e941ae164906984420972833c2c90f03088412f46838d061e02832c0b106e1418e7d38634a0bb0074014823e9f7f01247df4c4398864172830c64f0c9a417e03c818ca0bb193c30385fd098607b41b8905b857e30c27d4c6191f514166229854c98870c3c621436f8c9e0db61b780bb06d9405e265845f0b56405a380c617075a141c25646878d0e1c02818d0310e05415e30b8646a0ab08ac11686108d0b1a143cb505382720c8a828c08b08691e860b4819a8d131e3434487a1209f1864335504d88be14da825c78f20931e7c37846818f221a04823c71906ed41162f3866aa0871dbc342871d06f141067fa802aa07f1a2438a503d8c4219aa81dc6890e2a0de281cc379060640de38a86fb8f461bea81ac6170912142408f84ae8de71bcc1bc86810e3140ce3d090318f461bba817c2dd04a20c023c4c7890be11d0e3c987428eab1d543d186c6a05b1d6c3b88708a0571e8c3aa50298d021bfc18150278c9e0d0c1a282ed050d40868108610a04b1b2c811c7930de5408601280270ad1407e285808b042206fa80ec2c3050d406e240848707360054391879b0ce540663d087a30ef9405e31a90158a6e11f63c887930ed911ce23980b308f9404e30a8572a02318841ac8300a01f006401383c2a01b08941119004a0170d0c802807b04460b141435009871a3f2a803c07d089a0e3420d464b8cde192a1a3c64f06960d1a802c64f068d400e05780b30a55400631386489fff18ac1eb4ffd8ef61ae27fdc44d1ff30f5c2c6c5870b1a18427fbc0b900553fd611282270c213fce315844d07ad3fc603e8b571fdf113c20d4fed8c4e19127f5c45701813fa628184309fcf17fc30584c29fcb1894324475f8f361d7a7f1c503086924be497834b147d3f86200806a9fbf184c3254fdd8a8a3f6e224847a9fb30b5c7ebc0bb04293f562e085bd0c4a191c32886109fa703740354fd187fe01aa7e7c0e105ad3f3616085d89f9701f422684148a9717f426145498ca2194c2ab45438a961524331453f8a8614fc3314fc9889211ec057852a9f8f2d4c26b8b569f8b130c3158fc29f6f01f41c38fb69f87111c1f78fc1870a0f5a7dac4471f693efe06f8fbd87fa01aa7ddc1e10a8a11242954fb9888e0fdc1eb4fb7883a111420a4fb587ee11ea7d9c50b069e198a7d8c50b0cc53ebe28186629f5b03dc07f81bc9f5711a423880c09f5318dc3348fa78f1a3e963d187a09f4703fc0c34fa18c3a18e2247c48d091e00aa7cfc2e306aa0cc27cec45f15e5) (ReplayFast.packedGroup 6 0x301c0f68327223630028c1c2b1183d46062cd85daa2ff44b45fd517d8bae302a8bdc059006a0f9403151098c9a44228bcc2b9183145de2219074a2eb1934327835713b545ce02c812ea2e3199460c516f97960a2c5e3514d815e02ec06580c5178e45345b4516d82be054a8b5c0af01760b5a8b4cc1f05fe2e725b2c0c3018a2d9414e82d8a13f03bc0e78073065e0bfc0b682d12137430c3614be7a23628f23b3c0150156426c33b46ed8ece1bb2388c64f17ce303403d909e8d4f08743538365065e19948828bc28d4f1c34388878b0ece1b743538253015615f42218fcd20e945968b28bc28517088c1455167817e11ea8b2c32f18311c9e3c58726a2c7088c153515f855a450606b82d6a25b01dc32782930511444e21b90ed1816441616085d6a1af435c0555103844608fa855c79d21531a84055509d865e02ac84e816ca0c330341978c1ea07f01ec8a94b83a2aa0df2145c64f00f60a3c1454791844242da382c051220515ce02c80c50102018c179c68f0d310b46077812884930cbc13b418d83ca42520c4c07304ed054e30485fd0a962dfc7f082d10e0a1e440a9832703ca45040c4826b17f5054e2a582f316fe0b4438291050f22054c02f8249031a09142fa86050ae63f8403c864f04962e0c2d8815501e600ac1d28a49151640fc4d14b83a19609be13786e3a28e1e52124cb7f0a960bcc168879102a63f8430485fd0b42432c3ca87830dc606240f28b83064d06265bf87050a96017c168879102a63f8403c80590caa194c32686090bfa193c0c49061228203cc0e1829721560c9c1a990a91f520ab45fd8bcd181a087412450ab85a2152c5bf82f30f22054c86587950f061b8c5c1c24b04dd1e467f080790caa18242fe81db215644b43c8470585a22dfc03c870503b64184855802517051c165bf8fe105a201e42a5805f0caa18242fe8705064e454c154911302a91c1632a81e521520b1415f82a285a30bcc5bf854b22be1c1416881e521520afc5f342d19fc218242fe832717ce01e432a86530c9a193c15e82d1015e035c0c49161a0c203cc0e1470596fe3f84179915f00f2152c32686090bfa193c0ed8189041a4584193870517cd458684c8be6a2bf2dfc2a5818d047e44167f086090bfa00941109083064d063603c86550ca61934327801900a201340c5818d03b6070a3c8c32722a645641534705857a0b42179c70504da193c86587910f261c6488282f3130a265c89cc35706ed44165bf8079046a076c8559061004a2e0c327910512151c1611a8b7f00f2193c0a981f103b6418485580250e0a2e0c882c923207e24b25c1c6550c9e0aac15482bb05191c165bf8fe10c9e261489c899706fa0d5c38b871f0f3e1c8438287ad06661bc62f4866a82a72dfc2a5805f0de2054c19489d08de3152c5bf805f02a60ca43278ac1207e29f2179c26d046a152c5bf8fe100f2195430485fd0c9e432c378879105be0bcc3c98a3d12461c641bb8353064e454c8af82a922262e0a378c26d16fe017c865878f0f3e1bc47f0910505ed454e3279152a2bf195413a82a30552035c8ab5105820605520a9cfe10c1217f40a99105064145763d2915b8f3e1c1289ec059019607240ff812921861b52891c2c906e12efe05782d696ff2dfc5da4bbd8e7a1c4c34e4b7f96fe2ede2fe864f0c0e0afc1b881e922792dfe5db8b7f0a9618242fe8bb9177a455c18f814322452ef65df86530ca2193c07280e1177a2eb42ab853514e20d5c55a50fd975e42d606b914c976f2edc85a814721fa448c5da915981c2455e15e82d6a1fb42645da50b5976e152c5d690b50396437c1878bb8a16b2ed432a8653020606f45db854b22ae2e0486d8baf00ee0bf48ad8bb922ba0c4415e8b91216a016c87e8bb321821ae4158821b0ef645628aecbb71762448c13381491679456e5da86550ca6040c0de8bb70a96455c5c090db175e035c17e830d061e0afc5d88b9105a2017410c90fd05261ae45d990c10ef60abc8acc6eb04f1455e3278891119622e481fc2df06ae40fa86dc07701ae0a7486d5155a2661c628a9c22905860a328a8c4530a55453e7f090728cfb1bb400a87670cf9453614e82d4a2970af412e514983fe421684286d4a28f1e0c37151458032010c0e1818a8a97152c89ad11b224d44be32985f50c0e12ba887c2c1221d1a1634287449f7b0af4834454ba26a0dbc8978bb90c9a193c4128127228a2e242a5818d0032062432a86530bea19443038c4b095e298424f8c45228e29c410781c302aa155c0698fbca28f17d42fe86510c9e131c2628a7d14920fc4322454b824e181c2a551458c0e03cc830854b83ce152a89ec1ed098544d689a913d13e5432e30c86368493432c1248c0d218e2d2413c80cb21f5450e2ab852aa28301e4326864f031a062432a8653004a0064079823f053a070a89fc7a50eaf1e7c3ab513da27e44f437e513f85c618841818127227240f43d2913d8f3e1c14888513b87ea11da89ad13505c640fa89cc5fd0c0e44de28784c2a26b25cc81dc2df207d1c0e81d8702a2671e4c3c851318d4e02aa897cbb91fc22e82896d09921491d063cf8740a2570b7c17b512985be0cca890c28d1821446e32791212235449e3279125a24228f2891cbb1177218242fe864f17220c9c17f89e322430d841ab89f2a07f0ccc1bb903f0e05)) (q (ReplayFast.packedGroup 6 0x2dc25e3d11d0582135c32690c484fb1954327807b05120a34060822304f919f61668c1e86cb0b341b8427d81b20aaa0e2c2c70bad02060408152814b03bc5c84081810207840ee9072810307140658081014a42cc5e740a5838a032c0628b69019a2f647f78bd7010240fc5e5864f17a20294197838117aa109c52a40a5838a032c0628b69019a2f647f78081207e2f2c5e680a522da43045e88365065e2f6c0f58b9301de09f45e38221053a42fa13ec0590066086c33e827ca10b001c031507597422e8c82dc7fd08192fd66089171182d09ee197827a97e331ac26b8bae97df2ea42208ba297c740fc8c08be097132e2415882b32302314a5c4d03f182246045c44be1a1f2110460c4b9797122e5a5d7c64d20b52eb63268c4d200e135c6234b9798220acc6294b9180b204aa0e2d16b03892e26158917896cb1a3c39c41c5810202f405d81c5183e460439941c5817a02ec0e290c70bae30c20e2c081207e3034158916d176a0cbc86081c500b202ac350879d0dce09ea3fec2b1065e004c13e47118cca305a36ec69f0155020605e80bb0bae02022e6c589185907be1978a64810307bc0f4808103ff07fc15b82b9180107fe60582b518a502062e681ef03d2020405d80b50c9e07fc6058c5318d61b7460c828d0446099c5fa46dda2da2f0c03881c500b241d405586a10f3a1b9c33ac32f04ef087413b41ff8b9a07bc0f4808122da19340ff8c07189a2f0433a8c17065e1b74387c4410e1b401c62d46dd8cea305c10e916d178201c40e2805901561a843ce86e704f919d605d80b50c9e0a34111826717e107fe0f781e90dba19d40ff80bb04ce1c4233ac6dd22da19d45da46dd82a607bc0ee81e90dba19945e846dd888617340e2805900e202ac33a869f0f361a540f781e90cca01c405d8c11225a444c5b946a78cca304233ac4430b9a071402c807101561a843ce86e703de07a4038866518022fbc13c43658c9a193c1b28bd08b9b07bc0ee81e9010245b405d864d0c9e032c06280cd175a2f445ed8bcd16d22f648968fef17960d965eb832f09ae29a20f7d073010302040f58b99173a2e248b68b9103da2e841338b9705162e6c19781ef00e20ad40f08b930196071402c8ba90c9a09f4373879d200e1a845d18441015507be05d80b50c9e085c10e828d17350206040867503de421409386090bfa0d4c19382ff056a45b40e280bd00b2099c1b28be3176a2ebc1458b650ffa1a9c5d9436584ce0bfc15a81c5017a02ec02c807117c22f348a6916f043a0cbc1b2870d0e1e1e2c3bd86dd0b9a094c87e8bde97c30bfc0f090c917c22db40b48513112e08244f64be18c9a193c5f089da83df07bc842c081015e02ec84f908d2109427e05780bb05ae307a3c3c79f0f0e17c20f7c6750102049c30485fd06a60c9c0f7909f219302bc05d82d71851427e0f080af0176421616b8bcc97c72f040f08bac83df0bfc1a9812722da143c0f7917506ae2f863278513041627725d8c35922e919d605d80bd0cea45f25b6c64d0c9e27ac1b08a348ceb02045e481e1180e02ec84681ff8cca3002040c1ff21622f8404081ff0cea07b4603910921ca43248b68bb10196071405e80bb00b20b4489e86b903261dec5b686a5225a02ac5fb82b322f92f860ff867517f51b7e077812a8ceb42c436f41ff83fe19d436f41ff8cea45b404081c5017601645d88c0105a207fc35b8b6d0f161c348bf8bf705620cbc1b24675824e18242fe8327010219d48938c00971302f405d85d683ff45b45d880710102032c0e2819303fe1b5c3bd869b21ed19d68b680cb038a016417f8bb901de19d40c791488ceb0bfc09386748103049c327808105fa0db45f082ff17c619d65c48675005e00cc5b98bed21b645a233ad16d177203bc06581c500b2018c33a868a97df02ec05a864f042e08748904b8987b22fbc6248b89188a0f8c6254bef87d2312a5c4d16d177203bc03880cb038a02f4057805902561acc3cd86950da22e24100852d08ea109c87b8b72971302bc05a819103262e245b9804b084e02625f1d16d0c9e0bf41b682ff177203bc06581c500b2063c5f1908504012f8e32a865303e245b40df864f05fa0db417f8bb901de071402c812b0d661e6c3458be318960f6429680bd015e14d462483e308ea109c6224be38caa194c0f8916d037e063c32782fd06da0bfc5dc812703de143c065805900c600cc5f1916897c3193c04082fd06da0d646004081819645b40e2805917de1b7c5d8807105a21acc35c879b0ef61a54352909f0156461c5f0803317f6457c0408b6ca30f45b45d8807101962fec86d8b6d222700bc040509fa2262fea36fd16d015e02ec36f82d717691b7e0e280cb00b201c416886b90ef61a9436f916b04ce427a87ec57d0bb502060c98080a1d730641458bf4a13f071405e80bb0e22087415780ab04a6431c2be85db18612fbe0f8916d0caa194c0df90eb21fa01c432a865303e245b40df8059038a43f416882670d6e1e2c36180ef031e02ec5f7816f02da135c5f18711185209d40f6906097c702ec89690b517e22f8c0f6909f17d943f68b680bb04ce43f25f7c1f117dd43f687e8bb497df1954329916d037e02ec133918517de42d461051858c9a401a875d16d031e049c0e280590c9a2ec403880ef05a21adc3c586c302de43ac30485fd09ae) (ReplayFast.packedGroup 6 0x4ac875905b175d1b060098455088e317c3328c62881b0cbc53440138d821034009807100b2114c88281ff22911ff63ce872e881b1034360c437087a10e48828bae881b07440098459025601c404080590ca61934328840d0a5644140ff80ab0d421a8c3ce878b0dce1cbc35b8ba91732401c25e8bc720ea155c86280e10cfb01ec15d80c0883301f420c440d88a6004e22c812b00e2016432680130cfa10346268c0103a6401c623910503fe02ac350879d0d821cbc5f684068cfb193421d84390e191036009910503fe1934803807103a2016405586a10f3a1cbc095867d07d21ff42068c688ffb01c40e8805901561a843ce86c1025600440b9832f18ca43aa33ec6a10f3a1b0434f879b0d160744095807100b219f43fe832f02e6000c03147fd8c9a401c350879d0e5e04ac038840d21d5004e095807100b2193421b87fd189a074c8038455188e07fc055869f0d421e6c3ce86950dce1cbc20380070026301413c8c10980b425c0428b7297db19348038c47025601c4329837f00220e040b78c4504d6099c0c78c5117da0fc42b8805521b610c41e247fd80b2115421b807103a207fc05587fd180a0fa4632c66518c91ff6350879d0dce01c487587fd2109301633e8c04a10b1a843ce872f086e04ac0388407175d301632690070d421e74397812b0c9e3014875832f079e290a602c437025601c4206c665081a316a33ec69f0f361a2c02c908483df116432886530aa604ac326864f18d62f7c875853303dd09ee5b99097182104ae040864f04f604ac33e80cb019a449c84a8c028cfb09ec33e8c0521620b248868732a16344b4602c67d216209ec040812b00be193c15e90dd180a42cc1ba831902b53016602867d057a175c040864d04f614ac13b812b222e44f233ed0b10c9a09ec0af867d229a2da46128fbb097a437c863915ea2d31b44102515f80e2016405586a30f161adc0528b9ca29b19d433e85c3025619348b690bfa00e445a33ecc05025619f462950b1980a04ac85890f7217e301413d864d010214ac85884590ca6194415e915f0256301485890f718a610f489ecb89229942c622c827b01023014095913d18a610f48b6916916d212f4038815f217a2e7407790b1026145b60ff914ca2d3193429586530ca2457e84c8556a29b09ec095807100b2452625e8ba101de073c843513d980a19f6882867ca25b04ac60f51278c9a449a33ec12b0cf9449e6248fbb17a119f633e85d6a243057c32781c721be2f4418c8374a23b035c60550dd8c9a3eec84c8c48a1a7193420dc07d0835317639a8462980b114c13d4bc98b8a434a5b4c2b717f504ae13d80810c9a18242fe864f06a604ac06180cb018a03346018be1065e2da403b8453181630147dd8bc9097a0c9c62e8b92980b0d4c28786090bfa193c86e8ba52242301262ec2ff13c5302e15e80c096d319345bb8fbb16d1300e3268bcd1f7630925f0c64d17ae3eec5e5909716d12f5e5bb909718292e8e60c909716f92dd6373872f181504ae326900702551b7e1ef846284ef01f4326841b070e106415e909f0182035c7f1412b97c20cbc0e8827b00e2020402c864d0dbe10dc88e84bd174603bc09586b90d6e1dec3c586eb0d8605b413b90f718ba10f462c8fbb17ae064c5ba8c2100ee0af487c4277856209dc601511d84f62f8436f864d010210dc295832f0c9e110421c8a55104a447487b8c6308de030415e8c30a2430bfc19389e2a23b0d4c884c6090bfa193c25e832717cd1b7e5f082b103a209ec038805901561a84351879d0f161b9c39786b7181612f436f8ba29753016436f8ba8a1fb0af42eb45cd8b9a17425d2d0dd1749173613585cc975312f45d44bc783a201c45e350e5816602fc16a4c0b80e21ff42044be18c9a401c13d808121ca302c884844117c201ec87e8c20a213302c15c81d104f601c402c80ab0d461e2c35b9109207e446e25e86df17354426605827b218a442413d81d1057201c402c80ab0d461e2c35b911b1733016425e86df1731446e15c805901561a8c3c586b706a6444e25e805922d204bc5ce510980f609ec04090fd857643e6329864d0ca2114c29580c101ca03842ab50c5857201c40e88bf7097a4312605c27b21ca0d4c32686090bfa193c60c8c5d00f6454c60590f9087212f4631832717523eec88d80ef05fe2f7c4f18169227943e660c807b22a6302c1a981ff03a201c425e8bc7175143ae60c807b22a6302c13390eaa1ef0b2c2eb50e588ae2f640e28c0ca1930ad45fd50c5978e2e6a5ecc45722092f1e07782ff026109ee8c28bc717b209ec06580c517b630a45bc9099189a425c60b832f22b2033462f8c6b0b8a18142fe864f14f601842cf83f51491425e15d912c84f72f6462d827b189a2f6461486758102425a13dcbc717b231ac220807100b2074415c80ab0d421e743738675207e09ec60b4675978e2f64635844100e2074402c82b901561a843ce86e7180e431433a8c16a18b2f645e38c6b088201c40e88059057202ac614869f0f361a545ec8071057644b48398b78a17f1ccc60f509f80fa111407280c097b319348038bd898a7310c6295073805e02125ecc4d717b241cc62382bf184141ce26b8bc717a92f665e384d717b231727f7c0b305ad2f66040864f0cca0dc46234bd58cca31725e3cbc7223a0b046144bcf818a))) (q (q (ReplayFast.packedGroup 6 0x194c3268651081a07fc5bf80610d4e2d3c06e8c3502a20c64360852b0aae0fdc0358045008e010c8678b81055221ea360c013169e19345d6870f07ee01ac0228043219e2e0447a431988a60c62353c6090bfa0c9c33ac32f0c9e2f9a2e6c89506b222aa030c1ff16fe103403080130c9a2d146088c1317ee2e6c60c80dd08821c445e385cd1f760fdc5e580c716de010c03545cd8c9a114c2958013168a03743298651182a155c0648b6f0086173421685db87e601aa2e6c04300ee0374107809883ff2dfc88782c10c1217f420683270ca6193432885cd08aa176c2c481ff21f214ac03b83d10862155c0f88675224e314462583e7108119d6327832f0ff60d6440a41ffa21e0b04329864d03fe03740608077086219d45d688468ceb193c197882483ff18242fe8327002619343278b4316762d3c7e381fe8b9b0b0430485fd064e004c5a28c1117ee2e6c06e82ff08aa2044060440d881a2dfc3538145081a17345bf84bd0d4e018432686c117a22eb438783f721a219d447a819316e51c3e6268bd10ca6193432885530e5e3122360c4bd16fe4304387881d0cca1b0240ec32f097a049c326864f0882208453484d716ea2f6c3ce86a10156031c0678b79174a0fdc33a470f865e12f4326864f17be2fc437383f721a219d4459819316f91b9e63586530ca2154c3878c628633111c37386510ca6154c21b8061063231346038bdb18be017406790ab16e90c6632684d706321c3c5e8872f8a662c6a387c64d0c9e0cbc3328a650a662f7a373cc4717aa316a353c0130c9a193c5a7832f14d212f47e345cd88aa4412206c40d0b9919d60218fd28b9b12f45fa440d80262d140a2910f182a0b040098b4501ba2ecc60986530c9a19445e5845517b203042a98c1709ae2e62030c06105620abc600406180c23042168c2c105ad054e8c18c0c8027004c0a9427d816609ee05f82d682570bfc09440818cca2f02030c2b517ed004e326812b0026032c066808104f62f34612827d0e662fec030826b0dce2b5213ec2cd211909ee33a808180260334065827d05a204ac009827b019a020420682bd0d661a9a13dc27b065e02040958013018a03342e680c3081a193c326881d088e302a206c40d180204ac00980c5019a1734326806104d62b541fa8c50881b09ec095864d0c9e1032386c7210e3e0df213dc013019a09f4065827b05a3300c168427b8026031413d8013018a032c0668be104fa2e8c0408c050256004c06280cd088e1736326864f184a31242068bd684fb004c06680c301021734225910504fa2f3c60f8077065e03041658bfb002604ac326864f00c209ac52186e787ea30b22e6c013019a03140618081184a2ddc1608077014b11540604013802602942e686a28d83193438646a3a18e30c213ecc25181a0b1c13e469f97622db213bc61921c107fe19782ff13b5029600985cd03fe1ccc052807102be016413b80ab03a642f425e8c2884ef1a843ce872f0c9a401c610812b00e2102a0ffc0130b9a04ac0388059183e30c40ff81d1057201ec8a980ab17f61a8c3c586b7222609da2e6c01308aa43dc2e68bfa85a3307c61882778cca30a20ffc64d0c9e418453440a583fe2da46214013825602043268013207e0af4052843705a22f8c2eb91770d3e314c220827701ca2174060469fa2ee04ac040864d0c9e1b9c197881d21f109de3268c5f18b209dc29542d1886e10f421c90f7175d029600982bd0102029416881d12242426486e86c085a3004c15e80810c9e0dc40528013057a40fc09580710102016418c85d7171202ac351878b0d6e1a9c5c982d10d3d1a9e62480e50e1e0302168c64d0c9e0b4234fc6a718310c6622983190d661994373431988aa111c63142d1865e207433280c101ca318a052c013057a020405281d1039e448484c81ef8d8212f45d040a583de004c04082bd0c9e0dd418c82fd21660d4c34f903f05a202925ccc53310b107be34f8013057a04ac038808100b22e2405586a30f161adc0f78b93189a1c3c87c4b93a07e04ac326864f0dce103402c911a8dcf1934327840d182d07be03880590d3e004c15e8b8901561a843ce872f0256193437381ef200e102c62341ef8d3e004c15e903f0256057c040864d0c9e07bc07080c1103a19948b241ef8a1e19940f746e78d3e43f400942d180e2016460782b301561a8c3c586b705a22e7a360c1d103a6313234fc0b322ae004e040864f212a004a052c5d718a5004e326869f002610dc88290be8027004c34f8c4900e201643608c4d224e11240e3910503fe02ac35184bd0f162e8435b80a48d83004c34f8c4901ca30040958071010201640e986c1220a07fc05586a10f3a1b9c38780c10576304410e82788e1f193442e46c180261a7c359c44718911a7e009812b0102193430485fd03a21a7c21b86c10a5644142969007097a0c9c5f78bb10d6643b417f8a1a8d6719346318ba91f761acc5ef879b22d11b0632686c122ee1c3c63546c1886e441234fc1d100e201643608453220a07fc05586a30f161adc5cc86c10026114c0e8807100b20204095910503fe02ac34f879b0da21934295852d0a1e18242fe8bc7174a3eec25e832717262ec410246c180261b0488281ff025619343278bed081a0204602c66518be305c072867c97db0744038805901561a843ce872f0dce) (ReplayFast.packedGroup 6 0x1dee0708fd88d3f072434f477983922e423bbc06f20e51dc63268ff080c70164031416d80e205b2042c06f0109021e037808684f301cc13c416f80e205ba0b9c07102e5102603a840882e301c40b8425380ba094a096c05b025904be02d812e8253016c094440780ea101a205c0750815020e03780828edf184c7f647698f261e223a6c7930eed1bfe3c986fe8d931e7c364472d8f161d32357c78b0d5d1b763cd86dc8ce71e6c33947218f361cb238fc7210e3d1c2e390870a8df31c8437c46cf8e421b3a3b2c7710edd1d6e3b8875a8e8b1dc43a246cd8ee21b32068c78301a11d4e3c187788be31e8c2f847138e261da23a7c7130ea51cf6389873c8e571c4c39547258ef61d9236bc77b0e9d1aa63bd86d68cef1e7433b467b8f3a1c922f8c7850be1034635480d0802b19ec00a46778cee0052339c67300292d76077805b215d10360e3840c96b7189c82b4b5780f64072325c6130c952d563098fe496a7037c7da4b4f81c63f7220ac07d0829027603b809c813701dc04d45758c2a15d220bc07d082d0a3603d828c850f01ec143428980f60a221a1c64f068519163098644895f185c25744f18c9a13c2279c64d09e513d632684f489df1934277409980ee026204bc077012d15ee30a857a8aef18542bb45798c2a15e225ac617096912c630b84b0895b185c25644b38c2e12ca324c6130c91191e30986468693193c1a443458c9e0d121a0c64f06812d3603c8fa2830f01e40c3418580f206120c5c079031513de32684f6815710140554b43802643c25a0c0471fa521d606f8874967b004c5ae4b3980262d5235fc01316a51ae60098b428d6f004c5a046a580262ce2351c0131679152e0098b5a881b01c4076819102d906ee3388662837306ec33081b8863302c42ec412b8dd21e2c35b81d100ba04aa0a9c52b092213d2055cbb700c102063cd86be80c301847f0808102be18242fe83210a95020620686a3081a307c2068c21081a0204030828b029e02ac0f3914e815710341458b4d03aa018405586550ca642440e180d300d6016c206903f02a6057c5c3854b05fa1a7c35c877b07ee1a9418c4b4d881a2d34030431980ea0c625a6cfe117391a7e0758128881b020434f840c968b4504154469f81020af45a4869e8e1f009c1e4469f81020184009869f0e1e2d7259fc0e505ad1c3e15e801300f219945ab81e721f11b9e0098b4c8ceb0aec16b40ab808a01e432a86530c9a193c8a2408180c23f8430485fd064e057c2a5406196fe018461a80610dce0202030c0ab010218242fe806102a20514190867480c30a2c040915900c1154e0ee80c0815701840408013207e2d140a88c0e810302ac60f80ab184202ac030828b0102037c2a9832f0e1e2cea410c22104891b0609981008aa740fc606408180c202ac3288655051640fc2a98c0d065e1c3c04086530c9a18242fe864f104201ac22983f30aae10b429584bd07a202d405d825f04c6088419082a3029e026c0de86c09043194c3268651015e02cc8a14081981a0204614470f8c9e011402190cf0d832e0445c455380c20b2c055903f21ee02e405e84570aa61c3a055c0ab00c2103600986a1169d02ae055801316a61a8403040ab80c240fc860840d01561a8606e91568157074481f8b970026193c5ae8b45167e1104197882116ea1e7435080ab0186031c59c8013207e2d1419782bd1792163c32785f50c0a0b5414e857514ed10362068061057a4432206c013081a2d3c06e86c095ab02ac352877b0eca1472206c061057a2b542068b4981ba0b5a56ac0610d3f115487b40618d3e01845da46e7802605445a7469f8d3e018460f46b3808e01aa34fc0610d3e3074351c01302a22d2234fc06118421a7c35981eb0c1217f419391348d3f018461080610dce1a7a095c0ef02551a7e32890c90026194c3268b4917f62f34351869f18522b5402180d308a614ac59d855695ab2dc40638bc7097a2e72521c07b0caa193c85082888dcf004c5b48a430dce2b545a94a4394860b1c87f46e78caa0184521807b058e193c144828d04460aac5b480d50182115c3734b6980c230840308a43058e43fc32a807b058e193c144828d04460aac009855308ae03040698b488aa7004c329864d0ca2193c5a48bcd1852034c26b80c10896154c6128533154e0d5c5324b3b87ee01aa34fc4d70d3d290e0308a4318412b560a88c388dcf004c3738b48948701843598c0d065e4422420c6a501551ace03086b305151a7e30485fd0d3d1ace30485fd1852135c34fc6b30d3e0524193470f8caa194c0df8c0d065e19343278bcd16e230a40c984d711651b9e61484d702a21ace30485fd063e1a7a18ccc25087202ac0678bcc8517004c5a441ff83ba130a030d16b00c1020626b86650dcd0186030807b05760c640ff8bb9178643e404041ff8632193c030807b05760a3400981ff169e314c06e80c110821acc2f08c5083ff01c418c806100f60aec84b828b03a21cbc38781fe9083037400d881d87f201aa0ffc01303fe2d4a397c0e50e23111c060470f80c201ec32782bb051a006c06e80c1079e01aa0ffc01316ba11045a1805d03fd1a9e0728449018110360098b5d0cca2d5a18cc06108aa0aec2eb41ff80262d0c5aa8b4116720ad401c80c903df435c042406180c22dfc0e881cf03dd018686080130caa)) (q (ReplayFast.packedGroup 6 0x3c243fd87e30f7205a43f19183003e050409f81430ff6005c01082f1024a12244004f0982861f8c3fd8127230a05a403c83611cb1327e23d8430900301f403080b9004601e47848801193e0f641f68ff91cbd4616081879f0f6d45c609f81430fc620248b887c6a307007c00b8617024945c68b88832a303144c26d480580fa01e4401c49109e91e7e1b0879e900301dc03c8e3f1a8e327c06382f3805e018c17987768fc71fec093807700f2460c3f188051002196432d8802900b02d405b836a8f3f187417182f70f3e0c0a401c1bf027e0702400cf09206a2004414918110062014263880ca30320c42638838905301dc03c8505041e06fa400cf09206a198440088031062131c26488391052083c2ab846b1055200e30e82e306aa45da400c661206a201426384c9101a2004107855708d6200a784c07b00f23974784832f1e8940e630e82e306aa40e23f1d1832302196c1a787e2a30701dc03c8147028606e23f1d17d0fc5460603b8079230604fc0a391810381460e03b8079037206fc0a191818cb2142c8be884ea2ff1a14251517d8c4e191a6a5c1970322352a8b7c07700f245ba3fdc7fb102945ee6d481971a9145e60c881931a4935760ca8d5c8ff71fec09387e706b20b74310917797ae0c0a8b8c07722e20d648bacd7d03263a428b8c07906b239628b7cdd31cba06546bf516d858608a412f5169a2f641fc0945165857a1e028afc04f0135456609c8489095a130c2298be2a2af196432b86510272122426184ad070a114c7fc51538cae19448a7c22f046218425f1c38517c5453620b841b09fa31aa8a4c075087e1b728a2c61f0cd1450e07081df018144f6070913583c20302896c44708ed449e78782bb1e65448624084daa237124c25d83910c21445e1e6802aa22b1a0c3ca511389a61d3c349510d89ae101a884c6c5220b1a6c04150ff87d215ca87ec0cd0872421a5c4c03f171143e603d82c5018143de06683e900c51ab61f1849f0d5a018a878c2bf06e51ab63568114a1db03f482f508780b6421a875c21d03112dc6075819502db073c5b886c302d9437e02a802aa1bb086c0c450d78aca18b430850d1817e02cc12f801b00d50f2e22683ca8cf3072433c812e85b3035c04d42d385b202c416950c986c23e847d3866aa18f142c04a81c2a18b16b44e650c1857e0dd285fc501095942f60798184a16319bc3b750af8b721dba855c4ad0c16404a850c2c506e5427624584aca1371c5c1bd509981b211e21e5c38d07ad0f061e0801d0795425e027842121270e1c1e1509186b20dda826c513209942362898538a10b13ec24584aea0eb0d5c19a50738c5e0c82830c3b320b7122425850578b5a432a80ec2dd20370d6418143898c1615d4809805507120f0a805c489095d40061dc85789ff71c1c7f9d02322553fc6317813906413fb61a983429fd71dac29b4fe58c5e04e42614fe18766404a7eec56300553f6628984dc9fa71d143cb86389fa31d643a184a29f8f186431c4fbb875e10d27dac2c506e13e8e3c786388edb1dac3b687412266128c2f386389cc3158c2b0802a9c4b131c25184a102060e5c0e1843503e2116429e4e0182fa31ae24884f098d30d2c3314c65a2aa0de2108c21104120302631c11f095d317e087819e98b70d4c1bc4c59a1ce1b1a629c2df066d3146038806f03f60672626c759226618e2625c48109bd3126162833d2229311e03a84410db9311603b80d50181310e00c823e987319842164c3589fa13d2618c04f013130b620c841b070e3f8a614c05104891a7e61481cf0d3d30a66148dfd03ae399a614c1d503a207647004bd181c62f4234fc1d303a2389234ac03700b6031c614869f21761a52614c1970105309630a8244984300ec0f74c1f8a0a070a60ece611bb206546c14c19808602622eac44b0ba9305e293849109dd30560f180f90309304e2748b4c8aab02c42eb454f8aaa19642a7464b8c960852608c0dd181f01247e84c0d892213e428f84ee96ef03cc0ed81a30309165e34b90d916ed16462c885970c21301e2b48610980b0e44601c38f0c212fee03982b121392fde15f8b3e97eb2da41e141b38366150c16b82d9017e025423c4bf1888e0f5a5f7c48909592fb61a782a897cf120426c4be387e20f5a5f0c43b0db92f7e2b885c097b7018c5ecc2f301052f5e81b837697ab42ec8494bcb86e20dcc1a68bca97a3151410a4bcf8a0e198a5e6c37317970b9c8024bc9857e0b5a353c2bf03da1a9a5e3c1ed176d1c062448700978708045e0c0830d2e1b4a5dccb69078d2ede1668fea976b1abc34c4bb38a0e12ba5d8c68b21762df25d7c02904892eb617a8ba9a0922e9638b8376974714d41004ba1a1de42041294b9f9ffa00525cec44708e92e6e1508662885303640db842901312e6617e8b5c972f0e141e14b9380520f125c8c6dd21252e2624f8114970f43bc84d816e848f3fd41234b8188aa3f025bfc54304292df60e780ef21dd2de61c283f1078d2dde041800504f12dd61c283c696e71a645b8d0c321dd2dbe1c5802a96db1c7c1bc4b6987160e2430847a3859a0dca3cfc6fb0ddd1e761fc86b28f3718bc1934325a18604a218ec31d0c060c920f7c06f03dd1e4e242901a8f173fcc2614789871a3fea124c07304911b7e06686de8ae701bc2b947858c2640023c1c64f2015) (q (ReplayFast.packedGroup 6 0x193c0c58027211e02f420d81e500c113a60f384e8a46b19bc8be4e678086399a609c1e7182510a60258428a46705f4279523180e201cc629522f88a60302916c07100ea11fc24584df10ad48ae173831ea45315342a8813f1f89489e89990caa44b0af41315223804a00641225221804a193c1a4834120aa0d342488186a43f0884130521d83da14aa849c21d212547e602881248f8f1f1c7324d5da3f23574722521b8a0212ba90cc0e501c2153a90bc5a50b562cca90ac5c515bd484e2d785ad15b92b6656e85a315b113a607f84e8976f034c5db5211a10204ba907c0430802399a60cc0d31831090e14785710446090a906c48b09e142f60f390bca417032421e81eea41318445b492078ace00aa831c61920c6199a8dcc381080d2f562c4918296af08a45ab4b5d81fe13b482f474d839e2f545ae45ed80820f741ce45d3889e46e22e8c5d1017e174a2c1c5c50cd21e9c37f874d060217b42c15205857a097a901c50b038548060d28186a3ff12042504fa78cce3e9c31c51e1806e47825b9c03701d62dca8fec1c3030d47ee2758186a3f3065c0c88d4ca3ef0df429e87650e3947d6300860f064d2dce0e48b7323d147ce0e491f181d643ba8f7c41d1f6e47b684283c2a3d7142425a51e9832e031c04151e78a12402a8f2c037032a04528f1c6af0d8547860cb8bc2a3bf182c25951dd8a0e12d28edc55f2025445688a85e4a3b3147438986bca3af17142c046858d0a18ea8eac5c506b245128e9c34d030d412e31b904b05ed45663179158a3a31a2486551cf824a473624490bea39702ac35f51c982fa0b9c1a14ebd84ce3af28dbd1b71ded471e1ec85c0a38b141c5f751c38f1e4706824885ea37f157c2ba51bd8b8216fc8ddc55f0af146e6275852aa36f099c76451b58ae230a28d9d04905f546c6283900aa35f099c6de5015a02a18ea5dac197176946b630c8666a357025421a508986ae413a64cc1cf211132263c78c75a0920bd2639cc73191231bc0c98c8698e731cc63a8195193131ce0cb819118e52ed60418bb5022946661a69198975b0b745d651a9a092469e38b837ca34b099c66d51a38cf60e6a8d0c5c50ccd467e1ac903d233b0ddc8cdc71f0f59431e1a790c6a33313fc0be81bc9cf7412417b4dcd81d6421a6dfc26b1cf5322e6e68c8b04d636fa8cbc7e322553ace1338eb2a32b3ee48c9c62f1809464681b8378a31f182c3078232a31b0b9c8c5c34b0685462621c84070736461e3938730a30b3fdc1eb518388aa0f5a18cc0b3063145ee076819502dd13a6274905ea2eb415412e5171869a3ec28b7c493072a1842849c2af04a53c260ea8128982f13f42088c16970f073c0778191170d399e069806a9ca3319431d4e41869e06fc60f80f320bd38f612f802101811d5626d819d8eaa067271dc61b0c6937ee2448db18c5e18426d7c62f09851fee2f385e90ff535662af8d589b4f15d48098055212536961a78095054d368e1d283b700551c3e00c870e9b330d641bc486d8b4e21b26acc5b52025354e010825c9a9311ac2ab4d438a1610c260ecdb11b4e064c69143ad875a11ea406c2f70df21e6431c479f901a2004197879e90cb01dc03d82a690bf0b7417b485d8a02402a427c3611f511e7e03b80790f3e2002406c07b101a213c0c981951b5d213e406807700f6347c0c88d52906716b431b48138b4215d2404c48109451f3e03e807909f61f3a3fdc4a305ee1f8e37c87468f9f122c27a47b7802e1ed6010823e8f3f20cc17f8d991bf6065c69a44f78a1e136a183cc1d060e1f8c3fd80b5024e02dc056807700f60dac3cf82e309ee350c3db862106061bf482482f5046a1ed43dcc2d7054913de3dc87d105c601f403c84f70e160ccc0b4885f092230d442744f780f21eb427b885f02d2396227bc07d00f2124427b850f20791ee605c80b5015a45f432c866f100a14ac10a87b90f9e05a442e47b980f239947338e410a6221923cfc0b5015a1ee44098d4322fa19643378805042a1e7c4044d43828e050c4004c1d8ffe1fea419c07700f238ec6d181971a850c1e3fd87ff060d203603b807b00f2351471e81971b491ffe1b083570ffd1fb615387e5816e02b416b47d58abe1842343c01700420912183c3070ff61a1c3ff866100ee01ec3ea82a9046a0ddc38b904922321f92343c7e30ff6049c171861d0d0e45dc3e04687816a02dc1b587e30ff602b403e80770fda1a1c60682151002050c8ba80791cb1200603b80790f5f1ebc7844687a2e21a1a3f6c61d05c6049c400479f80f21ee43ff880d02d207ec7204307900a1e7c18386868f8f37740ca8d868f5f45e46d981951ab11a1e3fd87e30f8e202430e82e3024e02dc05a807706d620cc1aa9039060645e4199915b0df90c1e05a879f20161f8c3fd80b700ee01e41b583070f721ffc0b483571b5235240cb8e41028e3962183c68706c2049c3e781690c3a0b8c03e807700da01ec03c8c1d066636a47288d490e0e1c2401b81970dfe1d6c81c8e41060e20c43d78145055e12042648ca109b60314031843f0a3641da343c61d05c6049c3f687c106aa1a1a3f6c1690fda051c8b75029a0521e9a784d17b1c811fb603b80790fda36b2343c3030c721a1c3cc480182d20ccc81487068fdb39140cb8d4c8f3f02d405b8375020620143fd8127100220243cf87ec9003) (ReplayFast.packedGroup 6 0x11be23784670181318e2848c62a40f18ac30885658aca481a99cc5ef09b53fb63c7878d0eae3e947f684daa66b262c3808988a4db18649364bbd977a118a979d02b22413e8e30e8fa28ccf199c37752e180fa0302951c15f037949162db876e837706ec4ad5151a1521ff48dc511fa47240cc96d4f6f8652191a232c465254538068a884c29b4f404c02a823e8ccf40ac26d41bba06a0d3499c81bb09fe05f4700902725c2199c850860f09ea01f46d3466782fa0d3492243899b46404a0ddd33912ae06ec3338389128206ec312855f069a142c99b928f25c215d48098c9f02ee0ea47b7933504421e8c2cf43898376157c81a92f3223e0e2289fc30d0681447e1a682e7265e157c99b857520260ea47b7933504420d9c88f4667a68e250481a92e102be251c4a78513230244fc33350a1a00a42841a15339928206ec16985b30b72255c81a93110c864ce449c84c51e31199e99d86212472438c333533b8c3e28aa99cc5d105a62c4c2e28f1ea48b0b9c99d4da7a48a4d046d352e18a160d3497083af077a327c99c43898b660f441c453478c520ca432453458ba23c7a9a1c44f082d369e6d3838909e94d0699d92e105da0bbc6d146738ce61c8c1ce533f8abe15da7e9c61d1fa647fa3cdc1390f354cf600d802907854cee92287830ae91f5630a87d4837706ec4a051818902460299cc34d248a404c2ba83a9201a3dba92ec50b0122497288fc62b223d4cde285801d01220ef495b5335a20608fc17683408b0718842c152458c1a158c1434a8195022a724cdc99b134a271c26289b693374cd492284cb13354cd64cf84c913652a062658a80a04f02d48134c9f80ee01f405680b9193d4cce03c9328a6634c8c1a0532f80f20084143532d8b56268a995c5ab133d4ca61a1834500f64c8a993c07900f60d127b7c34d264600ac0bc82869d3b4c9c7b785351d394c9e298852f1d314c9674d8f6d0a663dca991c2ed05de00aa990c07900ee070287ec07521f94c7e2b18232a56f4adc219531d8866036423d4115822a41f4100531b85b6186440653198c2a193c17685630c21491e92384daa62f16cc3245315a33a19a2989c5630abe4612970d01325c215ea813c0bb03da409a988c61522e14c3e94e930d86b246720ddc34d0c2a193c28581ba86f707c41bd52098c9e00ac1769208a6170ee42565309870e3f2a983c3b923894c160fd8538a607040c80552ff8c9e4bfa84ec4fb21394c0631685670c210a1e8028343058a0a1a938c1fb24e14bfe1738dfaa5fb040c42f52fb8c56482297cc2e706ce0d0297bc1fb1b314bd627d848b00aa01442594feda09e057c7f652f38c26193c17386290c211a063408636a5e30b9c1a44bad86b22eb2828c50b20a145c63279170a5df01541e352ed83e2153a7d1c2dd0f0e3e8a975c0d5012d2f360c38bcd06894ba600d914aa5cf0da487c52e589924a1a971c1f118b517c616e86230be13f762bd8575077a3f72970c60d0f054b7e1738fa18c5a0c8a3eac62f0fa932266448fa0a5bb07c41be52db85ba0bd296cc4c725af043c94352d5809a0262969c4c7250f1fec94352d181b2026295cc10f0ff64ae2967c499030613c2966c10f2597491c25252c9871a113420b4b6d96da1eb25e6c18717994b1e1a081e5030d4b16364871699130b7464452c38abe4b063158610a57f141c20e8445095a1234245841a98d3193c63452bd888a11ea95dd12b05ee0b744ef52b9a50618e295bc41b088a10d295ac0bd06e54ace013841aa5632ddc2a852af83f64ab61ac9266a55746f42bd52a985760a32953c025004e0a3405f841aa52b02ec05e92949fd71d5c7f54c5382be314a952c3af23554a8e23680c0a543184c3378662a53f124c0154b83970618e294ec62106b219a294dc10302be0702712c50b0f1e1e5c3a087651c494a66087827784ee44aa94bc451058e4a52118c231044615d294ac28d0052106a949c5a30c3e489e91387a6a52316ac31a528f875e3562946c1e3251703e40c3528986b225ca943c63924931e3c824874124914a16071847aa3b745bc20d51a18b66476a30fc61f23413c6e2e28b129d0f3c5c74385331e354a0e8d9878ea503043c93b527f80560bbc93ec4950c2149ee30586c0a4f3144c8e85273a4e62cba93bc1fb24eb46a442f52738a262c9a938c37d22aa18da626c619189949be00e824488fb11f431d526d8d1218e2935c46b0a9949a61d88434a387470c7d0526798ca3e82932c3bd24c708f42bc524d8c420d6492652618b8a451292fc1db018149761de84348cf3016c33c525b86ae43a246bc4c5098e235a92cc4c5098e2b8292bc6270c21495681282faa4a707ec0cd525184520b0c146524f81e60492926c2510b05492e0ed8214a493128c923c5ef05ed491626284c7134939062828e40a193188486451e1818e2f0a5fdc1d117f51d36065874ca3af031c8f051898c3e475a746c381231136fe6df8e8ca487032c100524181c208525dbc077176d479607691e49bf7185c6fd523f8192020a91ec0e52259450e15f914282db03bc0b6424985620922919c4ff2465090e02a8242a37310e48dc45d383ce174a91dc1e723f547a601b91e8a357142c8d5523986b240f2700c4ff1c012f460f08bd0903b037440e4777818a1dda3b8c0130ee12eee038864d00ea401c5dd52378c9a))))) (q (q (q (ReplayFast.packedGroup 6 0x185c5ba41ff8be617e40f081fea88f17ec32f939d060d2b762d786150c2616b456e83d10c2a184c59954458b5a2c42a21c62d064d51069a884e787a217021c9c39309ce106aa1fcc35287b42f427753e185060d1a5c9c01b172538fe71f900aa617141c98553bba77600aa9e3c457278d4e660f39398a70b12449c24edf84a24f8275cccdd1dbe099c75c4c93839e071c6494e89819a032c744543b8052008400d834d266130a61108c28822b03ac0e48114a87313e42828186a86f19841535187870210248c3839ca86b4e1c1c38060a867050c805543189123f927e9c4c71fa550be42e85011c7f014c2564d47a85e38fc6a3542f832e351aa16ca3b06c227c28cdc62304a24f6a5d5d19b1b312d9e2a680e30aa12d8e5b38bab032e2d8a5b3c19503222d9aa15c01d00d5355e6968dad032636da6a3cd570322351a71fc1951c7d2cce2d685a71665354e6a980c0a85300cc031431384c6097c1899054a84f3fd4614542589aa061aa11d05527891a8e91b86a2a8431a4436b84cca83f00bc031541d8a02155aa0dc2e3066550660f381849a8b01cc0388d44a6b300a401393588d3b1cac34e5417808e404c122541581be100423d8e6708e6111421954138cde155a5d1c0cf17454c9674e9324a823157c2d98574a81f08a4161825c961b2ca458684c7166546768ce92609fdf0b047f78fcca81b0e5427a84f10aee501e1c39342860b016c02e8304973f0c14a03805b173d502e1658262a81304e40ad49319262169c1e8893e926316bc49843958c1613c427a83952685501e180830503aa43baa02c60f0c06130aa01c51d02de429c3b0484f8b8a168c427540180aa291284cc41f21314ffe3378644a05b40b426d53fda3663c729fdd32901f200aa814c43f0876110c7c640418c4240a481e40158702010400a53f9a0aa09829fbc58f17c54fd60eb91f0a7e701ec16180c0a7e303b40e3816ea7df0f8c5ed53ed8a6207349214d3f81f248ea356c0310d5934de06c8445083e026400e841498e334fc638826b1a6d4f969f28716a41b13ec90651c1a09e47043d253eba06644aa9f4d23923364dda9f3c35522514f968ad9128a7c7043c42f53e185c60c029efc50709594f7627d84eea2ff45fc31a53db85c60d5418053d9876642729ebc50324d5409e04a9026976f07b45db523d87ea48f29d2c4f927491dfe27f877ea107193c84153d5a00e01825bfc0d916fd48861769220836703640d94bb5806e2ed29e9c49f073d4f461ef803500c532660388c98a79f011c82053cda35244aa9e5c10f22554f2602983c2a04b40948954c6598ca18da9e3c2c122791a26344863aa78b329c72382671c9d4f0e03b807d08654f0603c807d09e94efe09d93bda6fa130a9ddc94926dd4ee60998322a76f04e47f293338c1e41ca5e5c34d00f201ec05a80b717964cca9dac5610756404a9d9ca4509e94ec630685ff0641201627f88048b33166430853af8a1e15429d6c1ed06e13f2e7e58060a757158c11d8574a75308c41464ff782f6045c0e04805900a3fdc01545978b2e42a277fc2e720a5300e3178c028d83045c3604ecf9d9e343c1338efea74f077c85053a58a3e31aa97dc48925f54e8e16f9394a743147c2a8539f87561234259527d8c5649f29cec07900f640129cdc65b0385291603e8a44a73307b41a153938c9a4e4a9cbc35906ae24329cac35706654e4e4a48db08eff05ec3bf4db1892236c28b0c66322c206fa279c15309e54e4602a9012a47f00ec91f4da78c1a08946d3538f83ca417a621c025188529161c3802a9483290452284c914b529062638a40a71b3f2c2b083870af14e2e877800b0db94e26162828ca10700a4012864d20be420c05e9387a1a601829c2c39308291bce37982f4a70704e4829907327030b2412f537f834a06a40ae537d88a60f5a9bdc32706554de60ba81bd03ba040280ec62120394dde1ab8378a03f104c2164ff789fe12640bd8ff7268613d27fbc4ff203e13c420b817b1fed4d5631689490c2128fe9aa8a3ea6eb0d5c4f14a41899629029b7c62f24f924ce49a84c712652526174936e927724ec4ac84c512914dce195815ca6e304cc0aa4f999f363dd43328f98a6df0bac0154475889211d29b6c2cb04bd4dae7898f75065e39da7d3c6191f4d28fe51f836113e93afe7748ebf04ce339a9b4c13902a94d9e6d193658c5e12541758610a6c71424247802b023612ba9b0c1c30382081c82f535f9fca124c1eb50538c5e414a9aec0951a852a3609c831c95032a045468aa5098a2ada540ca810992131c542535b841e153a759ced71d66334a9acc2f116d14d5e519836113d14d561ac835713c94d4e5578513156d4b9e28292a0a44f03d407b8610a3673b5c1358cd2a04f142c219501f89fe13ba18fc329063d404616f82dd13b93dbe29484f09c8309448084c2d86ae4982108c21101820224720477f893213c2208d1b30efd0a1e91391ac850b18bc3378f6e84130b9c0dd834d02fa082480f90050686119c9734209869a05f4802828704120a14208440f9fd230b420786e0841306ec1a690270412153a9a8c62b0b3d4d3e05880af06e54d362879238a69718b42cf53498a0a19bc9a0c20f0aad4cee2408fd109b54cbe8cd8668a4670d645b6929c8a431ff439b4411869a4cbc0dd817d203e030420885212465) (ReplayFast.packedGroup 6 0x745ea8d33056e521c6958bf717e234942be82ff2422094aa43cd15039234b406783db0a6a10f4231938b8e721cd4861938aa90b0fe42c790d107ad520e06e80c0a90301cc15890cca1bf2da486f547f887a34caa3ec0b300d551ee3a784d2a8f3054469152e9a5d201aa1c9c44f072551de1868d22a8eb0fcc8c2547385fa347c6248d16a8e313ac8035203869a480aa37d46d039a12f4697546d828e3462a35c1491a453fee7fd9128a8d30fc45ea4d479562131c54f4c1d9a8e3072a33ca9f06ae2972a16d39713de0d8451c539786b20d5c4ef491da85a0d641ab89e0921f4e5c48783611239519625b84bb20a9518e4f68361146d0d1e1a58346a8c3131c4c884c7021e2312a2fcaa5119a043c4cc5073929241caa2ec13702b1516609e8dae8f63025c2cbc50b085900567fe801480db01b415984410f62165aa23c6151041506600e83d6a7ff033c21e8678a7cb1ad486c824885e7031417953c3809604929bdc7370ffa1022760c053024933ae20f92c8997f32fc7608eed04ce33aa65fd37b04d609a465f537b9d5609b46644347868e07941a053218416153a6bdc20b0aa1359e6bd8c7b04d6359a6dfc1e709c2423a657cdbf195d369e6d382408f5f1ebc43b4cc584d209ac6624fd189023f4426c4eb986ae0d644ee44f38a5613cc0604cc781fa06120b2ceb9198e059465e52c183264782663ceb904da09a4663526381ba4616024806a9abb006c01483c69aaf07ec3d04bcd89124b025d5c3ef202515de2d6857690db35746ab484b8a0e0ee49e14845975648e22bbc57710891e7e1d98bee89e7193405c80b500fa01e4279457790da02e405b80b5015a01f403b8023003e005c03d802100f2168493191850f0a1dbc32886590cb64dcc0a99321042a2f341b8884b06523aa412f82d7060e05541538fe707e608fc2bb879e90971c0424484ad0766212a990c6272641498e93185a10c4a4c8681a86450c92196432d8ea92641498e05c862510da02dc05a807d003e01ec01080790b42191432492630ca2196432d83291006054c5e6825d060e3f9c2cf4ea980ee007c00b8079024a05340df486d8b4242c4422c86d07a216bc422416584d609b4754416182c205943b34c9f993e0ebc9e1481f85ce4e72407c07b00f20b9c1a347cb8c1a15d23cfc07700f206e440787cb0f3e207a9b9c0b9016a01f403c862727fe191432c84f2a65f1ff42035283832608021a2c07b00f20d2c1a25263817202dc2eb51f3a506432a8efc3cb17e210c28e3c029004e0bc261fc5070772477c8004c3b804e125c61a941909dd2f1693088c8976b0d2c5da828326612ed6015818326512d2e1df926296230aa456ec0d70131235e2b1823b2001214e1ab932f26ed1c461ab85f3a7ca4dda0ffc3df28b100f656e81030e2217cc01e815907f2310201ec5f30e22214c01e810311ae07fc1e78b1091af235c2f986150c26517246bcadd185517ce01e8add11ae05445b585f316b12c4632e865f248203849908b4a8be700c456e803d0e22184c42988d716222e9c07585f318c20334031868b21762f1409645f38be617e4261845325092d2e2f985fb0c26450c605937a96231c44429803d15ba17cc2fc83d90986114c46b8151176a2d641f4928518c1235e30a86130b823102388c139288e00f40a3814516962b7462088d716222ed43888c3b019a30fc8f94711807a051c56e8c41041a214c38880bf07ea11ea61fc18f007a051c0a28b4b00621ab40318011186f468c3464bb58c2a184c8e34b11807a051c56e849f23e5235e01e8147028a2d2c0188add03ba214c10a80c301c630ec1f480630d221b5c588849f186e235a588c03d028e05145a583e9099a14bc25e8c3e90a700f456e86150c2614b44298147028a31045a5803123e6127c1f184cd0dae1a4403180cd16f630ea429c5f30bf2130c2878453007a084c1058add26e61854309861716222ed430a85fb0cbe185c4298a9f018247441a9835714ba0a041a05373a6e600f4107810f0c2a2402870c61d21c24b6a9b9c615139547ce6208c3716d52fa65ac826718112f4e309832a975f01545d783c6978b0bf41954bb58c2a185c4a24b958c2a184c2dd4b7b87ea170247ed42100c500f6081803d02aa04e430993728803032c031403d95ba197432b803d093e100447e8c4118ae05247df8ba70aae31848f981c921861b545d1818f07e6235a47ec3f916d5235e30986171336043c46b88fd0992515a200c6150c2e2f745e9804916f100f656e86150c2600f45ee83f90b8100f601e945f15ba14d45bd8149188230ec2008b6a96f7517c29a8add172a399c5b58b7b174e031c0758bb4972b0fe41fb8c6096d7185430985c0807b2b7432e86570a5a155c01e8b6b17ba21d45e24b6b81be518c3598e6700d62fa45b5802d0292031c0cb8115172900f632e86570aae14b456e86150c2600f4a3094631cce17046208b7b0292031c0cb8115174d518e56e83d9080213346208749029242ec8f98ba6a8c318543098bdd08021702a2fc6150c2e2c12a2ec3d10b75516e2f985f90a5204f4261545998ae0154a2451d7839a475aa2bcacd021e2342a2ac4271861514e34b808296a32d641f88b50a8a307548f84c3798820fc461b544f819a4f42a26c20b0a4a1542945d28b2141512e30e8c648e2307fc38854498c2a)) (q (ReplayFast.packedGroup 6 0x34a416092e08677348483f833b1a3e0abc0068d2b2942086463780590db608741bf46db9a4634845e4942a8b270cec68f821d055e08646378d23001a34aca508059086e114c22a8d2f1a660dfca3781d71a290dfe03991310dda0dfa19dc21918de099c836400d9a42526c6058d31088e1cc468e867d1a3e08741fa847b0676164c699800d1c7a1b6c86c837e9c7b0b4c10c8c6f16c2099c8498d1b05fa0a6c69192a106551cc615e858f1c7909eea078fbd055100362be8c0b1a6200341e5827b1a5648f47e18447067610ca13dcc0b1a620b44699857d001a0f2c694821918de1cc4693827b17c51cc6220803507be461a006c3d9001a34746058d3105a234cc15b83f507e234ac6938f09293619f410c8c6f006a34aca50800d1a3a10f4398807d01820afca3680628e6334ac21e94a1043231bc6948381081252a43984f0988a611346978d2900ea0fc46938d2d043231bc908937a801b15f4a4d82bd1c7a0af410c8c6f1a2e0032605c577043231bca4d8f0904d609b468e8d1b1a46302c3c88d251a66114ca4c50d1a0aa097a784c5772936029616080a484333c24690821920ff0b446994f0981ba348210cc2191a623c242be907f2921420603590d1283141fe06f9492a0db348468d82bb292d3c2678484471a56086483f4f099a420864698857720da51e468c949b01ba19f4a418c0b1a3e0afc68e8073043a51ac692805d296634540e583f705fe34ac12994a121ea522a10ccd2101ba0fe4035801d290a086468e4d179a2e11546998f0920ff17846984f09a42a527268bc72f293638f25d0d49b08a6348415e8e3d0e5f48940728d2b0d77348c17e8311061a345483f8d248bdb00cc2008d1901c234822c9d10f1a4115fe1c29468867711dc281847a864b07348a440a781ca17b2006c4471a55000609a8d150002003468e82ff1a4a0bf4a4d8373057e3482006c00105fa00948a58d20800304d468a859301d2000421b8453089a111c6978d291a56075c03a94a102610006690800d1a56009c05383d7003e526c00080e50e5e17b4a47400d804e029c1eb857d0b2652840068d2f1a5a0cec637832507d2348435d8ffd0afe19fc3488d1d00c60014129400da942009c05383d70afa125409a8d150b2603a45b08b5f03ae10ec0988071001a345c68e80fd0b31029e0538d1d1a4215fe012949b00020af4a4640a7974231bc1928ffd0d2215fc69080a700012e861fb8d2b1a4200045d0947e8aff09ac69883f507e252b46954325826a3454074812c800304d468a805b0b2603a4013800105820af415f82bb1a6634746928d1f03aa01cc19290cd294234ac84083f51a6215fc784508187ae15f4784cf092102424a000c1351a2a164c0748027003e526c5b08b5f01821cbca4180c301c234ac6378d19039204a40988ffd00e200043488d1700c603f407f83d907d63fe4698548da13e34cc2cd825e97332e641325489a93609aca4654878836105c27e84f08b3316542ce86108b2752c4156802504ba52c42c98d330572527a2c9c45529620ab400f8025293603042c9828d1a3e0ac4692825f2912521a2c9c01f055a52c40138019004a2d845af9323092a097c2c98598a96f462c5ab8348a9630ab468e82b71a66175c68e82b708aa34caa53c3cb18de14bc21d94a11a42529c69883f11a4e4f44a55c6930e7a1b7aa53c44d0bc2529a908c3d90a5e52840e981cd03b2345c68c8d2500f24f44349873d242211348a18d20a6f70164297843b29421b7439a86dea42b2d845af94651a5e34b42978d330452347c1598073087a5284014801b242a0f5c9fb83d907f2349c637805926f6401c2489055098234540eb94aaa6f710f4694921107024dea90acd3301660f3c90a806b18dd48561f49214a13f10f42208d2b213e34a283fc1d5296241fca5ad4a1295f52bc03154b183aa016ca508001000600cc0948d1b218645942cd8d33291710f415c90cca8db017468f80730d161b74691942b9a4a075468a81cb28d94846a508d29221710e42314ba188aa526c1609483002e15dc40e8d308bdb0b04885437f856609e219dc33b06fe34c400e881d1a410dfe19d838d1a520e14693837f174234ac21c8d2b07ba5284a3c8d191a5a14d423187390e4e17b4a584ba18676037ca15433b88a64df419d8d1d0b36163c6998d310bc22e84695506da9360ab4a454ba19a6215dca4d80df1816348219dc453097a345425b937d0afa526c5b08b5f242234aca5a94a1296634c42c385891ff234cc15b8c991742345c692821900f20cec035935520d952d69088d2b087a34cc5ea8d31296709a4a58cd1b16823482a57c3e91a5952b69e88d26856b0ad45d054aba19a52a634793d0a943033406794a0a94f3f3469954a5a29e0a32a51c41d08ed528668c947918dd527ea3b8d24a93b163c12f549b815e02ec16b8d20a93319946975497851e0b52225c2b91a4234cc072844b1815525621c83810811524e1fb942b1f7152462f08d2a9743075402d82ff001a433409890f5001e094a006c00b001a2e82a47cd33016210f422184411a5634bc69483d1200e147c7ed5489816602bc05880ad29125236637948ba9063482a44c58b04da34c283fd07f22e5521e69187911a3548461fb80df00d608660238d1b1a4251ac68a8d2302a234640e482691a62086402e80491a4e) (ReplayFast.packedGroup 6 0x18548ea89cf0c56157c30882db0606049c261521193964a3c4d651d38112039a8a4c1fb10890ed609083b5096126161a983571fe20b9c4c25115a2da0d02831d3071359112e88a89d1106627143fc9149139e112c2e290630996131c4d189b520c20ecc08c8121230f39848095149a22a274441989c507a2405c4d151158c4e265c7f68649065240668cf89729fdb20cc4e285a10b7216cc4d189cf08be187c2e290190bc9304e86589d096df0964119483396de2744419828512e520ce419850f233e265a5b7c5ad1066143c8e88b6f130a0d5c4cb4b6f9066143c14385c5139e47441a990cb0c9e265c94482e716de272c48587d51826462a5b7c2e71066143c3fc8505069a0d0c1a0817d02f226f47f6848116dd35ee240880909b6040c9514833935a35ec22c84670cde274430c899710661e6438f92ed06f935ee4e584670cde274430c8d7b251e273c22585c5222a20ca6bdc467229235ec4da51498cde2744996890b139618644cb86510ff2235c41987950f321a0c38f85e5212244e42e28973130a273c173855f0faa49942474d7b88ce19bc4e8932d1346186426492910f2a1e64341871f08ce19bc4e88619132e196c8488b830bca44e41bb897303e226141a986650a9e0b9c79d834105762cfa62dc5ad13a1119e3fc9149135a461c93589a3226215342a88d7b136a119c0f8846f132e316c4e7935f0b8a48cc4b94c5b932e474c4e884c9255a18ec4b987991fca096c38f860f18b61e6a8e9c6250c8a471e2d989caa30f26b49eb85af1345452628189aca26b1854331513190ba122491490bea24f057c9d25117a2aa4dda5b7cb6f1369443e2db8b54848f4bd4123510d96ce11dc2a644a7821e129a884c60f05ce0ba40c293b2a1eb043c0cd509f8aae3efc0aa50938b8a2cda83fc4fd08260ea4219507d84ea19f489385451d1503ee07d82f096df185c327862f09124bfca1784ad229e2dba836cc4323f141ae8e38c0485f30b7c17c503d86420c8c16490d0a0673b4c1978ee0a02b122480584ad00a60e141e24fe3a06e0c027f0c35923393ef626389469e170b8c3c3469d80760e6c34e8082970f01043d287ad2092456c38f912b26ee2e1c9ca4f09954a3b46194917c9d5f1dbc1954e3d83920802699c61524ca4e4a22dc4cb08b6145c80a458b8b16502a698c3af0af534be6d7813b222d34b682787a51a57456c3ab9339066534a60c2818b03ce13ba693c02500524cf47ee83c69a4b014c5dc4d23809e2ee2690c43509fa106c2174d1f887e14c428e4d1d87c6346e9f690f3080134665d1907d1711345e07686ac9a2b10fc8864cd1837e012c0de4cc580a201340e0412b843a04ac1244c6f815a02d410a4c0b81ee4a7a5f0c523088e153a5e4d43d10052e86079818696f3012c96841db81e6076c0c34b6181aa2d7e025809895b3485c56c48438076031c0c9910902dd1b8e3718f011da2099c68946e3998a33441368eae84df16b4137883284e316b441986e304e11e4632c84348e630d3c0de472f8cb61984a2646ed80a2011c0ac46db861609643c8943526de437a35dcf471e160cbc72f45eda3a60d022d1c07d089e44d22c9c46b1fc5112e2d189ce85ff17fc7f04243a06640f210cc43301b2025a094c421261102a632c939a801f033c5f0400d885e401c27e84348003000410c8c6f001a347415782671a42347c1268d1a801b0004054800d015a0864637949b025234942258d211a561aec2c940019a42000400680b3016202b4a4d80e5213e34ac699800f1a3a522469885891f99003e10c8c6f087610f46978d330b362e82000c00f00023474094d477001a02c410c8c6f04c641ac68d826d0b1e34c2000c00f0002345400680c3016602c4056821918de0164a4482671a4234c468d80e501c234ac68c81c902521b7434582430006421a094c0011a2a00340708d19039201cc03894730251090e00680c3043252bc637400f8002345400680c30166086463780591a4a075469080e51a56090c68e82ff04d6099c698800f1a35090e69082431a4a164e10c8c6f1f7a346c019800d000234540728d2b03aa030c02c940f1a3e520434794b4849f02c412e424384863474127800d1a560394690424f849e348218bc22121bd093e10c86bb18dd090e17e80011a2a34940ea800d018602cc10c8c6f00b2099c1358d1b1a6234840728d2b001f04a436e90cd02621a2c87a800f27a2094c693857d17c504a600680e51a56000468a80c3043231bc039800b1a3e04a41218ffd1a4e1a449e8424d851e0b4a000c1391a42003410c8c6f00023474397862b062d00060068d2101c2346425e8d2f039a0394695843b1a5a14d410c8c6f07d2486400080c300b2093c2c983d113ee210c1264593944221ac126c24d0db9093e0068d2101c234640728d2b1a5a12f469780010186086463780590afa529c694824f06490c5e00680b116c22d7c25c9174800334b4006821918de34842c98d1d0e5e18ac34580e51a56030c056800116c22d7c1f485ed27a2346c6938fbd04420c5c86f45938e921a2c0068d2101c234640728d2b01860864637826b04ce34c468d8d2d07d214d420093d1099a00b4693849b06ff15c45bc433b89c2061a006c21918de34846058d31001a34ac19d8d1d057a163c68b433b801a34ac690949b0b260cec21e84391a66))) (q (q (ReplayFast.packedGroup 6 0x124432f865509d6331c0c289cf180a00649be855f182e2ee4832847b18722bd245fc8af117e221447182df238d47961a7911ca38f18648ab880d149a043c4574ae5a2ae25ea52bc8e315ca26bc0878a56a22f1e347d290888d13262c4bd89af06ae1a22842c7d520793dbe44d84910cc20d3c1a58c6b182a36ba7a4ca8f13164b5c45f488d938222340fd8992982f197c32a8599064d2f260fd8a6c970f12449258f6f042929b688b8fc694a7409487a489b8f120d3c1a586610cb6226c5298a3d170e25ec52688af021e49dc93a8a6d14a12e1e32d866117922e1c579caf302252e1e538811324ee22e2529c89b14a60d2c330834f0f122e1c60b8361151e262c45f9085021e143c121c2432255305e3c4834b0cc20d3c1b68a53170e226c1b0865b1792471c60b90af065617448718f48982f1e241a58661069e0db45298b8711360d8432d8bc9238e305c20983d6a38f196c315928f238e16cc32251c786562a047a24b8786960d3c330889b022613545298355210a143c1aa82e3170e48e2842c49118d613bc0af8c1521d2130c7f38235071a11347ff8a018af20fc42ba489b82260d2c1a7878914a6226c32d8a0113a6276444a81fb25b227947a1d0af13aa35f62628c0d88be47da500c9f306960d3c3c4889b1402229c0878a1294034f340fd88a69137198432d8c0d13ce27f44b3889b13ae2804087851f0aa207c49e64c0d8cc2196c5118bc98826303428f854d08d61e2a529c789069e0d2c330865b14a52bce45c810f14c129b60f893a094a72aec4e58a2914ee2404587810f279a49dc0f893a116551e262488661069e0d2c32f86550cb64794529870114da402c3b7810317921e2416d89cb05ee412438b8a7722722aea536c6550cbe19841a5834f14a61c042098a6d0922402c8e38bc9136a0f2a536c32b14a619841a5834f23ca196c579836d08261c04248900b095a29b43c592bf084242f4a168f451e8635f472c90851d22052c670921187d20bca842c535032623da579c491287e402a529c34b0cc24214081865b14da47941a58a5313560d3c54a88dd279a07ec5774a57935e238c52b8a99228a2bca8f2c4910cc20d3c1a5879f213a0eac1dc900b17924d0c3c551c789224f042c0d107201506361a7834b20ca06342c08c3105494626317849127824e4c4a4855f20791e2e2488c6b182a1e2a8bfc30906d945ee9f59088a2e706449bb5165a5ae22aa8abc35724d945160fd93cca23b24040898b2b166a4b645874a6da74a147c9584a5d9306297453688b725b229e2694cd2909e9442607e818aa20f0464090802a8feb071c3fa50998a0244c268ec0351a3930ee0e49172979b185c5e64413882630ea83dc0dd25d1418e03b911ca0830314a0f501f857e422a7f6c4452131114622881c49f5706449f84b9d80462e725b0c1b116c1076e0d181da9a8b01bc6a24e3b891250ba6d8c1e320f5352622a864d200e441c0304c5b81b25152609c61725f52f2e1149220973b005c5e549d189fa407a4e7c64d1b6127162818d48937b158498949b585d24c024d6d1d923e1268e1208232930b09041228223286d25ce1c2815907e6036c7ff890b817a0852448c3ef173920ce8bd91e323c91fe6244903527ba061a3fbc05120811fd606392828efb0af489e413184c2097c17e82ad02611d4e281842c8c934d441eb45eb809e0e1c21083c48b931114a5145c780f2078c7d5458183ca43e219dc1e701e606b419d412389d61b8208dc12302361592241c50308d60e761d7842c867316842f290e30b662aea0fac2c904c5063619c818c8227044c3fc864913a220cc4e2877d136a131c4cb81f50f2a1e5c3cc86830eca1c7c29b85e50cca0dda0fac7f90c92304a089c833138a044c4e7845f2422268a089c997106627144b9839d03ea120c0fe8112890720cc4e289970c9227443be89b5098e1fe44b989ad03f6224471d87950d0617242f289cb08b2117c48592a513450e7641989c5132e19244e8877d136a131c3fc8973135a07ec4488e3b0f2a1d4c30d85c712160d3c04a85810bd63892089c7f50fee433439386af18b6261432489d10ff220cc4e289970efa26d4263861b07b225cc0fd89bd073a0044241811322fd26f641989c50c9227443be89b5098e1fe471d87950ea6186c01f89bd22fd316e32489d10ff220cc4e2877d136a131c71d87950ea61e3c3a084a1137b17ac8c449858ff219244e88833138a265c3be89b5098e38ec4d1845f12161e5c3b2853d03f622442be8397135a0f2c8134973906627144cb864913a21df44da84c70c362e0a3fcc64918b51df683189ca8c93459432489cb135a242c3be89a30b7248444e785d10b8a169c4b98f608efb192441989c508be1fe44e785d10b4a17143be89738c863e6a3bec5c50bca265c3be8fa5228a261494447f98ca2184c4cb87f90b66157c8d093ab24ca0ea4015849526aa25ca324d2151066271488489bd0c4e19242898fed139544268848627242a19242dc89caa21312443138833138a268c26289b518c6421427d909d023204848b292150c92471c7f291570a5244228e3c9972512485c8e389cea42f46744cb5215932e0ca44b95165932e3b444b946738aba19ca80cc25f22ca158c2ba497392e64a2480c8621106627142878513137a193424883770e321c544e586ff1f4a) (ReplayFast.packedGroup 6 0x51c0a88e751b5a37fc34f8ca728a2016c80380c5218601b47374087869600141a7872f211e005472a406d887e433200ac6610cb600542a8806d028e3c6432d8661002a15440368147028a2cfc14d82bd1d7d01b65fb865b0cc200545b3852d000a111c803877705220a7c14d82d7055a021c03683f71f7e10cc88640878dd63daa036c15f0d3e2e1c572821b010e2df47188d3d192e031403640878d6a1af486c87130492021c7b94bf7802a14b4002834b1736401c5fb87779e763cb43bb8e14973704e41b64b879e22383c3bbc1d30eed2b967668e070eef135c21f91d916f91bae7868ec71c5a086c9f28b7c810f135c21f851c80db01c426b843f15aa326402c8c96802b021c00a8d7f00da151400a834f0cb62b940ad815d097f04d49e140158a4a151404384bf0dd60d2c3bb80151a7a2df435a90d91af20a4414d8d731ac6086c13382491ade361c15e8370802b151425f805f010e1bac3bb815500b201b4002834f1a6e0a64150829f2786316c07480711e0a3adc7968f271c2a086c00a8b7c8fff430c5be477782861dda375c05f020612f40aa459186ae164225fc0870dd63ff45be84be8dd7021c3ff86eb097f12fc0a48d3d053e3852375c6eb0206021c2a28525069e196c0938155170e2b941a58d79052235cc12490951b0d2e1e5c38d7905220a6c6b9821b1ac52e1e081812702aa0d3c32d8ae59832271473347ff897e053c3bbc001053e372a25fcc81053e336a043c54500da14b41a5865b097e021c0c981c70fea478436a8037005e430c5be87770286053c64b47779b3e052464840878a8a148c29280871da20db474d8777097a01fc2a2815f10da1164701815502da037c19787ff1d0a41f406047778286053c7018cb716fa1ad434b8776810f0cac09c8e0316fa1ad434b8087029e1ddc65b4a57a01e3b02043c07f02be21b46db8037010d12fe25f8a5694f718bc8569072897f0d3c09a8e930326071c8f0802d006e04946e9406d800a0d3c1a586610cbe195432d848910ba42648e6811900da04e4a198141097e0c1c9ac91070fee415475f406da39a3edc32d90990a8a217485e8e3b0a5a01b40a78e5d239a14b471d885d0cb642642a28fb700da053c62d8d7f0cb621740a790990a8a14b452bce1b16fa430c36a87f51d2516461b0889680db316c32f865514ae046424484bb1f860e1453d8591240e294403d85771d4a3c4c7c78d911f36064c0e380c700d929ee0ad811922fe2b948839055229e29ea572c02100f60bc41858a7b94f634f46c38d73025635ba53dca4d14f6325c701802f258129ee5be90c30daa1fd474d8e8502563a0a52bc15b217a046424484bb1f860e1452b8a7b004215dc1788e77061646d49e24a7b8232197c32a91070fee508a52bc4890cbe19545288e770aee481a528c587179929360e881cf1c45066e0cd86cb0d8e408c8159246866b07c49d742e586ae456c9ca833505ca09e2471d19710111f2e81187ca91b341543cd48bfa11245749d1489b8f960d5c378c6f127291f2ea2f912b13311e2624884c28dd33ed41524085818e0212344c3552835149e38b9138882722f426288c4862707ec9bb418d8c1a40f20b9c71f2271001632d889b1da23dbc28f850f06960d3c3c4800502e6063452b86190626104c54784c71525104e2d091170c6d0c4e52684c714a1063652b8313031a2a3c5268bc911b10c4e549915714a106362d0868925b222fa0b9c00511c63dbc28f850f06960d3c44d8789092219849e0865f0caa30e49d58173079a104c27989cf072a057c57c818d0af608d41898ae3098e22fc7a492b915c90c4e5498a5124b626a20c6c34f06963dbc44d865f139e19841ca90bd0c5e124447181390a3e149c32a856f07e606340aa8327170e02c418944f38c1a0bac1c44413827218bc2489189210a1bb43e541738caa35643ea82eb1b450016699834f0cc2238c7b7851f11361e248e381730b760ebc2e884130af20fd421a8299053e0234049851f0a5208542d083d90a4e143c17e8491278213cc73082ad097a0fe40748005050e1ba42ef8f028dd3086c13c86e9218604b42ef8e12800b32f47448005025a38242ef8e04800b1ad47fe90d90d22018c002803504f23ac2209c65f0cc20d2c1a7889b082612449e0823d0ada4e4a0b9c65f06960d3c3c4889b1ede147c29488e3238e198424893c109aa19545cd8bd1232a200c20e841f223a15ec8098235053608f414a84bd0c1a17441ec862f05fa42147308b5301d205cc1a9830d14f630ec1798d669877359c6498c3b1a02210c65d4a7b8ba2395c08990e90b8a29ea0b9cc8502e60bcc61dc5dd19b905ce63d8d55019632ac34590bb02e630ec69a4cab80c600d46bb4173838e42ec0408c3b02e634ec1978d38990b344c6558c851aa235046af8d8d0196071c8b44cab85e6340465d8cab19ea072c4214d139a260bcc6cb519597a2305485e8cc7232a05525cdc34f0f123dbc28f88e3223a198432f86550cb60ebc6988b9b0869471e947911c9a673dbc1a787891a66147c88e4d3391c60d2c9478a7d15822cdc1ab919c98733dbc28f878923c92ee63308be307ea10b2471cf6f0a4e147c1a5834f11361e2424886612782196c768813911c6200c1c68bb90c1a105c699911c97730f2c32d8ed1092219543ea911c91c714a4293851f0c5e)) (q (ReplayFast.packedGroup 6 0x28cc0cd861905ba043c377808720950106020816b155e2a6c4f5898f06c2043c8e0416b82d239649ab83610902258c26d810f1fe61d62020c5911186225c72c8e9105c605ac101804102171ffc36a40238cb60d2c01186610aae07c42878005069e168c3759235029a051c0a8810b115625dc51a8a330336043c24086ef0dee40ac36684d90342101403f8fe91461042e1a78005002a198432d855703e20d2c292836d211e143c296810b1195058e816941a8217058c9ab8a9b131a133c3bb81690dae042c7318ca10d2243da0b1c49d12c627ac0878162893b0d843bb849d021e263c0b487551cc6484465047779b52376c6cd8c8d16fa0fa4a3d86bc8dd724bc4668999155e2a944fa816921ea316488845a38a1e0d3c1a585ad219647443c7806d26ae41240cd83612532258a0cdc9d327c625da011c6610cb6155c0f880050a1e0d3c768819b00460d4c253c5ad23a10b2e0b48d2c833724bc4668999155e517c0b1c1690335008e330865b0aae1494291821303a20d2c09c862f000a0d3c847850f0cbe195401180c102c6103c0499007085a12dc1c28949182e1e6c308810104aa39842b44163869e0d2c0b141cb85961e6a0b1ca8f1316232c518810f225609dc37780879f4a17748d640238aee1fac3e08815253220c200ac34f0696198432d872f002a15342ab85230426021c76881630396008c4978977066245945194331816e04e471d885d239a05341c2833080470d2c1a780050e5e005432d86610a9a155c2918213010e3b440b181cb0a1e423c37580230612168c253840f1f4e170c93683530c5e001432f865505320a7c167830b23b5129e7e3878f0e820d3c330842d072e265c55184a71195168e1a78f4886133c244cc8aaf28be238a0e5cc450182168c7f4882a82c71cbc32d8661002a15342ab85230426021c1a58005069e423c0b186eb03a204e40f8850f00460544184837103950c260b1872f06960c241488fb506ae3c82184c72f002a198432d854d0a1e148c2ab81f10426021c768813902c60d2c002834f211e1bac0e8802302a21ddc184829f0536407c3cd860d06fa401c38c8fe922662be457a88130c750c26397908f06120d947908e55065e3c12184c65b0cc2153425b855702a23b4431781f10a46197c32a82cf06a60c2488d86110efa336c3d2c26b1db91df67288f3d0cbe19547fc8587200e2ee457c4777800a0d2c1a7908f0592072a011c72f0cb6198400a854d0aae148c1098087069600141a7908f0dd6074409c815900461c4e389801d079a01aa389c13906961734376806700864df412d831d203e1ba2011c21306e20304546807b004615dca42936a8dd704e41098e3b10ba47340a683850b9a0dc40608a8d00f615dc9fb936a82c7021c09c865b1da218bc33080150aae084c2a685230e5e0d2c0b18103029a074471d91cd070a17341b880c106421f9c98d88268b9b02dc198c94914f507461a5814d069e074480f83711f6a0b2482982eb278647e415241d1829a04e41a7865f0caa4ec4546936527e604949e191f9002e1df41524163810e04e432d8ed1000a0d2c33080150aae1534287834f0e5e423c42e816303a217342e183311c5e39c47b68b7d16e20d6c35a8d8f21b20a641508f0f21ba3b222e6c5cd1f4e261c335c10f14c517367d388ba86630d3c1a5833105220a7c14d8d450b9a10f433580ed0dd6388c7078d3d019206543dd8bfa8dd72df40b68b710d6a1f1c6b98d6321b20d6c86e466b9cca37fc6a6835d06b603ac06490868b9b38d46c98b711cf10cc62ef8f3e83a3407c1b88fb5055a0b2472a8e1516fa1ad486c8edd21d63c120b1c1391b5a367c6f58071039e2df48618ffd02c6407c6e541638272367c02d8ddd02c632440a88dd282c71a44066944f2916379c6fa857f1be615dc9e38dca810f198432d80150aae084c0f8854d0a46143c1a58005069e1cbc847836d010e42c491a814d028e054442e8163066217346d68c911bba367c6f5807103a201640668b7d21863ff4a4586911bea513c2c48be31bcd1736422837f92c2225408789d88663143c0e5c1cb06ae4ddc7328f6d1c4633c438b871500e203b452680cd22b63e94336866b087a17a484382b30661072e1ab8ddc82c7423c0b181cb112e258c4f589e9021e238a0e5c3611cca3db467883610c420b8c020866b01de073c5be87a50f4e3ff48ad86ff0d220cc4180944f055e099c7b2900721fa3b0c0b3c05506fd058e8478a33115620544bb8a35021e03046d68c911b3e37ac7e882ad02ce058c87e40878cb61cbc1b686610aae07c42a6850f211e021c2e688ab13a625dc49782dd0c3a072c93645cd908a2794158c6191705021e0f8808727d2021c8ab8357115228740b48e64810f021c4fa889712c6186493682df03972034081810f10ba4d5a043c087029a21741b090c928be3772043c3611e8901b62c885cc802b0d2c002834f0e5e423c00a8e5d010e0a441a58005069e1cbc84780151ca60a6c0e582fd02720ac480f806c856337fc723821b1c8a42540e48e65025e0ac434fc6b521b209e20e5c34b000a0d3c397908f002a021c14f8d4d0536391c01c80e50a5a198432d836d1cca01b42a88e450a46072c8f0886d029e4f1415e8d5280db00541a58005069e1cbc84780870522394c73282b1053e35146a68bd1029a) (q (ReplayFast.packedGroup 6 0x15447f28fe703e2124c223844b045a149c2c4459186e24eda2c4cb03021e26fa293c1690e22044a225c65b1da2241432d86610a9a04e42238fe5092615440f88fe716ce0d5c397822d8c3208b45f8885307f6170c2bb80c10b42096c9a843fb86f24554865422d8cb63b441e88203166631920e8c34b0e5e0fec32d8ed10a1e00141a7908f0272068417e80230a5a19841ab85270aae08b424e844b03a20bac8bf85890b22199c8fc85a307ea46f2333c1551bc20fe443a91bc8897005c00f80b70aee04941b891d110021f420e8c34f000a008c0d0865b1da20fec2878661069600543978527045a12742ab8357211e04e417e852d089616240e885a302aa0fdc33345a3869e053c8fc93c30b46389c6798e691b12064c3a645a38696168a333c34b02aa378406f8e670d66168e84a86e883a3148c0e845919d82427a2c4c6610cb616842c4909f06ca43141c4c389202516262d0834f23f23b042bd8365218911a619c82f68897196c768850f0cc21cbc116849d0aae0d5c291908f027218bc32f8655004e03a424a9365020207442c4844b0b224df42ca8c17212a11a22c8ced10b21112e2878ed10c3245ec22590c488d3053c3178ed108d20f5c2c8c9c515f116260a786610cb6155c287908f05fa197c32a91d10b2241942c4459185fa14b432d8c171c4e33cc73483d70e9a064c4e28b791b111626060814f0a5a42545e382c908d20f5c1ec84d30e9242ec849812d1c7111a62af942702c908b623482eb0459149e0d0802307f6196c768850f000a0d3c0f8849d86ae4f341bc87170e2a1b247d2904f07210fee002834f0cb63b440d080230cc215440f88357279a0de438b87190d9244cc82b8391937e1e844494365a2560ce68248526859f0d5c0b487a10d8e3e9487386f08343196c76881a0853f22b485788b683a3197c32a84b707ea446c7fc41a1869620941a58a7d0342005432d834b03a229da14dc027003a049214ace610aa5074652a9307138a29842648a488343084c0d041cb8c1a49ea0d0c49d06a61cbc1a781d10a4603040d0814d02722f441a58005211e401c0e582950c1618341c88101053e29520e5c00503a21cbc1a790070a4603045e8834b03960a6c4a4833915ea174411e8589237d0a6e1e985d0852b197c32a9365000a0744397834f200e12741a98523018206845e881f1004619841b28c0306160e14216829b059e2bd414a857885370a6c2bc8af486cb030414f837d15f20fec38c429f8cc210c419c8299053e00ac12a82ce83970d940e5449d83e2008c0e883790e2a3e94287834b209e29f219cc661012610c20e8c34b0e5e068431786610cbe195432d854d16ce0104a028fe7088e03046d78c0326ca07441938fb5059a058c1eb935108ee1704932802b0476463a0e8c25b17e2058e235816283430d3c1a5865f0caa1cbc09c8339034208b4175940508d2148c0e880c10e260562234c13902ae502402281248673198432d82130aae037ca04422d9fe2448c82941a1827218bc2448e3b10ba473408c85530aca0632011c6550696008c19c822d090e196c330834f000a068442e8103239a38ec23482f70dde1be48738799093a0e2c4668aaf107e164224ed0cb125d121e16d82dd05be37ec4e94469869611a42438a3888d315dc1a5800500462174081865b0caa19840d08339045a473471d912b0dde439c234849d155e16460b49129147e154e6fd8385129112760118487093a13663808a94893b16c454344878aee168401191cd10ba4eac242c3ab220d11a61a78661119a231c3cf85b111790e2e30c904a845b11a401185ff239a0e2c32d86550cbe198442e8e3b091220f424285691fea08b484c8523239a0e2c42e8fc326fa2f8c2ab83f3029a32fa242c5ff09121e7c73080f1277911a62af8aba8673008c4c59307132506868e6885d0206122431390b1246a50cc1f8838509864df42d98a5105b605342ab845903420bdc4c941a18dea1a0c19c416b8b662a7a020c1470aa1008e551834b069e001400a80230082198432d855103e2153432f865502d6189c8589235028e50141fa8c0517e216cc23388c7048628e20b5c34b069e001400a80230082198432d855103e206840b58469125e2664a2f87a10d96408c9e54469899228bc4c4824382d2043c52941a18696008c330865b0aa24f5c0d08139028e04d40a28b9b07a2090a1fdd13320ad090e32d86610a9a15442348b670696068418385530cb619842a6865f0caa1744121860b0c1a17fc60283f507de0e242b48ff5045a32fa1c4ce61047a15ea121c65b0cc2153457a823707f615e414d8295243e0b3a11bd3ab0711080e1fa8baa8343196c330854d1fce058e1fa83ef20262bd2020c6610cb615442a688c3131e010455784c915064f5c5484041821e28d431390b1246a3b440a6814702a20db44f593cb09860d8437b83f508fe32343a28a8307c61292011caa30cb601047688163004505ae46684c91179058e00a816315161324560416388d62a5a020c023000a0d2c2878015069e01041958a3d0a5a232c0b1896313d627a408781690902199c89541638c620d840b58a9b105e263441684cf02d21d2c0b190e9090e121411c82370ced05ae1b08087131e043c121408782d212040b140418a1e196c292836d0a8a423c296917d008224bc45589d312ee) (ReplayFast.packedGroup 6 0x232a043c005002a040c0b086612016087c0878087160a068457e4087843e043c00a8661020607cc8058161010e08e411a91190df241243cc871705c60c4c00a8851043a2c1c180c61b0b5218da171c10f141a0ac60fd837c847307cc11c82af8b6a46fa11cc21f021e040c11c429986ae0fea11cc661201608e42d48b1284731984805801504721c6489986370c362c4a11cc37d03f62c2210ec5b50439087e10f81030cc2402c0b08005069e0a6426382390a26239214cc015069e23ea13cd0cb0b4216a410e88f8843f05cc0b0421d8cbe19549d58d590abe4d9a0f9c16103e605ce7e381730f3107e6289915683e71984081900b02c20054002834f03e6515c2648afb11ce05a481d835702c107ce3308103201600141a78161098e132c4678acb034307ec129416182061984805834b069e2bca086c1fb0561021e00a834f0696021c0868161098e22d4087898082c30434330834b069e021c083801502c2043c957898082c3126c002834b069e005431888b5116621fc7e9848119120e5c7d1823514ba15642bc410d8cc20d2c1a780870206043480588b0821b19841a5834f010e041c30e8103002a00148058a5b14b207ec08686370a2619841a5834f010e041c2f1853b0e1a1dca086c087002a0d2c1a78661020e296c0fd87990e3e3662083c103115625dc087900b1465021e30e8015000a0d3c171808702c251840f983d90c721e3c3c687410df606841828107021e04344c787e91326262c24091ff251e3c2c1c18673132907ce1a78015010e0584a30800505c6187431c878f0f1a1e5c8ad87410df61d9418281a1020e043c0868991131e1fa44c48169090247fc80b845f28360cdc78583830a22145429e835f043e07e43b341a1869e232a0b0c015000a0d3c04381030696198480582fd153a2a6c46093570a260b2a043c35505c61874043915b1f3e506c0b0837920721c645be86ff0d6a0c0486c82af043a09e20b0c2e30c3a0d54318917703e20bf408181270656055a043c3551749008e4d9851313610056002834f004605840f9801505320684081885d06aa196c3308303137e224c4db8169010e4444287915b0aa21c5c1bd43038606149c388430383e20c0c2a8429983e6008c00a82e30cb619840b08005069e0a6423489bf112605a488887090e161b343d68391066a48e214cc1f3004600540d0c65b0cc216b430e8355289618dc0f8878d0aa23e94287908882c70d541718ba905ed005601181f30cb619841a5801502c2068414c84cf06da0d6423385a30a1e15342a881f1029a052c09f944b19c23f9c1f681628b47008c8cf81f2899f261c93a885f03e21bbc2a88fa52699058e0b18a4888cf008c0f9835902c20d2c14c81a106da0cac6e742998696008c0b081f3069e040c42e83590c420b3c14c930d0cd10d9638f909085330d6414c83038a1e467a167c9870cd622ea14cc6610cb615440f885dd289507ce01181a1069e001400a816103e60d2c4f141f386ae07cc2878303059e45ec4548a1d02d20a649d142cf86ae0c0c081885d059d0c0e4b5887d059625d2167c303021e0b3c50a8191117d0c0e4548239a11205cc3d641f386ae196c330855103e207cc081885d04720b3c45483fb0c32177442942cf821e282c129c1690e2108e6081885d0cb625d44b484c912ca4f5c4b341f3a79a119a0b0d2352162189c0d08023000a0d3c1a586610cb60584287854d0aa244c402081f107ea130c2498bf10b6607cc1ac83790e2e1c64824915b0dfe08e44e582dd15e60bda11cc62106b20b8c9ed8f9f22220c0c157821d0d3e2df20f9c9e31396283c4518243143105861a581a106da48d485886270c62008c00a852d069e198432f86550cb6058424d848910ba473489890bd07e24d64292852317c6163c7fc857d0b6603d417890150042085c0a684cf0aae1d443968c5b08de19fc36a82ad233e094c9cb8e7f1c961fd46b541618046467c0d0802306964dd41a581a106da008c91a80150a5a00141a7823902c21cbc0a1814f211e278c318836512d621f44b4816909020b3c6fe8ca109b607cc09787590d7a1d0c3a784a507c6134a11cc37f047225ac43e896902d2120426d85898eba1d6c38587ab0de108e616f8239113a282c0b4939505331c24385875b0f5a411426d4239821e229a0b0c34b0342278c01181a1069e05841b2887c82c30d2c0d0836d000a0d3c6ef8525211e36a403880230cc2196c0b4896b100e4f3489581f103ee45e437785571a6e0a641508c5b1f4a37646e38dbb1bae19b42208381056608e410d8160845b1494a2c41d18cc2196c22390588343068400a852d000a0d3c1a586610cb61cbc09c908f03a2126c42e91cd21320e14291822d22b23f0c1eb855707b21c041f98331042605342668b5f06e2030418e87490dae008403d857721761a442c48d4f208232a22c4cb991c4e0cbc708422d8cb6074484c8523239a0e1442e81190c5e38ec244834b000a0d3c397908f02723b440d0865f0caa0f444da802b00f602b405b85770bae0dc460b860d045a151423b930728820c2c7df9408845b198432d8557029a0c74a4e86ba83a3074432d8ed10342008c002834f045a143c89c87170e2a41248ad8fa52112226c293c905089705a42c4422d8342008c1ab872f0cb63b440e88139000a0d3c330854d16ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd7e1af902524a50d7e32d876f02d216cc32d8ed122561bbc8738689143d0cde0fc82e5002a198432d8103021e402c19b876f0b662c1219bc6610206402c17281f9021e087c19981690cb607ec19b85b31da209dc50743378cb61dba19acb5b2866130a199c65b0c5619142d9834b14ed0b96315834b0cb60b9432285b313050b9632d82e513260c0e2d9876e85cb0d3c00a81f90cb6087c0b4862b0c8a16cc44682771da225ba13cca51284e163c8848e471c9e099c0a78ca684ef0d543818688843f001432d821f0ede16cc554421f8cb607e400a80050696198410f8ed10ede16cc58b81fb14ce286494093cd26062bf210fc65b0ede16cc4dd421d8cc2197c32a82e283f307e41a78087120907e632d876f0b660d3c48041638912058a0ecc61d2095058e25682a12861021e0fc821f010e09dc2d581f9043e021c1a786610cbe19540ec827902c608748a282e506031e7c14a42e589121f0c1728898843b07e4043821f04f244ac37b86cd03b200141a7821d1aae0c0a10ec08703f2076413c834f25a6087c0b1912b0df21e643e288cf113a23a410e830111d50c0e969912b20921c5c18988e484f307640fc808704f24b4c54384d9153d0b96a1882cb095a0e144da937c84f307640fc80870cc209e4244879f261629fa13cd2d3154507660fc821f05be021c00a8005069e19841818279150a2a9c46288350f3e05a454e848105ca27b489582430dde1bdc81590e70d9a1d1462584db0666067c252843f03b20d7c0638c2085cb005410f883903f2021c10e8ab30c360b7c2d4904a84f30c0c00a81f9043e021c002912b0df21e64172827902d22b4c42c8163142e08741808b1884f307e4043821f22561be43cc8303002a0d3c46887c902c609e445042e583f2021c172821e860707e410f8087002a00141a78ab111ee2c5c0b482e5a25608e637790e72745087e1a5801514e20d2c1a781f9010e087c1728239098e22c40fd830324ea2762181c2e5069e0d2c10f808703f208e426388b10606297c30d85a924e10c0e1a5821f010e07e41a7801505ca08e4263881b148218c410e8a5c84730d3c1a59287116207ec11c42e5843e0d2c0fc808725a628ca150c38526f9087e1a581f9010e087c15082e52386274a172c34b010e07e432a8661043e0a8440a82e51476186c4068487201604640908e6114710b9632a865f0cc20d2c10f881505c712244da82cb8912402c883838509590a862658a2f0e0228c210fc34b069e07e404386610cbe195410f82a1099622b438088ae85431ef4244900b023204842568fc70f1e412417b82db05ba481c44a862f2862154c5b4937d1cc20a563808af4843f07e404381fb043e08e61be8b830e2e17a473d421f8696132c10f88170e02206210fc66120160d2c2658119091212b402981fb03f2021c32a927506fa1c5c38c904922660bdc16d8c13043e1e7c1808a74843f014c4ea8295148d07e60438015000a0d2c330865f0caa07e410f898112ee25fc11c897d0912402c25682a1099625e4380897a854307ec150837924ce1c744b08765059650c2150c7e706a60a841ac89608597143c982423983f6131c3b6908c843f07e400a8005069e18c4043834b0cc2087c4dc823913660b2c171873f0f1a20244cd89c11ab20b92171c66106960d3c0028015010e07e410f8239059626e44d981692056312c20282e30f1e1b240cf807f086626a2171c3030c62266c171430387a20b9618089c2859726e44d9848102d218c41cb84a50e7e1d1c81586cf1896136c0cf84050a1e01fc4d4843105960b940c58dad1336132417983fd190d0b9624a81351f890b8e995863a85973b0424a80f11f8908e60fc8015000a087c4dc81691322198432f86550912402c2568239174a456c3ab941b066625b42f784f71fc908e63f9835306aa0a844b6421f83f200141a78631010e087c4c781fb04720b2c287849c85971224a18896b06aa40e4a259267024e168426584c3133a0bfc4dd423983f2001410f898f03f600541728a6c843f07e40438169043e07ec2898239131a131c99d4239810e07e410f851303f61fac330865f0caa122480584ad04720d4c150836112c50a8609084890c5e154c1c2860d11b2441a11cc2cb03f1087e3d086cb0d9e1b343a187730e3a087c189898d0a2614e42659334843f131c40441f9802a0d3c44581f90996131c44188870e0222120fcc34f000a222400a888b069608e443f41739f7e50520b0c0db0d65021e0438173002a18c40f9899b000a0d3c0b082a103f2087c4d942a1931e0c0c4dc41f9802a18c40f9808702e6266c1a78161054222040fc888a8543005431881f3010e05cc4cd81610cc205a4171899f0b6218ec3c787410eae47fc6258397080a26a44e0843305424aaa171c16102d2005431881f3010e05cc4cd82e2860b1d5c8c0423983f222020b9c1f3002a00141a7808702c205cc11c82e59372131c4d842398472131c4c6888706ae008c165423993221fc444587ef02d20d5c165851b0a320f444e185a91f52432c1fd85cf0f1e07dc87d82e482e700540438161047205cc4c84239810e0584002834f0472263c181cbc9111108e60028161010e07cc10f834f047222040b482e3989a460211cc1f902c1087e4d881f9131907ce3309302810f040c330900b010e2a8c1a78087021e) (ReplayFast.packedGroup 6 0x42f46df84ae810f025495b4023a616182c800401582be17ca002c1f9069e021c4828015010e00140fc8107004605ac1a581a114e619840cd8b0b043a040c10f421d963a05a416782391449066e0cd8b1c8343021c00281f9020e008c1a581fb0342090c8d4821c84870d2c1218169010e07e453e42438046068408381fb010e00140fc834b21ea1b2c36390232056460410ed3cb14d5068610e81a10cc2402c081834b03f2021c083802302d608e413c41a18cc205ac0fc810703f6021c002802305be06845928239143a188c1288355060908e618081628343008c0d08106843b041c0fd8087000a07e4011834b1606094c53141f9820e008c0b5834b0cc2197c32a865b03f2087411c829f03f6090c1728a5f1da2276416e862304a20d64182cfe306f10b960118107043a08e40d0829e848707ec12181fb2352043c0fd885f1da23d0c95d429f820e0d3c32d834b02d63b44172829f113242bc451429f860a0be414f430591a642bc47f42e58cb63b4411c8107043a0d3c32a865f0cc20d2c0b581f905ca1314182876b20990c1610e84c5047212041ec865b0ede3b441a7834b02d6008c3a091ff072e16f445c904905be446411a85790ab21e1c453862312050b9647588b105f2227211cc107000a0d3c32d834b02d608e445988f31da20be444f4239843a196c32a865f0cc20d2c0b581f9020e001411c8a5915fe07ec32d8ed105ca282a11cc21d020e07ec002865b0696008c0878ed1279a4a044ed421d800a00541a7865b0caa197c330834b02d607e40838023043a2c6453288ef15f64f2c37786fb23363b4450b421d8cb6195432f866103f2087445a8a5b14de043c768901113ba0bdc37786fb1c81087632d821d11f23b4417c88a0843b196c0b4819b160e3b4450693e70e0e1bfc8cd419b82d208e49e54107804605ac0438015000a0d3c1a586610cbe195432d8107146e2a9c4628ab702d207e454e93cb021e120437786f720561b343a28c4b18be1294202807f072e10cc5494107820e001432d86550cbe19841a5834f02d6021c55781f9153628d455588c300463b444f5862327961bbc37d83611dbd041e0438ac10cb6195432f86610696021c0b5810703f23c2432d86550cbe19841a5834f010e05ac083819b03f228cc0b48aa1004627a4311821d22521c1c37f8ede843b05ac083865b0caa197c330834b03f24d5a0cdc8cd03f22302083c015069e008c1a5865b020e13140cd821d03e6104c85788c6843b28bc8578a3883e705a412193cb0a624bcc377419b8936021c00a8005069e24bc466816926a644843e58758820f008c0b58087000a0d3c1a5819b020e24bc0b488cc820f196c1a7800502d6008c330834b020e021c0cd81691195041e76881068337126c330865b060a1bf40cd8ed1061224ba0cdc481020e0b7c471810f0222042428988c9112e1efc89086230eb21da4128855d0ab62e7a083c8ab020e066c3f18808804705ac00a8005069e0d2c330865f0caa196c0f981f9004626344c7899104ee264c857898908be131410e8feb22410876289898e8047196c32a865f0cc20d2c1a7816b03e607e400a800500460cca0fcc1f90edd008e32d8ed1004507e6768862717de08749ac833480470cdc011871706fa0ddc0fd835512d9008e8ad8023137225b40b48688804707ec1be87190e3a1bfc3b2835f215e07e422f8c0d0a761314011435f92de466c4e441f9933a05a40fc4337930225f40fd8983215e35f44bc433587e24df2199c34b069e21fc0b5888f03e6196c768887d05f30d545eb919a85cb0d548c8919a84ef263c440816912ed07e644181fb03f108763138489066907e64bc898904ee25920f9c015000a0d3c043834b0cc207cc4c38893137e05a44cc89c703f607e43b5853b08b2117c4d289af0e0226dc240875500fe3eec4e641f9930e224c4df81691332271c0fd86c90eae0e448908103201626da0f9c015010e00144df8513138d05ae0438015000a05ac0f989c7137e144c043816b069607cc4c381f9000a26fc0b48999002a271c0fd821d1a56426a10ec98706ae26620f9c015010e0d3c002816b03f207cc4978aaf02d20874a2f8aa526a644843ac90230e860be4404823515020abc55e421d810e05ac0f98abd260e2a620f9c015010e05ac0fc834b03e60b94539821d04f349dc4f2421d869605ac04382e5104e087413c42e584f207cc00a8087000a05ac0fc914510ce2c740b482cf043a2892167c85f20621a2213cc1f3002a021c002816b03f20d2c13c8a7314d6298c0fd91a709021d0440484a5098a0e5c5258d5914f109e689586ef2092439c38b93a302d20c4c58e41f3802a021c1a7800502d607e41a586610206043c10f81fb03e60b3c2258710843f402c585416b83f218ac00a80050cc2196c10f82e5066605ac32285b304f20cdc081810f20162c14330801503f2087c17283330cb605ac00281a104f10cde0b4835e84f318ac32285b302d2491413c912b0dde1bdc81586cd0f42067c03f8ab122fa14c489084db09ba11fc2028a9f286640542618fc9086109e6081810f20162a7a0b5c33305ca07e410f8005069e0d2c330865f0caa196c19b82790206043c805816b0edd09e60b48ed111c644ac37790e722524d5c8be876f0b6618ac244827920150cde10f81f9066605a41728015066e)) (q (ReplayFast.packedGroup 6 0x1ba62b783828d2b009c00e86948db7097c15e82a28d7702c405f84788d3f441c90d46958aee16846d191868ceb0ecc33a4689822e4dc233fc62f277d19de31784890be519d62d093b50aee404c305856306a919ce0ac816102ad087e2b0821e8cdb0f2c5f8842e8cd702cc48545b18b62119a333c2e7222a1e6a31cc909128a4b644a94633a66643422fcc04f038517ce30b86110ca612ba2f6d1cb051517a61b38369018112d6283848d091e441c1dd84b4859f0a8c16782a68bc710b469184308b9f38ec1e291cc848f122c12345b1a5c6466222bc457058203022d5c2eb27710ce619c91188b5305ec12942478c2e193412345a3812610d22cec5dd261d166628790988b2b147c3c445838a06155a2aec34f0ab7025428581be8aa7144c4224551821e412a29ec2a71fea0b3a29dd28d064d06760ce84de8a4f02c47eb4515a5ba431a27bc34f09ed14465a282a289ef025415444d99f0e3dec26b8e6c899f16fc2ba44b3a08614f2258c3a727bd12960708674893b09649a5449985ba040c8254497996233a42998ce4890f09442d3858288d332bc0cb8d6688cf0d348e4444b89aa05ba209c5ad0c321a021c4c3530f350dee2f48c7483b30b740ec4375869e02541554337869e4b9a180cbb120810b0e2dc83b30c8a196485542798c2e489c25487f684e3158c110857484cb4944152425d808a01aa0fcc1f9032a064c6da41f9800206446ad41b980f2497a032c6a1049e04b4132933f00ca2d549098f1c80cb04b4132824f267e053c0a88e6703f2006c00c90b700ca183c138907b281e097415280bb092212dc13c905f03720cac858837b16a60cda138c06503f2006c85b814902a2053c17e83290586399c2cd812d04ca093c99f86a124260a94180905b096e09c41ba849f12890b0e161800516ad09c6000806f04e237846fc8da11b72110c15c80c70cf10b0e5ab8e6705850dd66c58ea30d2a38aa138ce371d4e365434a8df6831711349c24065849e0194138818b207e503c185859884e3167432d86550b321914185832a8317399c0968265049e0aa499f895a80cb07e400d90b700ca006400b8e6702a2053c0968265049e4cfc32f85fb0cba070c138837505520d040c592b707110dd67338b570cbe0b0e09686a1055509c632e85fb0cbe09c4161940f06ea34a42779399245d0dd6226945b27e509c61a08d2925921e2c28f8fdb086907e67338149029e16740968265049e01ac05680b301be03741388025092a07e485b8949270e305c2cc865d055610d41ba803d184d09c6132814f00d6037c12780dd015e02c40568e6702a204b4015822b0452096413884130c9a2f4c2cc4413854a166c99f9007085e112c2cc865f0cba47f4209444b8e660182209c1b907130dd45b1887886eb24c45c6427184520a9412c859d267e17e424884b70a9e09c45a6837506e62f2a1bac54f054a0dd419b837b854a21b443c435f887a110c2208f88866f243c74e87ae84e306e40dd905e84cb093c096804907e60e14132806b0166053c19b83d684cb0e141f9804904e209941af825900d602b4099802a86bf0fcc83d827106be09961f9804928920e14127812d07ae130425c80b9017e050409c82651a4e44bc82a427187e601241c2824f025a09c483d837b26fa0f5c7dc83cb170202e405f80bd04ca00941158d270ff2122426183730c4e52dc1c4814b17c2104c1dc8ad91ebe3d1c3328f6088272e4c9d58e8712aa256448b884f12410e2681a885d12e6055a1bdc3f304e241ec1afc049049e04b4a3e8385061216742cd944909120cdc08c835f20aa00ac03d8077054a1f821afc73328690cde18491b1237e0f1219ac00505550c268df83c684e301241f9806b070a0fcc3178049289202b4059894907ae0c8412c859504e104b60238221288e04b403581f9015a02c405987810c5a093c2ca8335070a252401581330db60e0c8519072860338cc7528d910d2a37ca138d0a30705072e0e481d51d3104b6127812d029e0dec09383f304420cdc90f938106bd04c61a58340825b0c24110830126da45b490f804704be02c412280b705fa4e04902837b024e0fcc1ec82350496017c11f879d07ee4d1c1af9417071205440e58fe701d251c409686b50ffa19ec13884131e4a3a3c7838f3103aa033c03984390261104e7c18df11f1a00fc24f839f87020e7a138d09304e23cdc79794951e5109c631982708613104c180921f008e088412f80b1048a08fc8b682ad016e0bf49c0920506f6049c1f9879d07ee0d7ca0b838902a2072c7f3947106123ccc9ff8e8a88270c04110936d240a3cfa1c8c48f09650e0e60193ba86f70fcc110824f06f60cd41108047243e097c0998245016e3984a0b437b849e0c0411092051c2e0c04110920526da38641fb85e11c250d7e9d8941686ab441c25843498c9a184424c849700550cde1f98221066b011c122855f282d0c2603980751e190c0618083088667011c1224309808e2082180c3f31ab1066e59f80bf0335010627c866f092248d4313851f0082130a172d1f91d8215e2167c04d04890a7e2dc878484f317b41a441838306094e24c8100849f0fe4a42858f00524204058825e848702bc05e847a8473185c5e7421fa6fa3f9a10ec4c9098e24d20fcc24f00d506861b693232141066e072847a82d72db4930410789d2) (ReplayFast.packedGroup 6 0xedc1d28949035e125409981750d8106be6d183f1275504ce317813b092a380202bc5790ac617fc306860b069e015c73081330d820c9c0d793890551133e11690350c62070c2d6822d0ce225041a78515108a18ec3c78741099e0e5c95544cf95c647fc57541c380ce08b42678941069e20a40e185050bf218dc047c5790ac617fc306860b069e015c730811702664de443f4057811e047402b463790721b6a2fcc34f1052083c1db83f10aea39841f9868883870d34282820f0bf218dc2bc8e61023a070a31bc2e7076e368c73088390e1917e61a682e702f2045c0998fad0201138608e85f8899f019c31884ce83870d3439881c302f2023c7304355809620d2116c22d06aa0ecc244879f0cc215e42b18561104a25021aac06710ba08b2129c48906a908b643e822d0c62019c4a086190b5a001431b878f0f1a3e944228ae315ee044c3a090490ce2185427082530a1a221489a86050af1094e09c80050c5e19343c491351b7e094c2bc860d0ac61b6c42f879a84a70e5c1db83f125961fc42ba810300f618341298e6089c304e431782e718d214343c484e12316217e1a9885e845b019c4a080050c5e04e44408ae315ee22142bc860b0c1a158c36d822d10ff21fc19348858b5a186c31b878f0e82412408983972596220e08788e09103019c4a080050b5a199c1a98af70c3618dc3c68fa510bd133e42784ce90ff4e2484a82a290fb16b457181130c6a23820c6c60b0c0a06321ffc57907fe15d2433c12502b9217e9308af690bb50c409c937d043e0eac2bc4859a44e0b92429c2e916dd2146244862f02723802427c139043d1bf65a586fc8c6b043c3fd92490c6920961da882506a9211656384cb15e120fe15b920a8c5718ac3bb483da30a036c0ab4839a2da095428848358fe22d7c058828c8a7714ec8c548318cc6070c1078670905f45b489f482d899247fa415c1d71359209e59f84ed26b90d2673083488f7301ec03b80ad016e1ee2412c07b0fe120862378815188a160a40dc6bb167d20665a6928d09850d1e1a38186902f3fd460342d9809a0b62043c50b010d20562378fe8902745bc219481188be236a2abcb6116f2155a406c02b181603c426148099d72518a403c34103ca4012400d45d04291306260815a8fff1ffc1b0835914611ffe4eb835713cd1fe695e84328fe702fc95a44938926495a3f8cb1105451fbe9ab835706b227623f6cf9d15911fae9be94048fd3529415247bd8ca6193403094350f791f9e2e886e28fc70af48ba47c989ae34121f3c7e30f920fb41f083e719f111a62348c8a8fc71f243f183e307b6342a3f1ccff07d23e023e8c027078d1f263e487d107ba0f7c68747d19a0e0f947c947cba6120184852907125a91f267c28f7d07d633ea3e3cedd234a3ada3e2c053078d1ef621a8418840b032c102461d81c611e22cac62f0272165228ac64d09fe44d21dcd0d70aca4d52091c37509ee0aeca52410d82f600aa033c06713e61454453810d022616b4865878f2092456c3cc871f0aa2278c3a083b90c32204430e93071426043c96b904b25960bec26482db072e08d44fd891b0906140c1a585790b26158c2b080930056401c09192ce8aa34e8c8b9912a821b18740338a230a2a229c4f9811325b2284c08684cb0e0227ea28ac0670a2a0ee481a8a130c3a083c089891b0aa2431c4fd810325c918760338a068a2b019c48d8067140e288c81a8a13098e27cc2d681130c764a1c3cc81030e3e14522a8c46b25490ee6514806780ce0ee4496449980f60d9603b87ec80cf18742d683650932044c03387bd096a0b7430e85ad0aa2232a3dec11305ba019c24c861d0b5a412c3de8901021e2c3a3dec61d0b5a044c16e904b020646c22a8c5511545126603387bd0c3a16b431b878f2092126408947bd8f8a18742d686370f1e41243de47c580ce2384578861d152e16b4938449991c24f8c571406780ce0ee630e85ad06cb18dc1b2879880cf18742d68067041e0ee454b40678b5a40d45518ab5098e187431a8a97069e02547128abb09022ab43188066877312648634391987e0ee446b823d07211f0e03d807705511f067338cc880cf142c002864d0ce244d202bc06700ad1efe7338c11055512d642588d7096a4c2a176c34b05da0a0c802834717411ef642e92fd0225126624c81128f774f8c08947af875227423d5c55f17991e9e2b891aa8f430dd425284f68f170aa495482aa8f0f46ac522935c81130224060476d818a1db210fc55f043d1d6e010875a83ff0f640ff47818df63f7224ec56709391496292932085ff16e417f46fb8ac21bea3bed0cf003248dc32a86530c9e1934021804526c11dde327927e8ee7016c9c5476d80764fba3b5c1d328051da615e90188eb7006c6934755839a347a007c1cd001d1d46326937283ff0fac0ff474da64e4fea10ec21d12750d161a28bb48e8f4c9c998421d9266087426589428e8b00740498053256d1cfe02983c88e6718445b484a927911cbe27c850315d51c4e32d82a285b30a7416c471184722bd2386c28304651c265878b2b25b22402177c15d01e2056a091c123273242820c1c2ef03051c1e30c86688e0715942cf46fd87564d8a37dc3a920251bd608e81588db745b436d46f180563984601467f892a19fa375c1330b53045c2d4469f891e1a7a34ac0290d29))) (q (q (ReplayFast.packedGroup 6 0x3bba2adc6870d7d115621e843b1dde4f1c77542bb977a48fa06bc1db09aa13ac8dc8ee4815b180c05680b301ae02c415d8e7d227a3b5a15dc455199200bc77480d70c020aec773853508021a3434986970e7a180415d8ee7018602bc8f4808308c6370421c855a8acf3b9426a84390ace46e22f6c4bd1c15035e15d8ee71dd6035c2978ee881af3bac06b8d690bda0aec773843b0c02030c31e873908c518f6300868f2081180e6b480d781ae3b5a300c2bb1dce3ba41f485ed88aa33222adc31f1dc9115606e8ed6863f063c0c98e4901e647ea15dc0e51dad0a5e5c78b8d0cc509d630a8fb08383070413a8c52851f18a418f417d91024eac2dc933c82ef167c22a81c4821b04dc94540398c0a499404380390aea404c1d7810d21b6399c145410d8caa043403592630162290c153410d8c9a401c2f640398ca605dc01c828f0ae20a5c08684348073193c0bb9251010e195432686050af20ebc1d487bf0d461adc35c805d02fa0aac35291cb0072107494b877116722cf40e9883e82fb0a4c14541778c0a19543268177055215e415181291822472a0bbc6530c9a15c40bb9007086505de04381770c9a194c2b89007085905de86d810d90ea0a2a043c615069e025404390c70ab603cc08691711f6606bc421938f210602ec05e87bd051a223a086c087218e0d3c2ad80f300f2025408684f7117a0ea483f9007204d04360868651010e431c1a7855b01e601e404a861502ee22f41d4907f204e45bc19f929521d905de04390c7069e156c079807906ea05f499b8e610af20ea4015828302ed05f61ba82bb069e021c2ad810d0ca218540be8827294904363288087218e0d3c2ad80f300f2185430086030bfe499408687810af218f41d792070b7d05de8b5905e821b043404390c7069e156c0798079012a22f41d4907f204e05dc94a905e82ef021c863834f0ab603cc03c88bd0df618f404a907f021a05dc45f8670821b17fc9328603010e431c1a7855b01e601e404a84f71b4a08ec45e916b0f0e41fc59f889b20bd021e04a850b069e081c043925d2356350c45683a90ce607043d0823b117a05e40bd810d254e02fc7e78da48ce7021c8d583a90a1622b408b86c0810f083c33987a711c61e9c10786732756021c44246738a16327a043c7a7012a142c1a78117038203e40bc817b0f16021c1d78673041e142c64f8095069e05340e087a1117a236c0bd8179010e0ebc942819b017e4ea46d248e38f42236e04a850b069e15c445e8ff7010d1e9e10780950a160d3c30a80270df60ea42b0907f204e15e4222887511b63ec43d3867091b7193c9b0814d0dcd1e9e2dc92850f4e1e82360c8bd0f410436360907f0219005600a8103175244aa00ac50b012a0d3c86381c103e20052232c357012a44e438b904922b644ac94d912881231194048878691b3032c5c841018c16183408048d789ae1daa467c49f1d19233600e88c30c9e22a42028b429187193c733806b0166037c83787bc9183189498b46f18c2a1bc245fc28105064cdc23787868df31c7c37c870b0aa122f611e823b005503ee11280fa9133226445dcf2319aa09ac76c48b781aa4b5245ac2a905560aec5a448b38cb60b4c8b5867d055122c602a804f0f1522be0dd8288915b01dc03e8430915712dc7fc48a986da0182450c6151f5d12ee25d84b71fe9148636f852123711b7e21c86de913f430415f8bbe913b4e9c8c547d180321f4244dc2bf02612266234806c912f190c2bd489585d64082449c5bb1666152a447cb3f1b49086610c84729117220424790be891b0a0c246483585ca20d444544a58552129415541f983f2390c0fc8d4b1b55223662282aa911719cc2bc4887a2da4e041a04485890a12b2442d3ab005608f43c0481190222342440c563047615e2247c60b1696123a43fce67085d21f67fa87f090f70f3488345ab8c5e16aa34fc5010d3e123c1d584ac90bf1404165485d809a4baa429c02300ad2116809857500aa0e0a421c50b22c120f61d483bd129118b62e890931e8116261ab85130c5a05a42c44591920a043c58a4153850a02e405b80b500fa01e476886510cb2196c0a9881f0b211fe604680e68c671fe4239431d8c52184c319831c8fe3453c3f848399cce1acc06f8434906b20f40ac4829850650ea412c1e11c01164e380850702c50ec604983b10b2517361e685cc8f73183c1c147ab8a0a4d02398c049078d0246285809124d11c3608b81bc8d834acc82f46bf8fee19fe014926e8c774b6c089462d82d246022fcc87b0c6a251a2b3c72118b914563c787992092456c38f855089e709444e44351800a0d421aac3550f15133e444909d110d124e30984928963009c33f448d8ace214a245c48d09610bfe17f82c2855f193480380610c9e0afc9d6422d85d213ca0e1c1c7108505d626486348157015c57a408f97d22fca02bc06700ae25040ba86150abe2d2c2bc83ab011e1ee49c68949055e15d497f87ab000a01843df90650d7e40d40558c31214905d60ba80570abe25042bc82af000a4cf43c5804f172d06be1a7851482eb015c2af89410af20abc2ba80670c5a185432782e706962fd439987bf009e0aa415584a526d1023e32687cf09164d5202bc22d12820d3c2678067110205d431b87b900ae023a0bac22d12820d3c03384cf0f72070c31886710a2a) (ReplayFast.packedGroup 6 0xe7c73e80d7199200bc0628003031e14b45e087f4873f083c00142059dce33240ccc3e91dd1035e30182050006035c77180ad03e2153c1f984bd0331081606b8ee3034702b41fe81410296066206bc0d7018a031c3018cc881af035c774411f888e44ea06bc0d71c16047c35f8e49000614b41f190410d221aa43fa8654823f068c73e80d71c1600ec0c780030a5a020c34d86a90402073416a40d78076063c882818f000614b47fe86a916fa38f472481a31cf9000e77482051ad2047c00184bf0006050406b82051ad23324771818f036239f468e82d4840b000c0a0820519920f64179431f855a0302001c003040a0fd4774831f008a014465f431f863e08141fb8002863f382c10283d9023e332418f83630d1642ec5be839e86c7332482093fd197e436c6b4431f81ae3b8c01a820507b2063c3b68d69036206a473e8e491762100206bc00307de0812001cee71dd2035c29a8e7d027e382c77380d71dd214d473e845d0005035e773831f027e382c06b84391dca01f422a8ed681af0c7c001c0031dd6078406b8ee31dce081405683f107e6114c7768cc90aee033406082ad0ce90c7e06b8ee3040a0fcc7738e7d019e000c77580d71dc608141ec8cc90a3a0d8c6b490410ace056c34981eb0e7a0c7c2f6d10b1dc90d8e06780ad16be1084772843908c61ce4347942906c514766648ee71cfa3ba410283d9031e159c6b481a91c92071c5d186d5218614743394567819e00bc5ed451d80060b5625e8eea8007035c7718ee91dce08142b3818f0006382c0a08cc905aa147473e42d580060b5228ec52f07b24fb436a872d09a616b432440038ace063c773843b1dd214bc06b8ee3040a0f640eb86a5199217b485d851d21de39f40018d1a8d4b035c77183f30409159e773843b1dd214bc06b8ee3040a159c73e813f1c1614742f6c3d90bda19261f88eec8a3b075c85d875f16fa147472484d503b517b629787490b0316b4269456781ae3b8c102856703e20fcc0ad45679dce033c21d8ee90a5e08141ec81411992118c06787390d1e4104a148d6906c73aac097d0db1dad035e7748ee7040a0f6406b8eeb0a5e10ec2b38e7d025e382c0a08cc9057752aca27412f839a033c21d852f0b02147426a812f1c922df435e81e58e7a118a097c0f30576061c23181e50e721dcc77090c306c604ba15dc18f03520aec6b44581819e1c9439d84628acf3b9c06b8eeb08763ba4297813f1c16159c0eb8e4903b6135428e814b0ec63324347944e8acf3b9c09f8e0b16fa3ff4348944f0217052c66440d7821639f40a5810b1cfa12f47058ee71992513c34590bb0e42035c31e410b8bda3b9c7748535019e08141ec810b0b02392407981e72476159c0c345819dce08142c08cc91dd214d41ec8b7d0d7a1d3c1fc84d30c6716b4776410b83923b9c774818f17461b4c34b923f1ad206a40858e488b03049c0f8843780be056a205d0b5197d0eb616b8ed6840b0eb4102821d8b82484c7764205823e0eb4774821d040a0eb43c58ee31dd233241f192ab05e635a414e8ed6875b0eb43188ee9040a3b8c0568fdb1dce0f6c3c58cc9289e1a2c34890bb0dae134c29a84bd1cfa382c0f08b7d042a068c72443ad8c6202b48be86270cb2196c1d6825d84ba33221d6ceeb1dd2081477180ad17fa2ffc01a83e3075a39f4205852f1dce18cc12181b116fd102e7748eeb040a3b8c01a83e3075a39f4269813f0e92382c3c490bb0d490eb6298911308010e7e9278e4885ab04fc705420580a6047c5fe8bff16ea0e7c72482051d8203d40788e0b05aa157c93e42d5870a0f2c1eb937d1dca10dc7758b7d09ae1ad43fe840a840b047c029838507862dd42858c9f022e047c0298b75070a0f0c056802b1cc201ac04383ad1d661d6c77480ad05aa02fc1028be2875b0e140568167230a4ff416a80bf058219221cfcee9023e014c5ba807901e63984172811f00a62dd41c283c30a1606a404391df040b230410e4199a30a056a08fc10309360eb47738ee9073e081470586c10f4e33240668581023e056c4cf88d103e213343a486d721761a445be9041285249540cc45818d6e0e1425584a9075a3b9c3d38cc9019a3ba41cf82051c161b045fe8bff0a6a14bc73e8eeb08a64df47ff87bf1c922df47fe8691208250a46b48eab00ee12ec2c047bf80a601e40d180f3241242f235bc7a719920eb47738ee9073e081470586c109363b8c84e944f0d1642ec3df85350d6d1efea10944e8f4f0e7c3c5c0ad04b91b0605683db07d23b8c664805300d51afe0a08cc8840b05046648ee9075a3b9c1f480cd073e126c25e8eeb0a5e133409f81390e5a1b5c4cf8e7d13ee1b5434881cd28522eb410246b79cfa1a965be81db1c9119d664c8e490346492a32ac13f1cf90e7e1d6839f0ca919ce5be8e0a873f1c041ec8ee709360fe41f88cc91dc6427401a944f20121a34772867b073d19561ec8ee9075a3b9c24d80ad1dda15dc08f870116be35a41e691070caa1b5c34890411992052c73e85350cea2bba32acbfd17fe1334268852f015612ec7754429a89e0e0461b43ad875a11cc32a86731dca0f64771838109362fbc2148d6900760e6c395869320821a8e1fb8cc88ce70eb4056844508f119561d680ad11210eb60568447075a471231ecb7d1c91180e0a58e7c858f0b1c76946018bc2)) (q (ReplayFast.packedGroup 6 0x382c72481cf1065076e22684768347068c77241ab889a3b920d1cee903463b9c2978cc907d210ec0018dc10062018c0f2869283473ba466480ad088a068c23c80031b8200c4056841f083a35a477183e30ae6063c0cb81951cfa492c72441a98cca3bba0d1ccc9015a068c1f785c8834714b477480031b8200c477183e3093e23f20ccc38723da4022008c0110006370401b8ee71dd243fc6648171815a51d2008cee71dc600441ed8ee880233b9c77180031b823ba491f86990d5e032424f8b8900221a720abc4bd02ad04a60018dc1006e15ca078c421015a30c400191e7015a108461880f109fe04a2078c0ad000603c40278421070e0f2403e8c3122be05c4094800309221dfc27888bd1cc206941ff815c82e31084a0340f1884230c48f3909680930f640568049230a03c2024c3d9070e02b40b8900909ca01242e48ee6809311641ec8003040a402c02483c282e30f64056841d230a0812085c06f0006370405680eb03ae421c8f882ad0d6a06e434b91e91cf903c666480f107b2042c20e820482170f2c1c380ad20124e94906889107860f0477380552822015c3f640f187b202b477483e91dce3edc20e84eb274a11d206bd28d240636c2052c0031b8206440768ee9014a2e2466480d71dc503be05690b9088a000c6e086c3081a3b5c33e82bf2065035e1c3804907fa47ba052c05b27da0b5202dc1f10006055a025c577015a178476b80a51ddd001ea278b650dbd000e00180d7000e012c70580f101de3b9c8e68141199206ac02d40ef800e000c08591cd0096382c07880071dc63ba40a08cc907c603ba085c4470096382c0038ee31dd2000c29686910dae042c0b8814119920f8c2698633000e3b8c77480d70096382c00191cd028233241f183d701e2161c8fc857915b505c600380d700060e3c85f829a82170fdc66480ad01ae000c2358b5f1ad2031402c86910d521a2c0258e0b0a5a04fc73e87f51c924a342e382ad097a3bac085832509da3b92085c04b1c16000c07881e32872035c946846b259213ba025c0d717fa2ffc025802701ea03dc0798e49021605c40cc8ee703462ec41b141a3888e0fd47fc419982e2332402580f31c92001c7718bb1289d05c6025817103320fe47768003021603cc7248ee90a5a2df435e874f0b0106660568003000e035c0798027033235a49d28b5f200e1d4a0b8c003009603dc08580f5004e2ff45ff844707ee3fe491a8eed0b5a2b82085c0f701ea009c0038ee31dd22ff45ff83d907b60f840b8404b800e3b8c77480ad00960f641f1825c8097049c00380d70006012c21b8cc9008a473a025c04b1c923ba4001852d16fa1af47fe874f0d22133424d810b01df035c820805ba78635a2025c05b000e3b8c0d18eeb03ae06a40a58cc900963b9c21d80ee8097035c5bb800703b642740a58cc9065a135405684470372049415680030a5a012c0288d691d5601bc82080c50d162b54372844321ba0b1c77741a98346049c00180ad0a9e056c0228b3a834701e4093805b000e3b8c06b80ad08a6079c91d8ba101823b9426a82ad00ea068c73e815b0392011403583f71dce10e406791508347001c77180030a5a15140a58ee70a42332201ac0350801001e77480d7000614b40d4800719920fcc0a58ec10282126c70581a31dce153c36084cd0e92149428f90bb174218f20d1c00703463322003c1a901ae000c0038ee707de48d476084a905764c2c10e42bb87de111c0568476800f001c6b481a903573ba41f490410d261cf434886a9018a035c001852d08c610ec21c8eeb1dca48ec03e8e491dae1fd422a8e7c800f3ba406b80ad16be316c2108ee71dca10e415d8cc9019a0fa40d587390e6e1a3c3fe8063000e102215dc053015a176a0d4c0d7000614b405680e901e203cc7058e4900b601c40e781a91ad22d7c62d8ee7036243bc35e873d0356461466441ab81ae316c77380ad16be3ba4001852d019a0fa40d541b188423b9421c83d907e60fc46648eed019a06ac39a86dd055a102c8d941a981e2382c0798e49070a06641ec83f3060233220ccc0f11c1603cc72481cf01ee03d40748ee9000614b45fe8bff21de430c7fe86d50d221fd473e814b199241041f483ed02e33b9c77684471ff103be001852d0575035e774800301ae35a40b881991dc603bc77381b11cfa06a472481c70a5a063c06782010db21cf41ed846308724b24772417183323b8c0778ee701ae35a40d88e7d035239240e380030a5a063c06782010daa1a3ca278cc90db21cf436990a71dd2153c3a983db08c610f47778bb708a23b84769832f02e2135480340ef83323b8c06b8d69036239f40d48e49038e000c0c7852d01de332401a80cb04021b543478063073f0f8c77440ef81ae35a40d48e49036a063c00180ad088e0fdc0a08e0b08ee03bc2968bfd17fe107c772853f1dd6135c21f876a8333035c6b480ad0332109c28e42d99f7e33220ccc0ad033251d4664419981ae35a40d88e7d035239240e380030a5a063c77380cf04021b6439e86d50d1e06d42828bff00be0664a148eab254206ac16c93fd07e22f7a0d5c4210bd906660cc8ee681af063c06b8cc9073e39f40d58ee70332159a0d5c45d1c9206ac1cf8e7d01ae33240018ee9031e12fa28ec3ef225912fe01780c517fa2ffc041853f0d363bac35493ec88bb) (q (ReplayFast.packedGroup 6 0x35a405180031b8203ac7768577006a3324820868b217643bca2881d71dc23bac35393fc8093109c89640439dda15dc01a80071cfa077425e80430092029c9fe40499dc206a47754043888e3bb42bb8035000e39f48a193fc80173bb40038e7d0016382c0ee804a801700d46648eed07d6000c6e08031019a018c34590bb0d1e11642bb80071cfa02b48f88b7d03ae39247758453001606e201ac1711dd200d477380091dca000c6e08ee3007e0e041ed849f07361ca436b804307f23bb42d684d08087000c6e08ee3001200d47738ee9093e0f6c021887f1585010e001905a806b3efc0038e7d043a3ba477183f700123b941c080031b82127c01f83a1000637040038e7d0e4642ec9fa825c8023001c5a78e7c800f00d40088d690092001c02c87c0800f010c01a8ee70a66033c0048ee5087e073403a80031b82016c8548b9121b2063c0c88e49006a001c7718ee7019e00247728043087e073403a80031b820e1403c8dcd1c1501e60568035002235a40038ee3009e025c03b80f9251a30540158345065a0cf410b81891da5016e15680ad0759001e0248035002235a40218ee70a66002477280070f81012602180351dce14cc06780091dca10fc0018dc107b20124771803f0702118c39c872727a63ba2024c3d9006a00446b480431dce14cc0e680091dca01d40018dc1015a0fcc6648059010206c40c78c30806b027c0048ee500923b8c021843f039a01d4774803519922d4c77480491dc6002477280031b82127c02180791c92028403a843f039a027c01a8cc900b6026426a928d1b6247ac05283e11dda0d340f8920f183d02960218ee90a622b3477f923500ce2b42050c0091dca01d40248ee3008610fc0e6809f006a1a8a04ccee900123b9402180491dc610fc1c08755265e1d8203cc0ed0322135c5c491e31f55012604f80430092382c0018dc101d602641ec80091dca10fc0e68075210e032c76b9263199101260248fbf19920284724807903c63ba402c80091dca010c21f81cd00ea02b42988447063e2362051c3ed1dd1028666480cb0006370402c80091dca010c21f81cd00ea135c7d586c51082027e1568b3f1dad02667748049008607340018dc10a620b64040c031080243cc9214049800637040c7819718b635a2021ceeb03e2010a01ac05907c6032c83b80348087000c0ab4011800637040cb8010806f15dc05685e11dae115c777400f89aa106a005c0bb1dce33240668059015a002c77081d51dae115433e94811da5002e7768ee7059a1802004c003006e35a404f804300123b8c21083f303310026024818f071a113404f80091c92002c77581d30006370407680371ad23ba45c486ab217602049fa816f1c16135420a841f1dce34640074049806e35a404f804300163bac0048e491dd2000c6e080ad0132107c2108ee71dc60f6c297849f099a000c6e080ed0e961d2483c90bb17124fd40c88048813f002c77580371ad210140528ceb1dcd002e001800b00fb12f40ac40499c16003e0a28e7c8017002c01b8d69001e024c04a80031b823ba42108ee3093e00fc20f8ee707b6002472480ed00fa01240018dc1032239f40f0809f103a3b5a04fc0031b82064473e8ee91dc6127c8ee80ad1dda15ec325944480fb002c01b8d69001e0254097400f8006370477480371ad2002c2108ee3093e00fc20f8ee707b6002472480ed015a003c04b818f00932e24358872b0745003e0018dc11dd2127c01f83db00863324a27868d0cf60e8a005c00b003a4d0a005c00b1dc6113c0018dc10012392407680371ad23ba40568099031e2e243558081001e39f420c84d502de028c0e786ad1c160514664400f8006370477480091c9203b45c486af038e346477380ef03d6016a005c03701e235a2004c2bb00923b9c01b8d691dd210140018dc10a5e027c05081a51cfa07341c680cf04021b5486193f51c16078c0048ee3084206ac20b4009819e14bc0e682010daa1abc368807d080a000c6e080ad1712002400581ab063e003a050c09f006e35a420280491dce02940218ee90a5e143c0018dc1183210842118ee323ba127c473854d0cde23b42d68ed7103a3bb204fc0371ad210140248ee7014a3ba4297843b000637040c78c1908423b8c01f849f07b6027c23187390e4e0e8a04fc0491dce3ba401b8d69031e10140528c1908423b8c1ed80031b8200fc86a852f0876057c050809f019e39f476b81450526436c7058ed31d56086c41587930339029666480cd0345012601b8ceb1ad100de77480031b8202b403f8037009239f4063819703ca004477580a51c9213ac0f38fb721723b8c24f80c91c16045429685d2819313ac69f80d71b620d3460f86ba814b012473e81e51dd6000c6e0819700223ba407681c700b607ac07786af1712029477186d31f6e429c2254049880a03241028eeb19923ba400180491c9204a4008818f1a7e0562094c5450ba5012606280031b82065468b812900923b8a064c0c907ee076c80340c9889a000c6e08ee70022065472481451c16032415dd4711dd50326064843b021509765a78eea843b051470541e58006370401b8ee9018e07340cb85311785076e0018dc11dd202b40ed841d1dc6127c1c6844d1ffe10140f28eeb0f1211ec2968205028a475c73e4205999203140d141e589aa000c6e084bd09d6) (ReplayFast.packedGroup 6 0x3ee2fb818c81f30c2c41740f18abe18549d580a307a618aa077c64d119a3f2a076d00b0cb21dba075ca2106b22aca06bc2510ba23c02067ca6d14e10336194934481931bec44240c584fa45ac0728b3f0cfa4be205bc5070721001e2dc8006815b140c63440a78bd2019a052c37f05f5028e9c88574814309a463c409f9aca35c41338c8281330b9c29d40818ac215e203ec615258501ee43c895303f624aa03cc6630bf60d02034c31b21a1016e1a582ab0e26024c141802a809b07f41be404b810e0824033404984a2000a021c59d07f500fe285834f012a070427b40358abe2112018c3d11a62015c0039093001200c42e88034806300c400490e51f9a1da437140359e82337c1368eba8063001c6988009275600142ba855f0db6015c84987e6801300241f9857a8013011c01a8031074a0ebc0048037917a2502018c031008e00d603d87b5000a0d92018c009008e461a004c3f3026a009c012801f04a604b400483d1000e0fdc01885ad0ba200d47b08f5b1eae38747a782b71e3610f424f8dd5029603cc74a8e5f019e3262018cb37212617442d38f6080131254013801f004a04b41e88047000e0f3c018862f02762524697832706a607b403480c1057e002428784a68063001c1954009966e169c31640078f0a1dbc32c86510c4e18c430a83d9079a0f4400480310f1231ac3a8849101f213bc9a393f9028e050c0a480370af6001c6d1403781f2185445e8ff528020b4c11f802d009a322c2348d67195e47a42b986990e5a336c26884d3093e14c467e403180121dbc32d86590c4e401c01884c31fce12541018037073a2502018c03f00621dbc1e883cd0ca2189c30a84b91b624d1c9fc80430c1a03ec2ba40438ede189c1a986510f0a185430881350ac60c1c32d86590ca218540a38e611b46334444b8143279e22f402682d3113100fe3b78009079a196c31387852162010c173881f007e12e409d813d061e4c641a18da3030e012444b403f8ede196c40f82e70ca218547f3803f00362112021c76f00120f3432d87852162010c44b90130c1a3f9c9ce810d026a012645e81ba80871dbc00483cd0cb6189c1db803f097204dc09a93191b461d3405b8372807f1dbc32d86272162130ca028fe7092a15d401b8783220606ec963403180120f441e6876f0cb619443138031268e010c1f983b70092130c7f384950aea00dc90f803e80930f3430a84b9060e04d40158ff5000d010e3c288972026487c7f38307026a052445e803f85a622ea01bc499046d00c69a3836c80130f441e683cf0f0a1dbc32d86590ca2189c16190b10c2a143c25e84b7001208d425d832927f200dc295921d016a079c0f0916b007e040c0a780510fee4ca491381170ab215bc2018459006201fc45d891d10121fbc0368caf03f6010c13b82fb0dde1bdc3b28537155a12040f985f113a5010e0cf86cb0d8e408c81582fb2242263a01fc1e102aa0fcc0238011282d00de30a84b70c4e0f443b786510f0a0ca49fc8009097612f41e683cf216219641ec84d50a524f0401b814f02a201a41f983f7279e505c08081830182174c0bd836d055a0e7460c87ff0ba200fc7b18f690bc23d9a01fc8e1008600046c28d831b0e00fc4674043807601240cb804280933a6475085e11d3d010e6e18d9b1bb636cc6f1805d0392482a01bc76f0cb212dc9e085290c2a189c1e886510f0a0ca49fc8009097612f41e683cf0cb60b0c858803708060ebc2b78da30c2203f420b84f4806f4f0426a861507b23f0c101860d006e0d2407485a917a2055492781a121420e5461a846d1fda010c33e80490096016c1798cb91952070c67f405b98e235d46c4812b1a9d012e03c8d708093012c024805a80f30bcc6568c9b0386333202dcccb05e635aa025c26b009233b463e8cb303863282024c5a71239010e6b388bb195e0bcc0368193193900de028804d02aa2f4430e8cc50ba610ca018d003256e11e2008c0b503ce0404015400b89322522004c4b7097a0f441e7876f0cb619643288627058642c42bd80071a620fcc1db800921621e14313861506524fe40058529281a493c0aa924102c9002e295916b02c900261e683cf100a14ac05a81e703c21c3401540078ac62802001c0351992002c1ec80031b8200c40088ee307de3b9c06680630d261cf40048ee508720fc47768ee9000e39f4231852f1dd6078401b40119dd2002c1ec80031b8200d46648031000e39f40048ee517fa2ffc24f84291dce0fd4008868d20820d8c6b481b327f900460018dc11dd2127c01a8cc900123b941c0800b00620f648d1400b806a33240058ee3073e000c0058dc11dc63ba424f803502b204d4a2e80091dca0044775843f0702332401880071cfa0e6c391872b0e421a4c2038d152082135472492011ad1004601a800300f9002e01a8cc900223b9c06680091dca002c2bf8eef0882000c6e080311dd20fa403186930e7a118c297807d1dd50046056844708ee2ffc5fe80ad009235a422380091dca002c2bf8eef0882001c73e80031b8210940088e0b097a12e477584ef08f614b42a180431c92069c946404381da065446b4011815a01246b4844700123b94005857f1dde110402180111dd5010e01a8cc9018a000c6e0803103ae042c8f88e490d6a0654a29400b806a33240568eed00163b9c0218e0b0092))))) (q (q (q (ReplayFast.packedGroup 6 0x76e1a692a083ab3ddc2988e9e80e701cc66d41d393f2234c4d08acf15ae4a0454441cfa76a441c2b1901304f215d20e6cb4124c615ea0e3c23b0919070e21e81a2838314d41be41b389962c220d8c23d24ca015a0d5c2e706ce096c3cd41a9a0ca1ef20d2c61510b1010602088d8834701045c8419f80821d9a0c6c0410cf1060e020908682f7010436e416389723e8209dd21f031904be2478485095d04b657e88f1021e0e2a095cb1b11ea4b64580411b821e47ca079c5bd0f0901d61a692e680e71e9479e407180620cca01fc103007d012e2fe86050a9635242d6859f21262cf2020c04100ce21a482b878f109a1f7c025800b10a901be11a8852809701d403887571896216c8ad86c9008201bc089807318be012c3e64073822648c4411404180821f5c039804101e604ac3ec40f390e219bc02082850fa601044388fe110d60c0c3ed407382361ecc020c12d008221c40388075025e01cc41b885701e62c2409d86cb0d8e1bfc81584dd09be48b428785e70bde189c00584c31016049c80d413b825a01cc097807100de01040cf810301e62c2443080b7109103ce42b807100ea01bc625875d0d9e317c089407390e219bc020807300e201d442d8c4b09ba166442a407390d21d7438588710cde046c079807100e620ec83a882306962284426412f82361f32096c11b0f9a0104038807510763144363902b1fb2216a020c12d023601043e6807100e620ec62886c721ce41d4411404190e20104431412d909a20ec43884fd023603cc1a592a10f9a218c095c1fb18a21b3438e837c82371f7c426808710d103ce91b8bba816b02d4005930701e5043632788a88203002c03340b58016019c59a40a18a7a0a8a024c0050472005c89a90148063458c155401f85f6044a00bc01f0e02002c00284890c2e40d41da803117de416c84e8119009221941e6825311020bb403380b50142005a05ac0b5130a156c60c88b70981012624483b50e0240d456e803117de002c002827b07a20f3482d81190cb2007c30b80670092189c003917d0ab605ec24c809f002d01261958b3700922822079c06715f102d61958627000e156a050c6271669027e015932327c102369ce80a1005500c61d98294803f1c040058005091217f430286090c9a194c2f98bef26120184838903500622d7c00f82aa806319349848101003f0fcc8e5400b803e01f40058005091250c42298031011a0f4c04f86510c9a194c1579387243a434c2568865214a07b42e78821084e0cc42c1409f87a618bc24486171fea1a1c91190df04a50236a1884530c2e058c1eb8653232500c6a188453206a007c03e800b0c5e122430b870107a20f3440b86510c0a193432982af270e17cc90e85572149007e018801f015601f459a401f8272002c31784890e0247145d9859307760e9c00f814f00ca0c8a00fc0050f8601f400584891b5e0e14287845326fa0f1400f86510c9a0abc9c3877105460b1490e81ed1041007e24486171bf60ee408d801e802f005c1aa407d801602346fd884f00fa002c0468dfb0ac612243179061076642fc9ec81431c0202d443d407d801602346fd8563091201f2046c6530f3e18145a580390c9a1944327800b000a122433b84ad26120184046809f061e0c341ea8daf055e48740f68865214a155c10886fd04fe08ec98f409f8dce428c035408d8ca6058a018c00b0c5e122430b803102723b4408683290646194482a82ca802f006c3f8400b802e002c5f780318cb23b42005c0310c1a005c0469013169600142df83d3001500c60468017239a0ba4830803110f5023681a801705d60ba417386090c5e00142448617238a416c2ad8354802f0ba400280170932217a00bc01705d20bac0968031816a1f3c428401785ce0ba400e8017000a22c4129401f804e006400f80250c5e441c0d28031201e1f44046809f029e060c406409f892a0bac0128beb00f9023600c801f004a068401c8c428063125409d82eb0032007c012862f09860f3c1f783f1006202342d5879b244630940a6856f025e273c2a4921c811b00c41f9808d0c2a15bc9b2812b0dcd02360128019048a00c609d862f07e24d1c1f98495079e130c00f802500320f440d28027220e03cc0d180310e1e06a401883d905d600943cd81ed12b62ccc0028cc3011a0bcc15f9141013d0696012801f004e441c079849500320e5c3178235034a053c194880d03060f441f880310356224c59988951812099c5a8408d85560b3c04690f8835708d400c802503530c3412f916d01620af4978809704ca256a0c1c49505d61f4425881830fa9069611a81a280fb01f49c141a385d616ac0138019004a007c883862f101a114c9fb938307a20c220d0c615107a1ba20cec2671d89066631b879a832b20a40dd4191966a2be4043895e8143089411183472019027e04f80a118ee09ac6b040a184da02820c6d40f244a0a8a0c3c0b122cd060e157828a809f0f1c02782aa82f7050c19d84c282e30d84243416f89222d320b2c48920b60a842614097812e001415141578d721df44614153919a4e1a0a5cebd19c9051688c8a70827b1bec33f412fa02618549b2812d870a00aa095c64d21664f52054c4a5015104a63378808822b0ecc445410d8652054a07dc5ff01f5042e34a867e81eb03d48fc40b7909602da080c64d0f95) (ReplayFast.packedGroup 6 0xb0c12385930155033e0339035041e03e406781ed8366069e1e880cc81f3083c81a80f903e20a64067c20f034e07c4103820d01f2415c3cc871f0272033c55882e706f20d4c333834128860f549f941a783e2415c3cb87650b5a07b428781390c5e42343c4802281f3083c81a81f10cc20d3400281a720ae1e6438f82e301f216b406781ed0a1e31ac289802285c7249ca338378819f033c55842998c622c3430d8d470b5a31941a9866728ce131c14c8a708587193427d82c285bf043c7fd42d98b5a0a1a16ac34b25f21442166c34b05ce08ec1418637263d077628481dc83cf328c26b8cf6807f44648958235007d00f601e81e6814300f405042cb807a21f2163c03d20d501a601e8068858b00f445542c3807a0b8a15dc03d10610ae601e8816855f00f42f142a3807a1cca150c03d18090a5e01e87e8852b00f42c6428f807a1f8a091c03d02450a2e01e8382850b00f4692427f807a519213cc03d062d09de01e90de84cb00f43bb425d807a509a12dc03d1f65094e01e93f8847300f49e74223807a4d920ffc03d139d076601e9226838f00f490441c5807a45c20d1c03d18d1060e01e905482e300f48a74133807a446a097c03d1fe904b601e8542825700f47ea411b807a198a082c03d0c2103fe01e860b0f71004601e802526ca04cc0088fe681f3131c4a940d189921a14416409989fa008a046c461034501e62d280cc8047008c4a78b1f010e2baa01ac5b501e1008e01a894b004600d403c82850cde0c0c48a89291fc2253203cc08d12a100d60468023006a19bc5934035807a008c01a872f18d100d60468023006a2abc51a828513d62aa41818171155500d601a808d164d00d658f802306060a1401a807913fd00d601180390069023658f88f5011a2c042d6811300464b5c08d84c9046a0334055808fa00e120a046c08d011e12d404780ab0476008c423812e811f4c1c49e408d92b6002c04740438696023201ac0051141008e5568b1b004622240fd803512fe0c4c1ab87151f4a010c4df83fb0bba1c1a021c023006a25fc58d89bb06ae22240fd8007019a117c2598907098a269c25a89b0804700d458d88f503f6008c04c8a6b123e010c96c89db0016296204cc3570a2a4f3404c80d107f625440968aec81a316b45934099a0ae2c82011c1fb14d20b7c1ab8237279a1bcc081810f046a008c57391b115f9008ea088aff00462ba201acb1b11ea00d404c8113155a0b7431081fb06b249dc97b914902d60c1437981050e321c6c38a8517046a1bfc7d2901d253a172c2ef81830186099c068807f01f20d2c15482ab05020b5a07cc94b2822253201ac0351435026601a8067164d010e1ac81fb008500d647a8aad163604ac58f894f006a0d4c593803d05ce04c4141918b251a203c1a5864f0c52026419080f928221f548d080ff21bd00d601e880f03f60b9c327816b164e2c8c0e385b3006904ae4a78113001604aa056c03d015904b6081810f016e2c0a047ca190b5a26ec16e812d21c2076411a8103236202aa03cca4f05f22ba201ec079184e00f40e2808f00f2053c5c2418d87b60332047c0790c2a023c111861317f2094c2738c2a811f01e430a8613011e16ec5998c2a811f023c03c858f1855023e03c808f184617842cd8c2e811f07fc047818d00f209b45f241ff80f22d1a0c6c1ff031a18543098b7a831b2d6463383d10cba197c32b80cd031a08e4029803d052d07fe03c8b951855023e0ff808e84a701e41358b46811f094c30a861316660f440474253811e01e41fa8c2a811f2dac066825316b2063404742538c2a184c90942398c2a185c1f78b7483ff015403c86150cbe185c120867f184a0f242138030838b01e460d418d87da0f8c62b408f98aa0f94633407980f206340ff827d0cbe12648b58223057e520c59f914104f6023a03cc18d04fa088c309832b1866197430a85f70cbe17d432b8067147e01e4a0781c5288107fe8b5861306561854495891921e20d64619418d8bf6063415f82bd0f3506367e782fd044618543098b3f05ae2d24061808f07a22dac9098bdd18c231042cd830d062231b46278ba7087a0ae40c6408f87a2184c30a80cd0b82484c6308b5903fe023a111c6150c2616ec30986151666174463685c50c2a2cc20e9d2f7258a494a066c1d30199076e28281da83a7074c11190b10b662b6a0e9c22303a60ca41118adb118203360668ade83a72a2c4fd81d306b2088c1bb871720922b6ca0882350c75074e56d80cd0472033449b8ac5010e074a11cd307158904be280812e819b094c11c80cd0afa088c08988d5151608dc52482e7233a0d4c098916d051d08e60668239158d094e4fd848706b22a2a03ac64f00ea06ea066c925044617142be919d05a60d64066891083b7193c0ed4239810e2b6a11bcc2d0df21eb2111cae11272044c56d8ac700ce415c545808711aa14542098a4906a608761a581b10ccd085e1a784648423188c1bb9037205d08263848112840b08d40a241b3899206ca101c11322322952100cfbd12ad07f64a791ff128d07ce177886683db11f429c41eb8d0e1f0a027d2ef009d079e5b4881283cb17e408941d7a5b644644eb418383ae060a0f1c7fb262905160a2811283730d2c293866b0372085444e8369068507769cf93628363071c2af82e7101e193c30a81b10705)) (q (ReplayFast.packedGroup 6 0x1642062c00924e503060048904816f002456040ab80122c52053c009145902960048b2e81270024439408f801221ba046c00912bd01f60048a7c80e3002457c406f8012021c08180b70b21019e0048b3480c300240c84057900207ca027c3a9010101362e28b308097399c5a0807080834b6c88c80a4807f4b6c88c890c8023009414c4009807e002400881130096019c02088cb156a4b6403e8aa28097044c01f800900ce415c3cc871f00220ddc1a98041009623ec28a821d14e1012e004806720ae1e6438f837d002200fc020837706a607ec10e804a808318c433881af010e008c57885130c324a4c80b81a715ed00fe00480111282044c496803f04020104947895d009a248c0dd85ad0bf1013682b878d1f4a30b2020c03f128e18c4089800904024a1c0848111125a019c82b87990e3e255c02687e112821e3c3a080110b5a0334020823525560e5c41e81fd0942193423f87d50b7e07943758780808316b44ab845b0c321d0482482f50bde0b84250841307320d6c1ae819f00ba09ba01fc941260e004200fc0b30c9e06a2004c01f128201840088503007e007c020905d00120334281801100c2008c03385ad21961e3c3a0930720da251c416839702724adc41c885d02a901060308023003e16b4008863110a6023c06692ab072e03444a3403f88d6401c1ce401f807e004400485ad21961e6438f878f22b64124089804b003e01040278551154501060088a55260e298200fc03f0b5a432c3cc871f00120044025811300ce1e3c824861902ea043c9e580cd003e412c52a8a3d251e08d416d80050c6e01ba01fc01100ce0b9c1a581b1007e0b34443804100ae2a8a020c0110012019c0d882e7069616b4020864f02260b34443880f00de232c8718175050e033428783b101fe3f92037c06700af0e24209404180ce203c2d690cb0f1e412402b82350082033408a8ae3003e220c089404180ae08f403381b1059a203c08985ad11c205d434f8ae280130044037808d069e126400480cd00ce015c11e823b069e08d4282818f0b5a432c3cc871f0f2a451c3c787570e8241242968203003e040c54b81dd08260df41ad85b115c609cc1ae81f10082008c26485191af50026046801100ce01bc02b85ad012611c41a78499047a08ec08f800881270234008806700de015c2d6834f093208f411d80090ada024c1e688bc8127088c32887aa801308b4004854b041e1a24378408d928201be03780cd0022021c03093070a0a14b4011818f0b5a432c3cc871f0f1a3e943c787570e8202344a3892d06fa132484481f112460d346bd408d8046024c33285190a3616b486587990e3e1e5434187dd125a17941be835b0119024e2d686190d0224b2037c01100c2008c9838483251e11ac202806f0a1e4d6a037c5ad21961e3c3ab82d917ce3c6a030c59500cd010602c8040807f01f4033401192b600fc2d690cb0f1e0404104890115ea2c3c08985030e8241242d693e302ea4f2c0878a29019a29dc965846b0c9e0b9c3178011072e16542a782a10dc210b201fc95b02262bd4030806720ae1e3c8ad9049007e29dc049806f244605e43d0855c812718c457a864f0a1602541a782ba80df142c1a781030e8a0bec11a82d506ea0a0c062878680c32aec30c806720ae1e6438f85ad0d0244e41a9846714ed013e0379118809722e489c88ca808713bc0114019a41a008a008c63100ce004410582130b2a0064291895b000a02d40f580c115ea151c2a080050a8a046c207900700c2024c21682c916ea0fc41f9804a80332bd403380110b2a082c10981391fce3f9430380cf00320d444ad81eb200e5014a1890570f321c7c3c68fa50f1e1d04824862f03e2140c0968fe9085a0abc049839707a20f3c14580c104aa1e6c1a9837915462f1496689928033033c03380110b2a082c317881902725014a18821320ae1e6438f85ad03e2256c00281eb2316029c1a983cf06f2033455184c9118e18d44c94011808602ac03381390b5a004402792df0356096400c404f8022010c0558067027218bc2d680cf0a4e422c1908a8d05d200661e880cd036652747ad4011808602ac0338139019e05440a6804f12b618bc1e9866b0a4e422c9c38c6f20ae1e5c3b2878f209207c400884910f12143c0f0913d188a07b414b85390409004631780110c1e2094a02401198de149c845862f07a619ac9c380110032006c1a885ad288603e410a81e107a2166ca4e80cd03663e6207cc0d501c2038c15583d1293a09dc1f380cc80230f4c4a4801128860964015404f92b6019c17380cf00860f4c0a880ab000a06e407080e307a2033402783e70b0e163c0ff879b00460d4c2d692791655010e03390570f321c7c31785ad03e2081c002804301f2193c173866706a60de4150856903fe008c93c8ab481f3010c067852704be033c293908b00ce010c3358247040e02ac82b87990e3e1e5c3b2878f209204e431781f10f3647d430482db1b5e143c0f0913d188a14ac14b84d5046a091402a814505ea03e44be84cf06262632021c0cf0a4e081c033801b004a00a41748199044e08840ff879b0086422a0ccc06705d2033c293866b048e081c002819903be450c446429985d64e0a123c207041b00140f542078156033c31c887881f3131c29c40ab80ce04e4317800b286212240f08e010f9e) (q (ReplayFast.packedGroup 6 0x163c6e285b300020034647838525de46ba006c009070a303c0598be30b66002c39840019b92379402180491bde37ac0688c8f1cce000401d824f1b8a017406e8151103a05241688db5003a36746f881c9018e0adc05b82d7057e376c2be83d5001a105c15a84411bd102de00083cb26fa0d7c0f74049816e16846e49263009102de6f280b71bd5031600480c50c4a157c09681330b3e0b045a48048826704b43508048825b001c00440c58012001c0e68def191e03146f2827d1f8104866f580d117c6379208fc009120250444814109a6920022081cb0f001203cc5518113020603f607c89fd010e244a079c0090652010a055c04301523bec136814f199d02a6021826904ce053c68540a1a1620022040c7850011010e00487850012010c2dc910f0ba201347ac40458c6e04ea021c0090086189446086470cb60114733804b116a0b4c78b404b80960902022c00b0012010c5aa8f5319ca163c00180d11e96059c0a5404380123d4c61e800b0796011467280d101563d2c7ab8fc102ce02f4229862722fa196402181090102125409a80fd01410206004917d0cb6196491a8385284a01fc9bf8431279202a40dd4045823e011400480b307ae3f0404080f2823f00241e5800b1ea648d48be87850cb21e740b3842d06323d6478d80a715e101160058f53230a01ac7a5801d008a460c6e88f59093e3c6a08cc00b175d04460148107a6460a0c09840f9961e03e4509811300122a8c081d30f175a08d4a088f1a81f3002400383290272230425880fb106903be91a8008819f4c74239406180c203bc06780f9018a040c65240f99ef2135c73540cf81f2033c0f340ef81de03e40678cfc81df34240628f7e80c3044426c80cd00c103b60b790a081430a8414a93bc811b00240ed81c508e5022624c82790452095c288407b859e08843894071a7c60d645d440619ce63e5c26b8f8a8093323c6f580ab1bdd002e005800880330dbc077400b8016022480586530cc2196438840179256254c48c807b0aa5002e00b800b011a006433785012132068c024852306da054a00cc089011a03b4106811902421224631862707a6006426180610676041c0e38bee80c3122431380190986022404680ed041a0f4c88383d5023204840028c63002e002c04f836d270e09740b880a1011e01840388bef0bd60aa2050c0bb015e45ac04b829680c3023c03880608033022404680ed041a0f4c88383d5023204842b280050912318c00b86270016050c09b813f028212f48be8785025619448a9858f044a4c8c66380a106da00640cd94870212047c67084970251047e05a8ebe81db122400b80890c4e03b424593bd028603ca081cd0309ae3422076c0170112189c2de86450cb24052046c0890016023433790990a1e24ac8cf8918811b1224081800b0112318c495895310f224640e9914902be143c2898018802f005c4ad80898c4e022418185b30abe194432d80ed039e15d424c87b681131224631930705fe189c0448bef201638fc1d58119277a050c8be87850ca2196c2b8808d0112002c5f783ab0912402c31382ff277a050c8be87850ca2094c2b8814105a63aca044c48918c64c1c17f86270cb2194c330876f01120efc1d585710956059409a808d128104564368c73016a07e2046c7c3059600aa044c65905fe189c5ad93070912002c82d81430986087c2878579046a044c503911f152d002e044800b011a16cc768865922b102369a3800b80160232044c00b12b501de03b8088821304247a841119a221f2465441099eaa135c72d4101a69e1fcc23d40ff8b4e289a021c06f0085018e1ec8062819b0f7c06640f987d60332068c3e30199033e1ee80cc818b0f9406640c188be033205bc3e1019902d61f480cc81570fb406640a7898a0332052c5af0199024e26a850c811f1354295407f89aa417a011c4e3004501f627f802280e313ec011406f8922008a034c50b042d019e09982c480b7016c0fa4061900614aa02dc2c900d100f616383d6806b19fc91182b9025e0bc2016c58f1d65002604680b5011a00b401180b7006a01c403380610ce213f400481a306ae01f201ac06100e200b401184f9006a024c01e807d05ce019c0048353231a04c40c0828108de1ebc1a283bd0b45002605580b700b6408c3a18113019e4b2c17d8397046a46ec8ce8008807b044c05b8357018200b401180ab224e0b7a01ac03d015500b603384d5005a031405280ab016e024c0468061018207ec2c4837d00fa1c5438e8fa50eca187c9828009006a4962016c08d015600b401ec0a7016e0d64030805b0182408c3dd402d81a201f4055807100ce0184089850309aa02dc049806f005a00f48c6836706d211bc02d90230e860bec9658235072e013c8dd842d00121b84976816a80b7411c05b403d8182140c24084d5016e057c94680f909b6143c07f9046805b01bc060834b0c9e140c05682e70902135405b808f01260d4c1ae835b02620d0c140828302be4a3431780f91896136c202843f0a1e03fc36590f518be07dc03f81ef086610c440a803d005a068459f817f00b503fe811874305f64b2c11a83971fce15e207cc4d50eb21d7481187430d9e0bec9658c5f046a0e5c03f804f256d034606880c1016e0d5c03880150225034605580b706ae05a416f81128013002459b40cf8012) (ReplayFast.packedGroup 6 0x1594058809d115e268a02fc0290166002c01b8061096e018c2a7800f005e357403784b90c0e02c4002805f2282348457a405fa3a61fe4049805f0235018e07280d900c6003c01b802f00c212e42c7815b010a002c3078021004a006c2b280b1048205541198125011a0a22031c00500610186014801b004200942b2803301664d3c9c38105264604bc0b8800f005e02c403083510a22256a030c029006602cc9a7938702e2003c017812f12b602cc05780b100ee2fb202fc08502b5003e0108025003600cc05980b101121944007818300a7175c381400f816602c400785d70939003e0198021004a006c2b2800f045205da007c00b0c1e014c01080250036159401b800f046612e48fc8154801f02cc05780330112020c037808f0016196c029805f0cb202c4014801b04e241a46ae8511001e0864030405f815e05ba029c03700660084012801b0aca014c04480830cb602bc037807f00be039406c80310375017e057802500fe00cc04480830cb600cc05980af01620094010801b0bae06ec381849d00ee09ec8e940538c1e022432d86590ca206f40df80d901160a8c25b818b00c201ba01bc0b30aaa00da027c8bb00e6012609480a70fdd00de01b804f005202cc07080e301b60f5c2c7802f001635740028048809f00dc059802907ae035407080e301b6163c017800b1aba00c4024c2410f8e01240c680b519ad01260038103093e017a01dc2411d6500de01480b300163ffc1eb80d501c6007c06d80af004a008400d80b70e06127432d940f04e2060c13f934f0e8e3574037807f229a0182003c0430076001c0a7814d006e020c2c181090a9e02dca0e829b14ae4df401780831672160c085854f0a0a0cec229829b1ffe0f5c05b85870b1e019c0ec80f52786017c03a8c7f196a32940c988dc807b002c0814037808603140058007008600ec0a7804f0092014c0a283cb1d5e018c59c81430152045c08e809f0b2e26f401e82c70af202e401b409f831e010c0a78b39065a0d3408d81ad013e03240b68e7101a23292064cc9501a238ba04fc09f1c5102a610f81a4813f0cb40c7834d02da046c0d68e6a80a7013c021803b000e053c029836d013e3df47b187ef014e202204fc36d285a3db40688cee80eb03448db40538076010c003814f167201247578063009e16f42c381d900a60a6c9e18075086a10bc1ea800f013101d654a8aef140626ac93b88dc80bf33e40ce8ef480a7010c01d814f16720764024811d069a2e7408d81ad00120f4c04f404f8086001c01d814f00923abc0318b39009e1f141e08d5d0fa20a1417881c50535013e024803b000e010c0a78b39016e018c2b8856b034a0514029804f0a1609d40da91de80a7014c5cb4049800e00ec021808500be050c005865b0cb23aa40528043029e2ce46858f9301a23e041c287c52792087c0ec80c905a63cda003c00b0076010c0a7800719b201d401d80070092001c13e80231f9a3434096804c8093333c09680a91982488c120804923f101d601d8043029e00ec003812d19b2010c03a802300660af461480f3281e022432d8b4505a501d60629224801301d4004414ba68e00220a2c303001104a60948008828305f4004413f9182002209ac31d001104ce249800882630cdc0044121853e0022088d4110011042ea09800881ef468400440e9a2fa0022065d1010011031e5aa8008818b0ca400440ab9fbe0022044c645001102163218008810719bc00440638c82002202fc63f00110166313800880671894004402f8b660022011c5b70011004e2dc8008800f002401d805f0046004c017803300b2018c00380512446002c09240638012001c024405981563ab41358eca809300248b587e50086100c0298385016e19bc31f800b0e7e4d741948143029a045c878855d0056174c0888b5d098500ce169802f8026008c79b826b1db5004e0048023008600bc19480090026017c912914b0c4a009411586450cb60b4c0448402805f3cdc07983d10496487c13680c68047002401d8043018a0ca400485b70b72010c32186410026050c0a680e91c1a3a0406581c90046097400580c70066018c345868d21761a5c02480090086190c009802f278606d40db811a805f02146b640239db60b4c06580f700460a746b6800b005e47e4031818f17b1008e76d82d3019609f48b5801300b2031c01980630d161a3434786e50d2e008c76a810b0436227c19681891f9a0acc77e402385260a446b6811b0106063c0c98e4d284a008a085cef30c1e3b54098821b2902092472684e916ba3f348148ef881d300242db85b9008619040098059244a30a42c5825303ea098c75a8e131d123ce415680330396018c345817b188e110c79583931e69031e75692251d69031606280090b6e16e407984f312dd03161338411001216842f285b70b72013205bc76f001101260748778807737240048001007616dc2dc8fef009a37c201dc0091bde372413e916b0002010c19480c5007637b42bb8b8b0c4e42c4047806f051e37141358269191e36f40859223047100ee6f780011b92031401d80491b6a14c46f540499b92010c7e78151057a323c1358dc48077002485885a707a22ca200ec571175d00060048001070a00749be8ded008601246f7800d191e04842bf8df10cca376c19487f2803b002c00480491bde)))) (q (q (ReplayFast.packedGroup 6 0x5c55d8b2b15ea0d648cf850b012a13dc3d0850f003e31240df403585a6007400b81bb06da243c791402d802e28a400b801d005a021c503402d802e06ec4f9801706da0b4c9ba8f22803b00740898017144600d401688c4806b002c584811327c61bbc8248fa50e2e00d48488ab0806b044455a91d5165900760898031006a043c0219277003a2aea021c01d0077005c5144035822600c401a802d002e00744514035806200744634031801603e2016c3590422047a00ec0b70ca2016400b81110aea04b4305821f014e094c00e8ece805704b40524027939246744c9402580b2407491c8127226d00860608a92803f07547ba40038196000a00ec1490005006e0428002802f0314001401380162a8a008c971021e2292007d19f00cd000635987b720ba310c0238001005500362e28b2c801345ac878400381d2196c001800d0012503c007813b027e01ec13e906304f5003e001800901d2196404080ef0016003c2c785bd04c2012400d400f8242256a004c1390102000c2c7801122da093c00680e90cb619440048135017e0af45f1800f00f6004c025400f80060204127800f0e0a0562007c0030102093c2c7801101d2194432d800d01f6002409a800f017e2f8c2bc85bd0dea1732007c0ef0a4e056a004d16d0592016c18a906706e201bc022900500125092006c00301d2194404080bb026e00342c7824f003a04d2006c0bb000602042c782628007003400183f90101000e001916b010203bc00780230486005a00ec1df03d2056a007c003017a02ec2ec916b001a3c7c090804c801b000c8b580bd015e03bc1218f19008600347339185003a1acc19a400d805a007a001c00d01020fe4006812100063acc33f8f1901d2196c00784990042414c09c86ed12910086074865b0932048402986590ca2020402c80250042488c04a8da5006209140488055198a0a048138b5d0069009609080ef1656280c030919f15290086090922300a603bc00591f902ba149c33582150bb2038c78f85df0085003e0068121000600ea006c00301d21964077800d00420094021800f004e00ea007c025008603bc025844708f64a1406c800f066a0914028815c809703bc012804301d21964013c13f00910086006800301d2196c32c8651010203bc02c800b1cce05cc0218791003a126419a8031054e012c359804702c215b4058828d04ca009c099833f037e0b9460e8062803b03bc07480810cb205cc7338064801b020400680810016000c00e8eb28007020407480ef001609f4001819b0086013c0128021003a04fc3e88d5d07820b4c074865b0cb2015c3d084e10f0d015e077800b0ef63b040ae404f84fa013a001c0531fde01742e28f5d00060944090808100be015c4f7405f8006094409080ef00b246741a9835700be287c9158a7080bf17142d0805f0c3e018629783f50085017e3d487ad0d061c7c0e085e480bb04840298ab900ae289c026930e80af2a3477f909480933f0c02440538046031a016c0c7027e009408c802c809f03745a08e671165012622383cb019d00de06080ea805303045594025804a063405a8ce2804b3d340668ce68043007c67380cd1f823d3200fc18d016a3f04671401b805201249be801f0fd6006c2a7814701dd006e014804926fa006c010801f264608bc11287eb0c1e00dc1eb80bf017a0dcc13180590796043413e800100d6009402f804f00a6255c99281470182010a029c1230281013e0358125030a085404b8115264a0a9443b401f806e00a402483d7017e4df405e837300b20f2c0868001003601ac2b18025020a12e400f804f032a049410a8154809f02f404181d10a9a1414076401f805201242b18037079604341eb80bf04c609f4000801b003e013c0298289046615c44a083cb0f6219b2029c029004a008444088bd02820cd4002842b0235013e00f8037009200a41eb80bf04c609f41e58001003601ac01280210106021402788bd02820cd404393c300ad013e32c856300360a241198571085a026c032401f806e00a402483d7017e02f41b9826304fa000400d806b009e007a024c0370002006c0358563004a0084019802f028a4eac32d82d304e215d41188703044a01241a0804e8093196c1b688070f4500de0a5801b00520004035802f07ae09f40628017802e3c6200fceaf0155005e02180b519a5000600780010036014c0628029004225241279052800302bc01b800f01a6037c00f8001004a00a400d80212646012402980b307ae0a54017806f269e041c0ca80168093042c33094392141000605780b106d6014c005800f01a6037c01b80c3005201240a7814900c200bc398824f17aa50b402e807500023a647108b731b0901d60c68e231bba361c5b98e9a80bb3d8c7b28dd71de2360470f8e971ed2017415b8197039214d40e1404981d2003c02980850016037405780b106d63c640248f1480cb1e444a04053816600a41eb800f0036009405980b100520084019806500a5019e551810f1191018e060881080c302cc01483d6801f02cc014800f07ad017e40487ef014e1f1a007c05f04b2006c01480211292003c0128565018a00bc0b1812a80bf003c0178037004a018425c800b1aba018c02f82d301ce019c82893c302a9019e0318037001e017c16980e7005e01842c784b70a9e183c01080250036) (ReplayFast.packedGroup 5 0x284200cc901001603e455d811300e200ea001c0170031000600b8021003e008c1a780010afa27bc128802b0c9e000ca16813b180100ae00d801f0046096c0008a950043005c000801f0046021c4f3800b010e04b41a78aa30afa0bf4128813b02ae04c401084731dee029c5494023805a007c011811300021714465812d05fa009c3ba802a805b000455d402b84a2188c03c85848047000400b89f28003007c0158017004600b404380010b424934503402d8002168492688a68047005c011402b8226007c00b8023025a009c38b82b11fc2006c5038a23046e02b44f140278016006c0c780f9021e41243a093e305ee44ac2f784a3140e029c4f180ad1445008e00a85a1249a28a200fc92d002e3f8448d401b8036005200ec023002b044c00e8235002a00040164015802e28a4000c0150c9e0284089801d003e009c169803500020d4c01540018f6e310c2af8033046a369c07b80a304f21c0c2e1800106ee4c541bd87168003002c00b8aa3000227b201ac01f004e044c00e8235175a24b2013c0150696009a00fc113003a08d400f8035175a121c55f4035806a007c00b919d13e5007e01f85c50b4e007c1a98015003a005c020834b047a17445038f41027a09343a340418016028400b80fd003a0b4c021403f803e00d600b8a2a803f0d6455f8017003a487c2d385c501ad0056089801d046a007c00a802d975a2aea00fc03f006a0104089801d046a005c043801f005a075a00ac03f008200d40898017140627bc00a89de803f021c00f403f801601040508113003a08d400b82d30482310c3db803f0dde00b47d280330abe028c11f82210e06170c33486211226010e00089168083002c050801d002e20243f7804105a60002020c017285a00d404387fe806b002c0508113003a08d400b804120921c5c01a880900da0ac489240358016005c00e82350226010401680a120921c5c3778fa506da00d433485dd0bbe3c8c1bb8f710336206c9478aba806b18841bb89f2805b1bbc7d29261002e044c00e8235005a19a431089e1067227c2016d0490e2e0ddc871402b8abe051432d8da70146440c1a04027893203c2000cda70f6e310c120801700b202dc09686510002029c039827901ee487a00fc00b047a03dc1c2812d0785007600e802b003e00d4016801d002e009c07f862105ba2ea417a837704d23f8a01ac01f005a005c01a89ef090e2ae201ac02d003a005c05285a71a62010c4f8402d803a00b400f802b0b4e2ae2016c01d014a0d6400b801f025a03fa00fc01d07a2029200ec0a1003a00b401a801f0222021c0218359152d010e2438af6803f007401a834f005a)) (q (ReplayFast.packedGroup 3 0x400380090016003600f80a71441002e089800f002a00bc9878359233e0ddc38c87150dfe3e94012806f0a260032004c00f002a00bc0008013014e2aca003c00f002a00bc08980010012001c0c3819b048611cc08085d51e423cfc3328f3b0892023c04c802112b900260078015005e000401480370012008c57b40098002044c01880090022177c0f140098bbe4c3a003c015005e00f4799800705a63fbc004827d22d6043c7ca8f6d004219947c8808f00fa002c45240199e42066c7b6400f8032044c55d895b15ea00ac0348a768017002c007401b803644d2015c01b0389008e00d93108043006c0d1401f8016) (q (ReplayFast.packedGroup 2 0xd640138ba48017001400b800f002a00bc0008a048013003c00a802f000224fc002c00f000a0054017800112b900160038503001e00e4002801a800f005c0078015005e0004003891d06da00240058a2101820062005c00f002a00bc000800b157d0026004800b001e005401780010019001e0078015005e) (ReplayFast.packedGroup 1 0x10006001400e8b30800b04b4001c00f002a00bc0008abf002e001c0078015005e044c00080050006002c004813111be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32608 : (runProg 6 (evenMask 217) (s32608,get4 s32608 0) p32608).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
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
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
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
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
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
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h24 h28 h30 h46 h54 h56 h63 h64 h76 h84 h90 h96 h99 h107 h108 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s32608 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4324,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z780 u12 12),(R Z5457 u38 38),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1863,Z6416,Z1863,Z1863⟩,⟨(R u121 Z2956 121),Z7185,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4939 u90 90) u96 96),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1051,(R Z5588 u96 96),Z1051,Z1051⟩,⟨(R u57 Z2089 57),(R Z6727 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3333,Z7418,Z3333,Z3333⟩⟩,⟨⟨Z436,(R (R (R Z5043 u50 50) u53 53) u117 117),Z436,Z436⟩,⟨(R Z1363 u28 28),(R (R Z5764 u53 53) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2386 126),Z6862,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3579,Z7632,Z3579,Z3579⟩⟩,⟨⟨Z641,(R Z5333 u90 90),Z641,Z641⟩,⟨(R u1 Z1666 1),Z6112,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2634 u35 35),Z7001,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3829,Z7810,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4405 u53 53) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z840 65),Z5489,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1957,(R Z6512 u24 24),Z1957,Z1957⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7260,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z303 7),Z4959,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1119,(R Z5612 u96 96),Z1119,Z1119⟩,⟨(R (R Z2157 u46 46) u58 58),Z6770,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3384,Z7460,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z481 76),(R Z5228 u22 22),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1390,(R Z5826 u50 50),Z1390,Z1390⟩,⟨Z2429,(R Z6890 u24 24),Z2429,Z2429⟩,⟨Z3620,(R (R Z7701 u24 24) u108 108),Z3620,Z3620⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5358 u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1737 u38 38) u50 50),Z6200,(R (R Z1737 u38 38) u50 50),(R (R Z1737 u38 38) u50 50)⟩,⟨Z2666,Z7051,Z2666,Z2666⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4472 u38 38),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5522,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),(R Z6562 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3106,Z7298,Z3106,Z3106⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4981 u96 96),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5648 u53 53) u96 96) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 (R u99 Z2235 99) 107),Z6801,(R u107 (R u99 Z2235 99) 107),(R u107 (R u99 Z2235 99) 107)⟩,⟨Z3443,(R Z7529 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u76 Z574 76),(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1495,Z5976,Z1495,Z1495⟩,⟨Z2484,Z6916,Z2484,Z2484⟩,⟨Z3708,(R Z7732 u24 24),Z3708,Z3708⟩⟩,⟨⟨Z703,(R (R Z5397 u50 50) u90 90),Z703,Z703⟩,⟨Z1759,Z6284,Z1759,Z1759⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7097 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R Z4072 u96 96)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4651 u50 50),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z5547 u53 53) u117 117),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u56 Z2049 56),Z6682,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u126 Z3209 126),Z7364,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5008 u38 38) u53 53) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1244 57),(R (R Z5703 u53 53) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2325,(R Z6839 u28 28),Z2325,Z2325⟩,⟨Z3505,(R Z7588 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z602,(R Z5313 u90 90),Z602,Z602⟩,⟨(R u63 Z1566 63),Z6032,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u121 Z2541 121),Z6946,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3752,(R Z7768 u28 28),Z3752,Z3752⟩⟩,⟨⟨(R u71 Z740 71),Z5426,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1832,Z6352,Z1832,Z1832⟩,⟨(R u56 Z2884 56),Z7143,(R u56 Z2884 56),(R u56 Z2884 56)⟩,(R (R (R Z4240 u22 22) u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4340,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z788,(R Z5462 u38 38),Z788,Z788⟩,⟨(R (R Z1894 u38 38) u53 53),Z6442,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u121 Z2960 121),Z7214,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z287,(R Z4944 u90 90),Z287,Z287⟩,⟨(R Z1073 u117 117),(R Z5593 u96 96),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6733,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3341,(R Z7439 u24 24),Z3341,Z3341⟩⟩,⟨⟨Z450,(R (R (R Z5202 u22 22) u50 50) u90 90),Z450,Z450⟩,⟨Z1368,(R (R Z5770 u53 53) u117 117),Z1368,Z1368⟩,⟨(R u126 Z2393 126),Z6875,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3595,(R (R Z7648 u28 28) u108 108),Z3595,Z3595⟩⟩,⟨⟨Z649,(R (R Z5340 u90 90) u96 96),Z649,Z649⟩,⟨(R u65 Z1694 65),Z6136,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u99 Z2645 99),Z7007,(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3837,Z7834,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4424 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z849 65),(R (R (R Z5495 u50 50) u53 53) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1965,(R Z6524 u24 24),Z1965,Z1965⟩,⟨(R u121 Z3048 121),Z7267,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4964,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1127 u118 118),(R (R Z5626 u50 50) u96 96),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2171,Z6777,Z2171,Z2171⟩,⟨Z3395,(R Z7490 u24 24),Z3395,Z3395⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z5239 u22 22) u96 96),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u76 Z1430 76),(R Z5838 u50 50),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u107 Z2440 107),Z6895,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3637,(R Z7710 u24 24),Z3637,Z3637⟩⟩,⟨⟨Z683,(R (R Z5366 u38 38) u90 90),Z683,Z683⟩,⟨Z1744,Z6232,Z1744,Z1744⟩,⟨(R u20 Z2675 20),Z7059,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4527 u38 38),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5528 u53 53) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2012 71),Z6584,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3121 u108 108),(R Z7322 u28 28),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4986 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),(R Z5661 u38 38),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2256,(R Z6808 u28 28),Z2256,Z2256⟩,⟨Z3452,(R Z7557 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u76 Z580 76),(R Z5275 u22 22),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1499,(R Z5988 u24 24),Z1499,Z1499⟩,⟨Z2495,Z6923,Z2495,Z2495⟩,⟨Z3725,(R Z7740 u28 28),Z3725,Z3725⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5403 u50 50) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1763,Z6300,Z1763,Z1763⟩,⟨(R u56 Z2832 56),(R Z7123 u24 24),(R u56 Z2832 56),(R u56 Z2832 56)⟩,Z4096⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R (R Z4679 u50 50) u53 53) u117 117),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u20 Z974 20),(R (R Z5562 u53 53) u117 117),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2061,(R Z6700 u108 108),Z2061,Z2061⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7368,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z387,(R Z5015 u50 50),Z387,Z387⟩,⟨(R u121 Z1276 121),(R Z5727 u38 38),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2334,(R Z6845 u28 28),Z2334,Z2334⟩,⟨Z3521,(R (R Z7593 u28 28) u108 108),Z3521,Z3521⟩⟩,⟨⟨Z609,(R Z5317 u90 90),Z609,Z609⟩,⟨Z1591,Z6044,Z1591,Z1591⟩,⟨(R Z2556 u117 117),(R Z6961 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3757,Z7775,Z3757,Z3757⟩⟩,⟨⟨(R u71 Z748 71),(R Z5433 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1836,(R Z6362 u28 28),Z1836,Z1836⟩,⟨(R u57 Z2941 57),Z7158,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4263 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4356 u53 53) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z799,Z5468,Z799,Z799⟩,⟨Z1899,Z6460,Z1899,Z1899⟩,⟨(R u121 Z2964 121),Z7236,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z291,(R (R (R Z4948 u53 53) u90 90) u117 117),Z291,Z291⟩,⟨Z1104,(R (R Z5600 u38 38) u96 96),Z1104,Z1104⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6744 u108 108),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3355,(R Z7444 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z460,(R Z5210 u22 22),Z460,Z460⟩,⟨Z1375,(R Z5777 u50 50),Z1375,Z1375⟩,⟨Z2403,Z6881,Z2403,Z2403⟩,⟨Z3611,(R Z7682 u108 108),Z3611,Z3611⟩⟩,⟨⟨Z653,(R (R Z5345 u90 90) u96 96),Z653,Z653⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6172,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u99 Z2651 99),(R Z7032 u108 108),(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3860,(R Z7843 u108 108),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4432 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z856 65),(R (R Z5510 u38 38) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1974 u118 118),(R Z6532 u24 24),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3071,(R Z7287 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z321 71),Z4969,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1143 7),(R (R Z5632 u50 50) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2186 u108 108),(R Z6783 u28 28),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3420,Z7504,Z3420,Z3420⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z5247 u22 22) u38 38),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5853 u50 50) u53 53) u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2461,Z6899,Z2461,Z2461⟩,⟨Z3665,(R Z7722 u24 24),Z3665,Z3665⟩⟩,⟨⟨Z689,(R Z5374 u90 90),Z689,Z689⟩,⟨Z1751,Z6244,Z1751,Z1751⟩,⟨(R u20 Z2686 20),(R Z7072 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩,(R (R Z3958 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4564,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z926 20),(R Z5535 u38 38),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u71 Z2019 71),Z6596,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3195 126),Z7334,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z360 u24 24),Z4995,(R Z360 u24 24),(R Z360 u24 24)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5670,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R (R Z2266 u12 12) u43 43),Z6817,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3469,Z7566,Z3469,Z3469⟩⟩,⟨⟨(R u76 Z589 76),(R Z5290 u22 22),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1547 u90 90) u96 96),Z5998,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R Z2503 u108 108),Z6931,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3730,(R Z7754 u28 28),Z3730,Z3730⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5413 u53 53) u90 90) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u107 (R u99 Z1799 99) 107),Z6316,(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7132 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z4116⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4715 u53 53) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R Z5568 u53 53) u117 117),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z2074,Z6714,Z2074,Z2074⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),(R Z7388 u108 108),(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z415 65),(R Z5030 u50 50),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1282 u90 90),(R (R (R Z5734 u38 38) u53 53) u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2344,(R Z6852 u108 108),Z2344,Z2344⟩,⟨Z3564,Z7597,Z3564,Z3564⟩⟩,⟨⟨Z623,(R Z5322 u90 90),Z623,Z623⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z6060 u24 24),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2602,Z6969,Z2602,Z2602⟩,⟨Z3763,Z7789,Z3763,Z3763⟩⟩,⟨⟨Z758,(R Z5438 u96 96),Z758,Z758⟩,⟨(R u99 Z1847 99),Z6392,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7166,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4287 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4380 u38 38),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z814 1),(R Z5482 u50 50),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1921 u117 117),Z6492,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7247 u24 24),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z295,Z4954,Z295,Z295⟩,⟨Z1110,(R (R Z5606 u38 38) u96 96),Z1110,Z1110⟩,⟨(R u121 Z2128 121),Z6764,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3375,Z7456,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z5216 u22 22) u50 50),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1384,Z5818,Z1384,Z1384⟩,⟨(R u63 Z2415 63),Z6886,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3616,(R (R (R Z7693 u24 24) u28 28) u108 108),Z3616,Z3616⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z5350 u90 90) u96 96),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1714,Z6184,Z1714,Z1714⟩,⟨Z2657,Z7037,Z2657,Z2657⟩,⟨Z3864,(R Z7849 u108 108),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4444 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z878 20),(R (R Z5515 u50 50) u96 96),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R u7 Z1981 7),(R Z6548 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7292,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4975 u53 53) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1149 7),(R (R Z5638 u50 50) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 (R u99 Z2230 99) 107),Z6791,(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨Z3427,(R Z7520 u24 24),Z3427,Z3427⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R (R (R Z5254 u22 22) u53 53) u117 117),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨Z1476,Z5956,Z1476,Z1476⟩,⟨(R (R Z2477 u46 46) u64 64),Z6905,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3691,(R Z7726 u24 24),Z3691,Z3691⟩⟩,⟨⟨Z699,(R Z5390 u90 90),Z699,Z699⟩,⟨Z1755,Z6260,Z1755,Z1755⟩,⟨Z2706,Z7080,Z2706,Z2706⟩,Z4064⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4624,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z958,Z5543,Z958,Z958⟩,⟨Z2030,Z6656,Z2030,Z2030⟩,⟨(R u126 Z3202 126),(R Z7353 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z5002 u38 38),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R Z5693 u50 50),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6834 u24 24),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3475,(R Z7579 u24 24),Z3475,Z3475⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z5296 u22 22),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R u63 Z1560 63),Z6022,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2507,Z6937,Z2507,Z2507⟩,⟨Z3737,(R Z7762 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u7 Z725 7),Z5421,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1818,Z6332,Z1818,Z1818⟩,⟨(R (R Z2876 u120 120) u127 127),Z7139,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4227 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4931 u22 22) u50 50),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z5575 u50 50),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R Z2080 u120 120),Z6718,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3322,(R Z7394 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z424 65),Z5037,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5748 u38 38) u53 53) u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u126 Z2377 126),Z6858,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3570,Z7624,Z3570,Z3570⟩⟩,⟨⟨Z631,(R Z5328 u90 90),Z631,Z631⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6092,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2611 u118 118),(R (R Z6988 u24 24) u108 108),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3789,Z7803,Z3789,Z3789⟩⟩,⟨⟨Z773,Z5449,Z773,Z773⟩,⟨(R u99 Z1854 99),(R Z6406 u24 24),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u121 Z2952 121),Z7172,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R (R Z4300 u53 53) u90 90) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4328 u38 38),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z781 u12 12),(R (R Z5458 u38 38) u50 50),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R Z1870 u108 108),Z6428,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u121 Z2957 121),(R Z7198 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4940 u90 90),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1054,(R Z5590 u96 96),Z1054,Z1054⟩,⟨(R u57 Z2091 57),Z6729,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3335,(R Z7419 u108 108),Z3335,Z3335⟩⟩,⟨⟨Z440,(R (R Z5047 u53 53) u117 117),Z440,Z440⟩,⟨(R Z1364 u28 28),Z5766,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2388 126),Z6869,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3589,(R Z7638 u24 24),Z3589,Z3589⟩⟩,⟨⟨Z644,(R (R Z5334 u50 50) u90 90),Z644,Z644⟩,⟨(R u1 Z1669 1),Z6124,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2635,Z7003,Z2635,Z2635⟩,⟨Z3830,Z7811,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4407 u53 53) u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z843 65),(R (R Z5490 u53 53) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1959,(R Z6514 u24 24),Z1959,Z1959⟩,⟨(R u57 Z3033 57),(R Z7261 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4960 u50 50),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1124 u118 118),(R (R (R Z5613 u53 53) u96 96) u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6771,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3385,Z7466,Z3385,Z3385⟩⟩,⟨⟨Z484,(R (R (R Z5231 u22 22) u53 53) u117 117),Z484,Z484⟩,⟨Z1391,(R (R Z5828 u53 53) u117 117),Z1391,Z1391⟩,⟨(R u107 Z2432 107),(R Z6891 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3632,(R Z7703 u24 24),Z3632,Z3632⟩⟩,⟨⟨Z679,(R (R (R Z5359 u53 53) u90 90) u117 117),Z679,Z679⟩,⟨(R (R Z1738 u38 38) u50 50),Z6212,(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,⟨(R u56 Z2671 56),Z7055,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4487,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z913 u84 84),Z5524,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1997 7),(R Z6568 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3115,Z7302,Z3115,Z3115⟩⟩,⟨⟨Z334,(R Z4983 u96 96),Z334,Z334⟩,⟨(R u71 Z1167 71),(R Z5653 u38 38),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R u107 Z2238 107) u108 108),Z6804,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3445,Z7533,Z3445,Z3445⟩⟩,⟨⟨(R u76 Z575 76),(R Z5270 u22 22),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1496,Z5980,Z1496,Z1496⟩,⟨Z2488,Z6919,Z2488,Z2488⟩,⟨Z3710,(R Z7736 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z704,(R Z5398 u90 90),Z704,Z704⟩,⟨Z1760,Z6292,Z1760,Z1760⟩,⟨Z2825,Z7098,Z2825,Z2825⟩,Z4076⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4659 u53 53) u117 117),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z968 u67 67) u84 84),Z5549,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R Z2052 u38 38),Z6688,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z7365,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u71 Z369 71),(R Z5010 u38 38),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z5713 u38 38) u53 53) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2328,(R Z6840 u28 28),Z2328,Z2328⟩,⟨Z3512,(R Z7589 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z603,(R (R Z5314 u90 90) u96 96),Z603,Z603⟩,⟨(R u63 Z1571 63),Z6038,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u121 Z2542 121),(R Z6955 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3753,Z7771,Z3753,Z3753⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5427 u53 53) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1833,Z6356,Z1833,Z1833⟩,⟨(R u56 (R u54 Z2890 54) 56),Z7144,(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩,(R Z4248 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4343,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z791 76),Z5465,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R Z1895 u38 38) u53 53),Z6448,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R u121 Z2961 121),(R Z7217 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z288,(R Z4945 u90 90),Z288,Z288⟩,⟨(R Z1074 u117 117),(R (R (R Z5594 u53 53) u96 96) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u121 Z2115 121),(R Z6737 u24 24),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3351,(R (R Z7440 u24 24) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z457,(R (R (R (R Z5204 u22 22) u53 53) u90 90) u117 117),Z457,Z457⟩,⟨Z1369,Z5772,Z1369,Z1369⟩,⟨(R u126 Z2394 126),Z6876,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3596,(R Z7650 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z650,(R (R (R Z5341 u38 38) u90 90) u96 96),Z650,Z650⟩,⟨(R u65 Z1695 65),Z6152,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2646,Z7014,Z2646,Z2646⟩,⟨Z3854,Z7835,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4428 u38 38) u96 96),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u65 Z851 65),(R (R Z5499 u53 53) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1968,(R Z6526 u24 24),Z1968,Z1968⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7270,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4966 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1128 u118 118),(R Z5627 u96 96),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2180,Z6778,Z2180,Z2180⟩,⟨Z3412,(R Z7491 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R (R (R Z5241 u22 22) u50 50) u96 96),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z5839 u50 50) u53 53) u117 117),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R Z2451 u127 127),Z6896,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3641,(R Z7718 u24 24),Z3641,Z3641⟩⟩,⟨⟨Z684,(R (R (R Z5367 u38 38) u50 50) u90 90),Z684,Z684⟩,⟨Z1746,Z6234,Z1746,Z1746⟩,⟨(R u56 Z2683 56),Z7063,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4532 u38 38) u50 50),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z917,Z5530,Z917,Z917⟩,⟨(R u71 Z2013 71),(R Z6588 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3123 u108 108),Z7323,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4987 u53 53) u96 96) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),Z5664,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2259,Z6809,Z2259,Z2259⟩,⟨Z3454,Z7559,Z3454,Z3454⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z5286 u22 22) u50 50),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u126 Z1535 126),(R Z5990 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2500,Z6927,Z2500,Z2500⟩,⟨Z3726,(R Z7743 u28 28),Z3726,Z3726⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R (R Z5404 u50 50) u53 53) u90 90) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1764,Z6304,Z1764,Z1764⟩,⟨(R u63 (R u56 Z2834 56) 63),(R (R Z7124 u24 24) u108 108),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,(R Z4100 u50 50)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4695 u53 53) u117 117),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u20 Z980 20),Z5564,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2067,Z6708,Z2067,Z2067⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7372,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z5016,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R (R (R Z5728 u38 38) u53 53) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2336,(R Z6846 u28 28),Z2336,Z2336⟩,⟨Z3522,(R Z7594 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z615,(R Z5319 u90 90),Z615,Z615⟩,⟨(R Z1600 u96 96),Z6046,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2589,Z6962,Z2589,Z2589⟩,⟨Z3759,(R Z7783 u108 108),Z3759,Z3759⟩⟩,⟨⟨(R u71 Z749 71),(R Z5435 u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1837,(R Z6364 u28 28),Z1837,Z1837⟩,⟨(R u57 Z2945 57),(R Z7163 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4264 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4364,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u76 Z802 76),(R (R Z5469 u53 53) u117 117),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1902,Z6472,Z1902,Z1902⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7243 u24 24),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z292,(R Z4950 u90 90),Z292,Z292⟩,⟨Z1105,(R (R Z5601 u38 38) u96 96),Z1105,Z1105⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6749,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3359,(R (R Z7449 u28 28) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R Z461 u12 12),(R Z5212 u22 22),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1376,(R (R Z5779 u53 53) u117 117),Z1376,Z1376⟩,⟨(R u63 Z2404 63),Z6883,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3613,(R Z7683 u108 108),Z3613,Z3613⟩⟩,⟨⟨Z654,(R (R (R Z5346 u50 50) u90 90) u96 96),Z654,Z654⟩,⟨(R u65 Z1703 65),Z6176,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2652,(R Z7033 u108 108),Z2652,Z2652⟩,⟨Z3861,(R Z7844 u108 108),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4440 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z859,(R Z5511 u96 96),Z859,Z859⟩,⟨(R Z1975 u118 118),(R Z6534 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3079,(R Z7288 u108 108),Z3079,Z3079⟩⟩,⟨⟨(R u71 Z322 71),Z4971,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1145 7),(R Z5633 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2187,Z6784,Z2187,Z2187⟩,⟨Z3422,(R (R Z7512 u24 24) u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u76 Z522 76),(R Z5248 u22 22),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5855 u50 50),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2463,Z6900,Z2463,Z2463⟩,⟨Z3666,(R (R Z7723 u24 24) u108 108),Z3666,Z3666⟩⟩,⟨⟨Z692,(R Z5375 u90 90),Z692,Z692⟩,⟨Z1752,Z6248,Z1752,Z1752⟩,⟨Z2694,Z7073,Z2694,Z2694⟩,(R Z4055 u22 22)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4568 u50 50),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z943,(R (R Z5536 u38 38) u50 50),Z943,Z943⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6600,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u126 Z3198 126),(R Z7339 u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4997,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z5680,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R (R Z2267 u12 12) u43 43),(R (R Z6829 u24 24) u28 28),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3470,(R Z7568 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5292 u22 22) u50 50),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1553,Z6008,Z1553,Z1553⟩,⟨Z2504,Z6934,Z2504,Z2504⟩,⟨Z3732,(R (R Z7759 u28 28) u108 108),Z3732,Z3732⟩⟩,⟨⟨(R u7 Z720 7),(R Z5418 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u107 (R u99 Z1805 99) 107),Z6318,(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z7133 u28 28) u108 108),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R Z4195 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4716 u53 53) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R u20 Z996 20) u24 24) u28 28),Z5570,(R (R (R u20 Z996 20) u24 24) u28 28),(R (R (R u20 Z996 20) u24 24) u28 28)⟩,⟨(R Z2077 u120 120),Z6715,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3317,Z7390,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z418 65),Z5031,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1296,(R Z5736 u38 38),Z1296,Z1296⟩,⟨Z2345,Z6854,Z2345,Z2345⟩,⟨Z3566,Z7600,Z3566,Z3566⟩⟩,⟨⟨Z625,(R (R (R Z5323 u53 53) u90 90) u117 117),Z625,Z625⟩,⟨(R (R Z1604 u96 96) u127 127),Z6068,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2607 u118 118),(R Z6978 u108 108),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3764,(R Z7791 u108 108),Z3764,Z3764⟩⟩,⟨⟨Z761,(R (R (R Z5439 u53 53) u96 96) u117 117),Z761,Z761⟩,⟨(R u99 Z1848 99),Z6394,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u121 Z2949 121),(R Z7168 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4288 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4384,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z817 1),(R (R Z5484 u53 53) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1923 u117 117),(R (R Z6494 u24 24) u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z3020 57),(R (R Z7253 u28 28) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z296,(R Z4955 u38 38),Z296,Z296⟩,⟨Z1113,(R Z5609 u96 96),Z1113,Z1113⟩,⟨Z2136,Z6766,Z2136,Z2136⟩,⟨Z3376,(R Z7457 u108 108),Z3376,Z3376⟩⟩,⟨⟨Z473,(R (R (R Z5218 u22 22) u53 53) u117 117),Z473,Z473⟩,⟨Z1385,(R (R Z5819 u53 53) u117 117),Z1385,Z1385⟩,⟨(R u63 Z2417 63),Z6887,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3617,(R (R Z7694 u24 24) u28 28),Z3617,Z3617⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5353 u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1734 u38 38),Z6188,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u99 Z2658 99),Z7044,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3866,(R Z7851 u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4455 u53 53) u96 96) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z897,(R Z5516 u96 96),Z897,Z897⟩,⟨(R u7 Z1986 7),(R Z6550 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7294,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z4977,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),(R (R (R (R Z5639 u50 50) u53 53) u96 96) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 (R u99 Z2232 99) 107),Z6792,(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨Z3428,(R Z7521 u24 24),Z3428,Z3428⟩⟩,⟨⟨(R u107 Z535 107),(R Z5256 u22 22),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1485,Z5964,Z1485,Z1485⟩,⟨(R (R Z2478 u46 46) u64 64),Z6908,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3692,(R (R Z7727 u24 24) u108 108),Z3692,Z3692⟩⟩,⟨⟨Z700,(R (R Z5391 u50 50) u90 90),Z700,Z700⟩,⟨Z1756,Z6272,Z1756,Z1756⟩,⟨(R (R Z2714 u84 84) u120 120),Z7086,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z4065⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4635 u53 53) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z961,Z5544,Z961,Z961⟩,⟨Z2035,Z6664,Z2035,Z2035⟩,⟨(R u126 Z3203 126),(R Z7357 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z5005 u38 38),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1235,(R (R (R Z5694 u50 50) u53 53) u117 117),Z1235,Z1235⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6835 u24 24) u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3500,(R Z7583 u24 24),Z3500,Z3500⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R u63 Z1562 63),Z6024,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u57 Z2521 57),Z6941,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3739,(R (R Z7764 u28 28) u108 108),Z3739,Z3739⟩⟩,⟨⟨(R u71 Z733 71),Z5423,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1829,Z6340,Z1829,Z1829⟩,⟨(R (R Z2877 u117 117) u127 127),Z7140,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R Z4231 u22 22) u50 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4933 u22 22) u53 53) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1047 u22 22) u53 53),(R (R Z5577 u53 53) u117 117),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R Z2081 u120 120),(R Z6720 u24 24),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3323,(R Z7412 u24 24),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5038 u53 53) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5761,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2380 126),(R Z6859 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3572,Z7625,Z3572,Z3572⟩⟩,⟨⟨Z632,(R (R Z5329 u38 38) u90 90),Z632,Z632⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),Z6094,(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,⟨(R Z2612 u118 118),(R Z6990 u24 24),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3823,Z7806,Z3823,Z3823⟩⟩,⟨⟨Z774,(R (R Z5450 u53 53) u117 117),Z774,Z774⟩,⟨Z1856,(R Z6408 u24 24),Z1856,Z1856⟩,⟨(R u121 Z2953 121),Z7173,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4316⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4332,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z783 u12 12),(R Z5459 u38 38),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1871,Z6432,Z1871,Z1871⟩,⟨(R u121 Z2958 121),Z7210,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4941 u38 38) u90 90),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1060,(R Z5591 u96 96),Z1060,Z1060⟩,⟨(R u57 Z2100 57),Z6730,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3337,(R Z7430 u108 108),Z3337,Z3337⟩⟩,⟨⟨Z446,(R (R Z5052 u53 53) u117 117),Z446,Z446⟩,⟨(R Z1365 u28 28),(R Z5768 u50 50),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2390 126),Z6872,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3591,(R (R Z7639 u24 24) u108 108),Z3591,Z3591⟩⟩,⟨⟨Z646,(R (R (R Z5336 u53 53) u90 90) u117 117),Z646,Z646⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z6126 u24 24),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R Z2638 u35 35),Z7004,(R Z2638 u35 35),(R Z2638 u35 35)⟩,⟨Z3833,(R Z7813 u108 108),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4408 u53 53) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),Z5492,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1961,(R Z6516 u24 24),Z1961,Z1961⟩,⟨(R u121 Z3046 121),Z7262,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4961,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1125 u118 118),(R Z5615 u96 96),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6774,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3386,(R Z7484 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z5235 u22 22) u96 96),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1392,Z5830,Z1392,Z1392⟩,⟨(R u107 Z2434 107),Z6892,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3633,(R Z7704 u24 24),Z3633,Z3633⟩⟩,⟨⟨Z680,(R Z5361 u90 90),Z680,Z680⟩,⟨Z1741,Z6216,Z1741,Z1741⟩,⟨(R u56 Z2672 56),Z7056,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4508,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5525,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2007 71),Z6572,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3118 u108 108),(R Z7303 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4984 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1169 71),(R Z5658 u38 38),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2253,Z6805,Z2253,Z2253⟩,⟨Z3446,Z7541,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z5271 u22 22) u50 50),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1497,Z5984,Z1497,Z1497⟩,⟨Z2489,Z6920,Z2489,Z2489⟩,⟨Z3713,(R (R Z7737 u28 28) u108 108),Z3713,Z3713⟩⟩,⟨⟨Z705,(R (R (R Z5399 u53 53) u90 90) u117 117),Z705,Z705⟩,⟨Z1761,Z6294,Z1761,Z1761⟩,⟨(R u63 (R u56 Z2830 56) 63),Z7102,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,Z4084⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4660 u53 53) u117 117),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z969 u67 67),Z5559,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z2057,(R Z6692 u108 108),Z2057,Z2057⟩,⟨(R u63 Z3231 63),(R Z7366 u108 108),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u71 Z370 71),Z5013,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1253 57),(R Z5715 u38 38),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2330,(R Z6843 u28 28),Z2330,Z2330⟩,⟨Z3517,(R Z7591 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z605,(R Z5315 u90 90),Z605,Z605⟩,⟨Z1574,Z6040,Z1574,Z1574⟩,⟨(R u121 Z2547 121),Z6957,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3754,(R Z7772 u108 108),Z3754,Z3754⟩⟩,⟨⟨(R u71 Z745 71),Z5429,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1834,(R Z6358 u24 24),Z1834,Z1834⟩,⟨(R (R u56 (R Z2903 u24 24) 56) u64 64),Z7147,(R (R u56 (R Z2903 u24 24) 56) u64 64),(R (R u56 (R Z2903 u24 24) 56) u64 64)⟩,(R Z4256 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4344,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z795 76),Z5466,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1897 u53 53),(R Z6452 u24 24),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2962 121),Z7222,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z289,(R (R Z4946 u50 50) u90 90),Z289,Z289⟩,⟨(R Z1075 u117 117),(R Z5596 u96 96),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u121 Z2117 121),Z6739,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3352,(R Z7442 u24 24),Z3352,Z3352⟩⟩,⟨⟨Z458,(R Z5208 u22 22),Z458,Z458⟩,⟨Z1372,(R Z5774 u50 50),Z1372,Z1372⟩,⟨Z2396,Z6877,Z2396,Z2396⟩,⟨Z3609,(R Z7674 u108 108),Z3609,Z3609⟩⟩,⟨⟨Z651,(R (R Z5342 u90 90) u96 96),Z651,Z651⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6162,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u99 Z2647 99),Z7015,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3858,Z7836,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z35,(R Z4429 u96 96),Z35,Z35⟩,⟨(R u65 Z853 65),(R (R Z5504 u53 53) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1971 u118 118),(R Z6528 u24 24),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z3059 121),(R Z7279 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4967,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1129,(R (R (R Z5628 u53 53) u96 96) u117 117),Z1129,Z1129⟩,⟨(R Z2183 u108 108),Z6780,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3413,Z7496,Z3413,Z3413⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R (R (R (R Z5243 u22 22) u53 53) u96 96) u117 117),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1447,(R (R Z5843 u53 53) u117 117),Z1447,Z1447⟩,⟨Z2454,(R Z6897 u108 108),Z2454,Z2454⟩,⟨Z3661,(R (R Z7719 u24 24) u108 108),Z3661,Z3661⟩⟩,⟨⟨Z685,(R (R (R (R Z5369 u38 38) u53 53) u90 90) u117 117),Z685,Z685⟩,⟨Z1749,Z6236,Z1749,Z1749⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z7064 u108 108),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4539 u38 38) u53 53) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z922 20),(R Z5532 u38 38),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6592,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7327,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4989 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1175 71),Z5665,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2264 u12 12) u43 43),Z6810,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3456,(R Z7561 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u76 Z584 76),(R Z5287 u22 22),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u126 Z1536 126),(R Z5992 u28 28),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2501 u108 108),(R Z6928 u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3727,(R (R Z7744 u28 28) u108 108),Z3727,Z3727⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5406 u50 50) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u107 (R u99 Z1793 99) 107),(R Z6308 u24 24),(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨(R u63 Z2842 63),(R Z7126 u24 24),(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R (R Z4107 u53 53) u117 117)⟩⟩,⟨⟨⟨Z194,Z4704,Z194,Z194⟩,⟨(R u20 Z986 20),(R Z5566 u50 50),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2069,Z6710,Z2069,Z2069⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7375,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z5019,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),(R Z5730 u38 38),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2339,Z6848,Z2339,Z2339⟩,⟨Z3524,(R Z7595 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z620,(R Z5320 u90 90),Z620,Z620⟩,⟨(R (R Z1601 u96 96) u127 127),Z6052,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2590,Z6966,Z2590,Z2590⟩,⟨Z3760,(R Z7787 u108 108),Z3760,Z3760⟩⟩,⟨⟨(R u71 Z751 71),(R Z5436 u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1838,Z6368,Z1838,Z1838⟩,⟨(R u57 Z2946 57),Z7164,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4284 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4372 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z808 u96 96),Z5471,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1919,Z6476,Z1919,Z1919⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7244 u24 24) u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z293,Z4952,Z293,Z293⟩,⟨Z1107,(R (R (R Z5602 u38 38) u50 50) u96 96),Z1107,Z1107⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6759,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3372,(R Z7451 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z462 u12 12),(R Z5214 u22 22),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1378,(R (R Z5784 u53 53) u117 117),Z1378,Z1378⟩,⟨Z2405,Z6884,Z2405,Z2405⟩,⟨Z3614,(R (R Z7688 u24 24) u28 28),Z3614,Z3614⟩⟩,⟨⟨Z657,(R (R Z5347 u90 90) u96 96),Z657,Z657⟩,⟨(R u65 Z1704 65),Z6178,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u99 Z2655 99),Z7034,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3862,(R Z7845 u108 108),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4441 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z864,(R Z5513 u96 96),Z864,Z864⟩,⟨(R Z1976 u118 118),(R Z6536 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7289 u108 108),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4972,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5634 u53 53) u96 96) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2188 u108 108),Z6788,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3424,(R Z7517 u24 24),Z3424,Z3424⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z5251 u22 22),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R (R Z5858 u50 50) u53 53) u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2472,Z6901,Z2472,Z2472⟩,⟨Z3689,(R Z7724 u24 24),Z3689,Z3689⟩⟩,⟨⟨Z695,(R (R (R Z5378 u53 53) u90 90) u117 117),Z695,Z695⟩,⟨Z1753,(R Z6252 u24 24),Z1753,Z1753⟩,⟨Z2695,Z7077,Z2695,Z2695⟩,(R Z4056 u22 22)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4575 u53 53) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z954,(R (R (R Z5538 u38 38) u53 53) u117 117),Z954,Z954⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z6614 u108 108),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u126 Z3199 126),(R (R Z7349 u24 24) u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4998 u53 53) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5683 u53 53) u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2295,(R Z6830 u24 24),Z2295,Z2295⟩,⟨Z3471,Z7573,Z3471,Z3471⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z5293 u22 22),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1554,Z6012,Z1554,Z1554⟩,⟨(R Z2505 u108 108),(R Z6935 u24 24),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3733,(R Z7760 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u7 Z722 7),Z5419,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u107 (R u99 Z1808 99) 107),Z6320,(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7135 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R Z4196 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4929 u22 22),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,(R Z5572 u50 50),Z1023,Z1023⟩,⟨Z2078,Z6716,Z2078,Z2078⟩,⟨Z3318,(R Z7392 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5032 u53 53) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2346,Z6855,Z2346,Z2346⟩,⟨Z3568,Z7607,Z3568,Z3568⟩⟩,⟨⟨Z626,(R Z5325 u90 90),Z626,Z626⟩,⟨(R Z1605 u127 127),Z6080,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2608 u118 118),Z6980,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3786,(R Z7792 u108 108),Z3786,Z3786⟩⟩,⟨⟨Z768,(R Z5441 u96 96),Z768,Z768⟩,⟨(R u99 Z1850 99),Z6400,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u121 Z2950 121),(R Z7169 u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R (R Z4297 u53 53) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4392,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z823 1),Z5486,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1951,(R (R Z6496 u24 24) u28 28),Z1951,Z1951⟩,⟨(R u57 Z3022 57),(R Z7255 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z298,Z4956,Z298,Z298⟩,⟨Z1114,(R Z5610 u96 96),Z1114,Z1114⟩,⟨Z2140,(R Z6768 u24 24),Z2140,Z2140⟩,⟨Z3380,Z7458,Z3380,Z3380⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z5222 u22 22) u96 96),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1388,Z5821,Z1388,Z1388⟩,⟨(R Z2423 u43 43),Z6888,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3618,(R (R Z7695 u24 24) u28 28),Z3618,Z3618⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5355 u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1735 u38 38) u50 50),(R Z6192 u24 24),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R u99 Z2659 99),Z7048,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4456 u53 53) u96 96) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z909,(R (R (R Z5517 u53 53) u96 96) u117 117),Z909,Z909⟩,⟨(R u7 Z1987 7),(R Z6552 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3102,Z7295,Z3102,Z3102⟩⟩,⟨⟨(R u71 Z331 71),(R Z4979 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),(R (R Z5641 u50 50) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 (R u99 Z2233 99) 107),(R Z6795 u24 24),(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨Z3430,(R Z7526 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z5260 u22 22) u38 38),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1487,Z5968,Z1487,Z1487⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6913 u108 108),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3696,(R (R Z7728 u24 24) u108 108),Z3696,Z3696⟩⟩,⟨⟨Z701,(R (R (R Z5393 u53 53) u90 90) u117 117),Z701,Z701⟩,⟨Z1757,Z6276,Z1757,Z1757⟩,⟨(R (R Z2715 u84 84) u120 120),Z7090,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z4068⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4636 u53 53) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z5545 u50 50),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u56 Z2038 56),Z6672,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u126 Z3205 126),(R (R Z7358 u28 28) u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5006 u38 38) u50 50),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1239 57),(R Z5696 u50 50),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6837 u24 24),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3501,(R (R Z7584 u24 24) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R (R (R Z5303 u22 22) u53 53) u117 117),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R u63 Z1563 63),Z6028,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u57 Z2522 57),(R Z6942 u108 108),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3741,(R (R Z7765 u28 28) u108 108),Z3741,Z3741⟩⟩,⟨⟨(R u71 Z736 71),Z5424,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1830,Z6342,Z1830,Z1830⟩,⟨(R u56 (R u54 Z2879 54) 56),(R Z7141 u108 108),(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩,(R (R (R Z4237 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4937 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1049 u53 53),(R (R Z5582 u53 53) u117 117),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z2082 u120 120),Z6722,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3325,(R Z7413 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z430 65),Z5040,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1341,(R Z5762 u50 50),Z1341,Z1341⟩,⟨(R u126 Z2382 126),Z6860,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3574,Z7626,Z3574,Z3574⟩⟩,⟨⟨Z635,(R Z5330 u90 90),Z635,Z635⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z6100,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2613,(R Z6992 u28 28),Z2613,Z2613⟩,⟨Z3826,(R Z7808 u108 108),Z3826,Z3826⟩⟩,⟨⟨Z778,(R Z5454 u38 38),Z778,Z778⟩,⟨Z1857,(R Z6410 u28 28),Z1857,Z1857⟩,⟨(R u121 Z2954 121),Z7179,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4319 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4337,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u76 Z785 76),(R (R (R Z5460 u38 38) u53 53) u117 117),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1893 u38 38),Z6440,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2959 121),(R Z7211 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4942 u90 90),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1072 u117 117),(R (R Z5592 u50 50) u96 96),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2102 57),Z6732,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3339,(R (R Z7434 u24 24) u28 28),Z3339,Z3339⟩⟩,⟨⟨Z447,(R (R Z5200 u22 22) u90 90),Z447,Z447⟩,⟨Z1367,Z5769,Z1367,Z1367⟩,⟨(R u126 Z2391 126),(R Z6874 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3593,(R Z7642 u24 24),Z3593,Z3593⟩⟩,⟨⟨Z647,(R Z5338 u90 90),Z647,Z647⟩,⟨(R u65 Z1692 65),(R Z6128 u24 24),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u99 Z2642 99),(R Z7005 u108 108),(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3835,Z7815,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4416,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z847 65),(R Z5494 u50 50),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1963,(R (R Z6518 u24 24) u108 108),Z1963,Z1963⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7263,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4962 u53 53) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1126 u118 118),(R Z5625 u96 96),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6775 u108 108),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3388,Z7486,Z3388,Z3388⟩⟩,⟨⟨Z493,(R (R Z5237 u22 22) u96 96),Z493,Z493⟩,⟨Z1393,(R (R Z5833 u53 53) u117 117),Z1393,Z1393⟩,⟨(R u107 Z2438 107),Z6893,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3635,(R (R Z7708 u24 24) u108 108),Z3635,Z3635⟩⟩,⟨⟨Z681,(R (R Z5365 u38 38) u90 90),Z681,Z681⟩,⟨Z1743,Z6226,Z1743,Z1743⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z7058 u28 28),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4524 u38 38),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z915 u90 90),(R Z5526 u50 50),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6580,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R Z3120 u108 108),(R Z7316 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4985 u50 50) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z5659 u38 38) u53 53) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2254,(R Z6807 u24 24),Z2254,Z2254⟩,⟨Z3451,(R Z7553 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u76 Z578 76),(R (R (R Z5273 u22 22) u53 53) u117 117),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1498,(R Z5986 u24 24),Z1498,Z1498⟩,⟨Z2490,(R Z6922 u28 28),Z2490,Z2490⟩,⟨Z3715,(R Z7739 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R u7 Z707 7),(R Z5401 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1762,Z6296,Z1762,Z1762⟩,⟨(R u56 Z2831 56),Z7109,(R u56 Z2831 56),(R u56 Z2831 56)⟩,Z4092⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4668,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u20 Z973 20),(R Z5560 u50 50),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2058,(R Z6694 u108 108),Z2058,Z2058⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7367,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z386,Z5014,Z386,Z386⟩,⟨(R u121 Z1274 121),(R (R Z5726 u38 38) u50 50),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2332,(R (R Z6844 u28 28) u108 108),Z2332,Z2332⟩,⟨Z3519,(R Z7592 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z606,(R (R Z5316 u38 38) u90 90),Z606,Z606⟩,⟨Z1590,Z6042,Z1590,Z1590⟩,⟨(R u121 Z2548 121),(R Z6960 u24 24),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3756,Z7774,Z3756,Z3756⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5432 u38 38) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1835,(R Z6360 u24 24),Z1835,Z1835⟩,⟨(R u57 Z2940 57),(R Z7148 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4260 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4348 u50 50),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z797 76),(R Z5467 u50 50),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1898,(R Z6456 u28 28),Z1898,Z1898⟩,⟨(R u121 Z2963 121),(R Z7234 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z290,(R Z4947 u90 90),Z290,Z290⟩,⟨Z1103,(R (R Z5598 u38 38) u96 96),Z1103,Z1103⟩,⟨(R u121 Z2119 121),Z6743,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3353,(R Z7443 u24 24),Z3353,Z3353⟩⟩,⟨⟨Z459,(R (R Z5209 u22 22) u96 96),Z459,Z459⟩,⟨Z1373,(R (R (R Z5775 u50 50) u53 53) u117 117),Z1373,Z1373⟩,⟨Z2401,(R Z6879 u108 108),Z2401,Z2401⟩,⟨Z3610,(R Z7678 u108 108),Z3610,Z3610⟩⟩,⟨⟨Z652,(R (R Z5344 u90 90) u96 96),Z652,Z652⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6164,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u99 Z2649 99),(R Z7027 u108 108),(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3859,(R Z7838 u108 108),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4431 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z854 65),(R Z5509 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1973 u118 118),(R Z6530 u24 24),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7283 u108 108),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4968 u38 38),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),(R Z5630 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2185 u108 108),(R Z6782 u24 24),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3415,Z7500,Z3415,Z3415⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R (R Z5245 u22 22) u96 96),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1461,(R (R Z5848 u53 53) u117 117),Z1461,Z1461⟩,⟨Z2459,Z6898,Z2459,Z2459⟩,⟨Z3663,(R Z7721 u24 24),Z3663,Z3663⟩⟩,⟨⟨Z687,(R (R Z5371 u38 38) u90 90),Z687,Z687⟩,⟨Z1750,Z6240,Z1750,Z1750⟩,⟨(R u56 (R u20 Z2685 20) 56),Z7070,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,(R Z3922 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4548 u38 38),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z924 20),(R Z5534 u38 38),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u71 Z2018 71),Z6594,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7328 u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4992,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1177,Z5667,Z1177,Z1177⟩,⟨(R (R Z2265 u12 12) u43 43),Z6813,(R (R Z2265 u12 12) u43 43),(R (R Z2265 u12 12) u43 43)⟩,⟨Z3458,(R Z7562 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5288 u22 22) u53 53) u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u126 Z1546 126),Z5996,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2502 u108 108),Z6930,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3729,(R Z7746 u28 28),Z3729,Z3729⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5408 u53 53) u90 90) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u107 (R u99 Z1796 99) 107),(R Z6312 u28 28),(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨(R u63 Z2843 63),(R Z7128 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩,(R (R Z4108 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4713 u53 53) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R u20 Z992 20) u24 24) u28 28),Z5567,(R (R (R u20 Z992 20) u24 24) u28 28),(R (R (R u20 Z992 20) u24 24) u28 28)⟩,⟨Z2071,Z6713,Z2071,Z2071⟩,⟨(R u126 Z3302 126),(R Z7384 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u1 Z398 1),Z5029,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R (R Z5732 u38 38) u50 50),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2342,Z6851,Z2342,Z2342⟩,⟨Z3563,(R Z7596 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z621,(R (R Z5321 u50 50) u90 90),Z621,Z621⟩,⟨(R (R Z1602 u96 96) u127 127),Z6056,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2596,(R Z6967 u108 108),Z2596,Z2596⟩,⟨Z3762,Z7788,Z3762,Z3762⟩⟩,⟨⟨Z754,(R (R Z5437 u50 50) u96 96),Z754,Z754⟩,⟨(R u99 Z1845 99),Z6380,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u57 Z2947 57),Z7165,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4285 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4376,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z811,Z5481,Z811,Z811⟩,⟨(R Z1920 u117 117),Z6484,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7246 u24 24),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z294,(R Z4953 u96 96),Z294,Z294⟩,⟨Z1108,(R (R (R (R Z5604 u38 38) u53 53) u96 96) u117 117),Z1108,Z1108⟩,⟨(R u121 Z2126 121),(R Z6760 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3373,Z7453,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z467 76),(R Z5215 u22 22),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1381,(R Z5817 u50 50),Z1381,Z1381⟩,⟨(R u63 Z2409 63),Z6885,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3615,(R (R Z7692 u24 24) u28 28),Z3615,Z3615⟩⟩,⟨⟨Z663,(R (R (R (R Z5348 u53 53) u90 90) u96 96) u117 117),Z663,Z663⟩,⟨Z1712,Z6180,Z1712,Z1712⟩,⟨(R u99 Z2656 99),Z7036,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3863,Z7846,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4443 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z866 20),(R Z5514 u96 96),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1977,(R Z6538 u28 28),Z1977,Z1977⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7290,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4973 u50 50),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),(R Z5636 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 (R u99 Z2226 99) 107),(R Z6789 u108 108),(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨Z3425,(R (R Z7518 u24 24) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R Z5253 u22 22),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5864 u53 53) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6904,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3690,(R Z7725 u24 24),Z3690,Z3690⟩⟩,⟨⟨Z696,(R Z5380 u90 90),Z696,Z696⟩,⟨Z1754,(R Z6256 u28 28),Z1754,Z1754⟩,⟨Z2700,(R Z7078 u108 108),Z2700,Z2700⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨Z87,Z4623,Z87,Z87⟩,⟨Z956,(R Z5540 u38 38),Z956,Z956⟩,⟨(R u71 Z2023 71),Z6622,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3200 126),(R Z7352 u24 24),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z363 71),Z5000,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z5688,(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2310,(R Z6831 u24 24),Z2310,Z2310⟩,⟨Z3472,(R (R Z7578 u24 24) u28 28),Z3472,Z3472⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R (R (R Z5294 u22 22) u53 53) u117 117),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R u63 Z1557 63),Z6020,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2506 u108 108),(R Z6936 u28 28),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3735,(R Z7761 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u7 Z723 7),(R Z5420 u38 38),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6328,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7137,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R (R Z4203 u22 22) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4930 u22 22),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1044 u22 22),(R (R (R Z5573 u50 50) u53 53) u117 117),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2079 u120 120),Z6717,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3319,(R Z7393 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z422 65),(R Z5036 u50 50),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z5743 u38 38) u53 53) u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2347,Z6857,Z2347,Z2347⟩,⟨Z3569,(R Z7623 u108 108),Z3569,Z3569⟩⟩,⟨⟨Z628,(R (R Z5327 u90 90) u96 96),Z628,Z628⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z6084,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2610,(R Z6984 u24 24),Z2610,Z2610⟩,⟨Z3787,Z7794,Z3787,Z3787⟩⟩,⟨⟨Z772,Z5447,Z772,Z772⟩,⟨(R u99 Z1851 99),Z6404,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u121 Z2951 121),Z7170,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R (R Z4299 u53 53) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4400 u50 50),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z830 1),(R Z5488 u50 50),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1954,(R Z6500 u24 24),Z1954,Z1954⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7257,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z302 7),Z4958,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1116,(R (R Z5611 u50 50) u96 96),Z1116,Z1116⟩,⟨Z2151,(R Z6769 u28 28),Z2151,Z2151⟩,⟨Z3382,Z7459,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z479 76),(R Z5227 u22 22),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1389,(R (R (R Z5824 u50 50) u53 53) u117 117),Z1389,Z1389⟩,⟨(R u107 Z2428 107),Z6889,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3619,(R (R Z7696 u24 24) u28 28),Z3619,Z3619⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5356 u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1736 u50 50),(R Z6196 u28 28),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2661,(R Z7049 u108 108),Z2661,Z2661⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4464 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5519 u96 96),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),(R Z6558 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3104,(R Z7297 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4980 u38 38) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5643 u53 53) u96 96) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2234 107),(R Z6796 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3441,(R (R Z7527 u28 28) u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z5263 u22 22) u38 38),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1490,Z5972,Z1490,Z1490⟩,⟨Z2482,Z6915,Z2482,Z2482⟩,⟨Z3707,(R (R Z7729 u24 24) u108 108),Z3707,Z3707⟩⟩,⟨⟨Z702,(R Z5395 u90 90),Z702,Z702⟩,⟨Z1758,(R Z6280 u108 108),Z1758,Z1758⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7096 u24 24),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R Z4071 u96 96)⟩⟩,⟨⟨⟨Z141,Z4644,Z141,Z141⟩,⟨(R (R Z966 u67 67) u84 84),Z5546,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u56 Z2047 56),Z6680,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3206 126),(R Z7360 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z5007 u38 38),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1242 57),(R (R Z5698 u53 53) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6838 u24 24),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3503,(R Z7586 u24 24),Z3503,Z3503⟩⟩,⟨⟨Z599,(R (R (R Z5308 u22 22) u53 53) u117 117),Z599,Z599⟩,⟨Z1564,Z6030,Z1564,Z1564⟩,⟨(R u121 Z2535 121),Z6945,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3750,(R Z7766 u28 28),Z3750,Z3750⟩⟩,⟨⟨(R u71 Z739 71),(R Z5425 u50 50),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1831,Z6348,Z1831,Z1831⟩,⟨(R u56 (R u54 Z2881 54) 56),Z7142,(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩,(R (R (R Z4239 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨Z247,(R Z4938 u90 90),Z247,Z247⟩,⟨Z1050,(R (R Z5587 u38 38) u96 96),Z1050,Z1050⟩,⟨Z2083,Z6726,Z2083,Z2083⟩,⟨Z3326,Z7414,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z431 65),(R Z5042 u50 50),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1358,Z5763,Z1358,Z1358⟩,⟨(R u126 Z2384 126),Z6861,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3575,(R Z7628 u108 108),Z3575,Z3575⟩⟩,⟨⟨Z637,(R Z5332 u90 90),Z637,Z637⟩,⟨Z1659,Z6108,Z1659,Z1659⟩,⟨Z2620,(R (R Z6997 u28 28) u108 108),Z2620,Z2620⟩,⟨Z3827,Z7809,Z3827,Z3827⟩⟩,⟨⟨(R Z779 u12 12),(R Z5456 u38 38),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1860,(R Z6412 u28 28),Z1860,Z1860⟩,⟨(R u121 Z2955 121),(R Z7184 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4320 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32608 ok32608)
