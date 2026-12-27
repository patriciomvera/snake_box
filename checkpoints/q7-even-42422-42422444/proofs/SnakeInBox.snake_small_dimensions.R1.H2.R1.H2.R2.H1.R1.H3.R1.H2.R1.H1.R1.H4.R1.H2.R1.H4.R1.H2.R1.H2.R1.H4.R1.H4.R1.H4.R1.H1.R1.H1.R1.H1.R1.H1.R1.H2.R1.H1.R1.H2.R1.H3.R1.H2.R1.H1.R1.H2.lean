import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s39728 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457353) (lf 972874287541518372) (lf 90117)) (node (lf 123705863938193) (lf 136347495612427) (lf 123705863938193) (lf 123705863938193)) (node (lf 44535120453701) (lf 134700106678280) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 936845484885409800) (lf 1908841) (lf 1908841))) (node (node (lf 9887580933094851559428) (lf 3408249) (lf 882806693846089776) (lf 9887580933094851559428)) (node (lf 12684976293) (lf 1035913683047989276) (lf 12684976293) (lf 12684976293)) (node (lf 990906280989769868) (lf 1103509462390210586) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1007667) (lf 6125012663782550487052) (lf 1007667) (lf 1007667))) (node (node (lf 14161207443) (lf 102263641554996) (lf 8560181070686570725444) (lf 14161207443)) (node (lf 16711688377) (lf 12885426230) (lf 16711688377) (lf 16711688377)) (node (lf 12618104422856248672278) (lf 1103496270666399806) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007261) (lf 8560081965106489327636) (lf 2007261) (lf 2007261))) (node (node (lf 15944730714125) (lf 1144016568994218042) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691323553) (lf 109956934828104) (lf 106115691323553) (lf 106115691323553)) (node (lf 193520556818464) (lf 1044916484389896200) (lf 193520556818464) (lf 193520556818464)) (node (lf 3162395) (lf 828753601236353050) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335431) (lf 3424597) (lf 828755801064947750) (lf 1335431)) (node (lf 12013838499) (lf 1144037459715145824) (lf 12013838499) (lf 12013838499)) (node (lf 128107132035271) (lf 134704133701640) (lf 128107132035271) (lf 128107132035271)) (node (lf 16644907208) (lf 936853181466918920) (lf 16644907208) (lf 16644907208))) (node (node (lf 90119) (lf 3383707) (lf 972886382974910512) (lf 90119)) (node (lf 3154468903) (lf 442420) (lf 3154468903) (lf 3154468903)) (node (lf 14966989007) (lf 134704671260708) (lf 14966989007) (lf 14966989007)) (node (lf 2007157) (lf 8191102043237306908684) (lf 2007157) (lf 2007157))) (node (node (lf 47832447049751) (lf 425995) (lf 1044953874765250640) (lf 47832447049751)) (node (lf 855787295844221098) (lf 136347495612470) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122610379350171) (lf 999907976779907142) (lf 122610379350171) (lf 122610379350171)) (node (lf 1153061708850118878) (lf 8560226080294565445652) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 103914386137229) (lf 12886040640) (lf 103914386137229) (lf 103914386137229)) (node (lf 5033730115) (lf 1035940071327039564) (lf 5033730115) (lf 5033730115)) (node (lf 141302345441441) (lf 891797393312530440) (lf 141302345441441) (lf 141302345441441)) (node (lf 3211559) (lf 8560172040397571784730) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483200005) (lf 3244383) (lf 936849888703545382) (lf 2483200005)) (node (lf 127005338427555) (lf 85765531271196) (lf 127005338427555) (lf 127005338427555)) (node (lf 12175256455500754599946) (lf 891789700288266252) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 69826438291535) (lf 118760812396552) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1433759) (lf 85771235524636) (lf 909834889216999492) (lf 1433759)) (node (lf 8781505959783715651750) (lf 918844280247222324) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858317001) (lf 999890384996515878) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114800375) (lf 8191237151226128269324) (lf 17114800375) (lf 17114800375))) (node (node (lf 14564139169) (lf 5637586955) (lf 14564139169) (lf 14564139169)) (node (lf 35738356211759) (lf 9150449853951027707962) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832738461) (lf 122060287156318) (lf 14832738461) (lf 14832738461)) (node (lf 3318163) (lf 972868789043773462) (lf 3318163) (lf 3318163))) (node (node (lf 4228112407) (lf 1117002667811340360) (lf 4228112407) (lf 4228112407)) (node (lf 42336097181763) (lf 17046683732) (lf 42336097181763) (lf 42336097181763)) (node (lf 1859747) (lf 999887084514967560) (lf 1859747) (lf 1859747)) (node (lf 3522869) (lf 7674593220167616217120) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1368199) (lf 3285391) (lf 972886382303821862) (lf 1368199)) (node (lf 1333122667527847972) (lf 9371783744745506291740) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 59928820162629) (lf 1103509461987557396) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449747505) (lf 828743704692031500) (lf 7449747505) (lf 7449747505))) (node (node (lf 11879456909) (lf 85770967367708) (lf 122060287705182) (lf 11879456909)) (node (lf 12550824083) (lf 15033172020) (lf 12550824083) (lf 12550824083)) (node (lf 6107619411) (lf 134703463465030) (lf 6107619411) (lf 6107619411)) (node (lf 141303956185273) (lf 7010483405318030360596) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 120407194837147) (lf 864793392365174842) (lf 120407194837147) (lf 120407194837147)) (node (lf 864796144299262110) (lf 112163071557696) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123710025195727) (lf 101164465094664) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293453) (lf 972886381230080022) (lf 3293453) (lf 3293453))) (node (node (lf 53328528777233) (lf 123154362794068) (lf 53328528777233) (lf 53328528777233)) (node (lf 56630151028807) (lf 9150593986731289870426) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407277777095) (lf 882796790993436680) (lf 131407277777095) (lf 131407277777095)) (node (lf 3408193) (lf 7674737335355692335136) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 286731) (lf 3260747) (lf 936849888569327652) (lf 286731)) (node (lf 15101075617) (lf 14630469643) (lf 15101075617) (lf 15101075617)) (node (lf 44535120453641) (lf 134701180551176) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121032807) (lf 104465953177608) (lf 8121032807) (lf 8121032807))) (node (node (lf 10537279629) (lf 3506553) (lf 1044936280431722544) (lf 10537279629)) (node (lf 12685025421) (lf 123155772080156) (lf 12685025421) (lf 12685025421)) (node (lf 5436465227) (lf 1103489671583268896) (lf 5436465227) (lf 5436465227)) (node (lf 111830139851395718072385586) (lf 7453178237092054122508) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1220629) (lf 109960223064116) (lf 8191291225207982391364) (lf 1220629)) (node (lf 11585104751532957909034) (lf 981894675969933366) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16711950553) (lf 1103490773510832196) (lf 16711950553) (lf 16711950553)) (node (lf 2089087) (lf 7305793440084505690132) (lf 2089087) (lf 2089087))) (node (node (lf 1279038238836817932) (lf 900825483422728203) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115557105825) (lf 1117002666804428872) (lf 106115557105825) (lf 106115557105825)) (node (lf 123710025212121) (lf 101165136265224) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326235) (lf 8191102050933888303130) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597579) (lf 3359063) (lf 8191120071929467584550) (lf 1597579)) (node (lf 15235080355) (lf 15436177510) (lf 15235080355) (lf 15235080355)) (node (lf 128107668906181) (lf 122053643190280) (lf 128107668906181) (lf 128107668906181)) (node (lf 15235375275) (lf 891820483057057800) (lf 15235375275) (lf 15235375275))) (node (node (lf 81605370723245044590002182) (lf 3506559) (lf 8560226095687728234544) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 102260353220660) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 1103478676869480486) (lf 16040714443) (lf 16040714443)) (node (lf 2040053) (lf 8191120057635816423436) (lf 2040053) (lf 2040053))) (node (node (lf 10256777044239291965446) (lf 136348502523956) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 855786745484361882) (lf 1117012562409111606) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245001371) (lf 1103496271471706186) (lf 122610245001371) (lf 122610245001371)) (node (lf 1148553160883421374) (lf 6125012669280108625942) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 8117414157133615939732) (lf 1144019866924613639) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5570617411) (lf 123158993305676) (lf 5570617411) (lf 5570617411)) (node (lf 9445746397716005191840) (lf 1044919782924828680) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3408169) (lf 972891879056736282) (lf 3408169) (lf 3408169)))) (node (node (node (lf 11074117765) (lf 3375457) (lf 1071957877524906022) (lf 11074117765)) (node (lf 126455515504774) (lf 1035913683047710748) (lf 126455515504774) (lf 126455515504774)) (node (lf 13758980291) (lf 999876090942701580) (lf 13758980291) (lf 13758980291)) (node (lf 16040911055) (lf 1044949469739221000) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 837755301658050588) (lf 1071964475802632260) (lf 1187857)) (node (lf 4362477615) (lf 13422362676) (lf 4362477615) (lf 4362477615)) (node (lf 114912724066449) (lf 1103509463463952426) (lf 114912724066449) (lf 114912724066449)) (node (lf 2039929) (lf 8191246158425383026700) (lf 2039929) (lf 2039929))) (node (node (lf 118759605059732) (lf 119852807667723) (lf 118759605059732) (lf 118759605059732)) (node (lf 69823216705591) (lf 1035930175722389562) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701915) (lf 127557845344360) (lf 69825498701915) (lf 69825498701915)) (node (lf 3514795) (lf 855785094336987158) (lf 3514795) (lf 3514795))) (node (node (lf 10805829783) (lf 981896874993221643) (lf 10805829783) (lf 10805829783)) (node (lf 97926090784102505085681668) (lf 14630469718) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029942616103) (lf 101166075904008) (lf 61029942616103) (lf 61029942616103)) (node (lf 3522871) (lf 7305676353091263610912) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9740205138888510980100) (lf 3408241) (lf 8191291208715307974694) (lf 9740205138888510980100)) (node (lf 10994520702000933650442) (lf 9371810766343270563868) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12249124497688531386380) (lf 1103489670912180246) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1657385143260479568) (lf 7453151215494289850380) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 14027202705) (lf 1008892084880637963) (lf 1071984267011932264) (lf 14027202705)) (node (lf 1387172460461703188) (lf 1144040757645852724) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 119860928987282) (lf 114361558327376) (lf 119860928987282) (lf 119860928987282)) (node (lf 9445854497302812360888) (lf 6493992585651732906004) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 102815008776339) (lf 102263641767994) (lf 102815008776339) (lf 102815008776339)) (node (lf 1144019871287591070) (lf 12885606464) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 140202833862815) (lf 999876089398525960) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244303) (lf 8191291199919214952470) (lf 3244303) (lf 3244303))) (node (node (lf 10625756950164884652048) (lf 136348502523988) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 98531217785703672605851654) (lf 9371981937213971415130) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608413863) (lf 118758396182536) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522881) (lf 6494001601647080685604) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457357) (lf 8560145024297365651492) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 1117012562409111563) (lf 2617548835) (lf 2617548835)) (node (lf 57729259970569) (lf 134701985955848) (lf 57729259970569) (lf 57729259970569)) (node (lf 860233) (lf 114361557975048) (lf 860233) (lf 860233))) (node (node (lf 112710479093893) (lf 3375485) (lf 8560145030894435418160) (lf 112710479093893)) (node (lf 103365905563788) (lf 139648446742556) (lf 103365905563788) (lf 103365905563788)) (node (lf 5302214727) (lf 134704671227936) (lf 5302214727) (lf 5302214727)) (node (lf 2007219) (lf 6125039685380314759180) (lf 2007219) (lf 2007219))) (node (node (lf 46732801122309) (lf 9060384820) (lf 8560289157077627813956) (lf 46732801122309)) (node (lf 94905178124557991190806554) (lf 1117004865827602486) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52232909905947) (lf 1103509465208782916) (lf 52232909905947) (lf 52232909905947)) (node (lf 14093884496544902398014) (lf 8560172037099036901396) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 86322065875085) (lf 105558888153099) (lf 86322065875085) (lf 86322065875085)) (node (lf 7121298999747529801888) (lf 9150566955237920948296) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 141302345490649) (lf 936831191234035720) (lf 141302345490649) (lf 141302345490649)) (node (lf 3473693) (lf 7674638252865355120666) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 7674638259462424887334) (lf 7158066364012550996100)) (node (lf 3557072931) (lf 16644137080) (lf 3557072931) (lf 3557072931)) (node (lf 1044949476249747652) (lf 1103463281961631756) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15168258218) (lf 999906875724562440) (lf 15168258218) (lf 15168258218))) (node (node (lf 1433745) (lf 9060139019) (lf 882809992917844030) (lf 1433745)) (node (lf 12819243183) (lf 1144016568389681204) (lf 12819243183) (lf 12819243183)) (node (lf 1712209) (lf 101166210834470) (lf 1712209) (lf 1712209)) (node (lf 8121147479) (lf 855785093665898508) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416376981) (lf 102263641554998) (lf 12416376981) (lf 12416376981)) (node (lf 1581245) (lf 16643981366) (lf 1581245) (lf 1581245)) (node (lf 999920078253801626) (lf 134704671621200) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 17249018081) (lf 7305631311597431685142) (lf 17249018081) (lf 17249018081))) (node (node (lf 1302559) (lf 109960223162440) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 704596) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 792721498568917000) (lf 1859683) (lf 1859683)) (node (lf 3244331) (lf 6125057710773940551712) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 8191210143922015158310) (lf 13221798021)) (node (lf 7046750245) (lf 85767678771228) (lf 7046750245) (lf 7046750245)) (node (lf 14698504387) (lf 747678910258659348) (lf 14698504387) (lf 14698504387)) (node (lf 140203773452495) (lf 1071978764487606280) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5435957261) (lf 864776899690758172) (lf 999907981276201030) (lf 5435957261)) (node (lf 12953460881) (lf 688180) (lf 12953460881) (lf 12953460881)) (node (lf 8265082710607389065360) (lf 1103496269726875696) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 206716307144808) (lf 8560199054298754662412) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 50031738724379) (lf 1105974) (lf 50031738724379) (lf 50031738724379)) (node (lf 96114251522628260181950494) (lf 123157785346106) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825498701903) (lf 1103512766159634536) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211529) (lf 999900282413105174) (lf 3211529) (lf 3211529))) (node (node (lf 12819095707) (lf 13690830859) (lf 12819095707) (lf 12819095707)) (node (lf 112163609419970) (lf 1035951066443415638) (lf 112163609419970) (lf 112163609419970)) (node (lf 56631493189671) (lf 936838887815544840) (lf 56631493189671) (lf 56631493189671)) (node (lf 3473723) (lf 936849888300892192) (lf 3473723) (lf 3473723)))) (node (node (node (lf 352267) (lf 3506545) (lf 1071975469710950438) (lf 352267)) (node (lf 1433771) (lf 109961632350236) (lf 1433771) (lf 1433771)) (node (lf 112713566560397) (lf 134704671146006) (lf 112713566560397) (lf 112713566560397)) (node (lf 1657384043480219696) (lf 8559955859918876213260) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1812111379) (lf 1035913685262712860) (lf 972886383914434622) (lf 1812111379)) (node (lf 30239992635415) (lf 102260219002934) (lf 30239992635415) (lf 30239992635415)) (node (lf 1531287650685190164) (lf 122058139721822) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 1040507) (lf 828753600833699860) (lf 1040507) (lf 1040507))) (node (node (lf 6862900449933387776138) (lf 102260353220619) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 175926223028272) (lf 9371954901322555981888) (lf 175926223028272) (lf 175926223028272)) (node (lf 1008928926708908190) (lf 747678904554258440) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195157) (lf 6272613645666841002010) (lf 3195157) (lf 3195157))) (node (node (lf 106113677910173) (lf 119855827861590) (lf 106113677910173) (lf 106113677910173)) (node (lf 127007083520195) (lf 9371981940512506298464) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407143297191) (lf 792726996127137800) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227973) (lf 972868789983297572) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335429) (lf 3260753) (lf 972891879727824932) (lf 1335429)) (node (lf 6644097059) (lf 15033171979) (lf 6644097059) (lf 6644097059)) (node (lf 114912455614661) (lf 108859503460360) (lf 114912455614661) (lf 114912455614661)) (node (lf 16644907238) (lf 130854232637448) (lf 16644907238) (lf 16644907238))) (node (node (lf 139275) (lf 3473789) (lf 8191237171017337569328) (lf 139275)) (node (lf 3288719403) (lf 112155286749236) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 1103478676735262756) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 828753600296828940) (lf 1859795) (lf 1859795))) (node (node (lf 10537312389) (lf 119855827861556) (lf 999917877820375110) (lf 10537312389)) (node (lf 103916399583387) (lf 139646433132598) (lf 103916399583387) (lf 103916399583387)) (node (lf 12765696389844702937114) (lf 1103496271203270726) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 140204310388959) (lf 8560181044298291658772) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 121506572230797) (lf 1008911876090232843) (lf 121506572230797) (lf 121506572230797)) (node (lf 9445602264933327044768) (lf 136352864600136) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 123709890961617) (lf 720660604922314760) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211553) (lf 7674701303260138422298) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630585349) (lf 3490139) (lf 855785095410728998) (lf 4630585349)) (node (lf 3691372583) (lf 1117019160485757030) (lf 3691372583) (lf 3691372583)) (node (lf 1663051) (lf 1103475376589717516) (lf 1663051) (lf 1663051)) (node (lf 8523735143) (lf 118760543928328) (lf 8523735143) (lf 8523735143))) (node (node (lf 1695883) (lf 9060401163) (lf 999903583229689918) (lf 1695883)) (node (lf 16040452267) (lf 981890277923356724) (lf 16040452267) (lf 16040452267)) (node (lf 5436448841) (lf 1103496269055787046) (lf 5436448841) (lf 5436448841)) (node (lf 8523800631) (lf 936849886958714892) (lf 8523800631) (lf 8523800631))) (node (node (lf 14564139159) (lf 105557411676171) (lf 14564139159) (lf 14564139159)) (node (lf 35738356244535) (lf 7527136375461634375738) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853197) (lf 1103509466014089296) (lf 14832853197) (lf 14832853197)) (node (lf 3162371) (lf 828753600967917590) (lf 3162371) (lf 3162371))) (node (node (lf 6375612447) (lf 1008916274136809483) (lf 6375612447) (lf 6375612447)) (node (lf 15235342531) (lf 1117012562409111636) (lf 15235342531) (lf 15235342531)) (node (lf 1892579) (lf 891800691847462920) (lf 1892579) (lf 1892579)) (node (lf 3391797) (lf 6272640670563140157472) (lf 3391797) (lf 3391797)))) (node (node (node (lf 188423) (lf 3424615) (lf 972885282792177702) (lf 188423)) (node (lf 3288637449) (lf 1035913683047727132) (lf 3288637449) (lf 3288637449)) (node (lf 59928820162635) (lf 1103489670777962516) (lf 59928820162635) (lf 59928820162635)) (node (lf 7449976913) (lf 6051198665889813790732) (lf 7449976913) (lf 7449976913))) (node (node (lf 3288604689) (lf 918820094950866972) (lf 118761215950928) (lf 3288604689)) (node (lf 3959857203) (lf 704564) (lf 3959857203) (lf 3959857203)) (node (lf 1008921229187940496) (lf 1103512762401538096) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 136905775456473) (lf 7231799298206673846292) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 85232590957989897477251082) (lf 136348502523958) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 140200686117039) (lf 139650460008506) (lf 140200686117039) (lf 140200686117039)) (node (lf 105784551419033653416149022) (lf 720652908340805640) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178765) (lf 7674728322658879438870) (lf 3178765) (lf 3178765))) (node (node (lf 14966841503) (lf 9060401236) (lf 14966841503) (lf 14966841503)) (node (lf 112163408068740) (lf 1144040757645852758) (lf 112163408068740) (lf 112163408068740)) (node (lf 131407277777123) (lf 765703198936973320) (lf 131407277777123) (lf 131407277777123)) (node (lf 3277119) (lf 8560145022098342395936) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1400971) (lf 3473779) (lf 1044936280029069354) (lf 1400971)) (node (lf 12550791339) (lf 8486421093999130017820) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301325) (lf 134702523695130) (lf 121510062301325) (lf 121510062301325)) (node (lf 974931) (lf 7010438364923710062604) (lf 974931) (lf 974931))) (node (node (lf 12013707411) (lf 1144000076319801372) (lf 999917877283504190) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 1116994970222805046) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232641372183) (lf 130854232744046) (lf 52232641372183) (lf 52232641372183)) (node (lf 208915397509228) (lf 8560036929110215540756) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 8043618172539877081226) (lf 1008908580172857402) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691421857) (lf 9371981922920320254016) (lf 106115691421857) (lf 106115691421857)) (node (lf 1144036915530023070) (lf 891794094777597960) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3227927) (lf 7674566195271317061658) (lf 3227927) (lf 3227927))) (node (node (lf 10805813393) (lf 123151745466379) (lf 10805813393) (lf 10805813393)) (node (lf 1035937878814244998) (lf 16442679304) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8781695141208057757862) (lf 855780690384781320) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3260743) (lf 7010555471708161441828) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 155653) (lf 3162443) (lf 8560081973902582349860) (lf 155653)) (node (lf 123708011454621) (lf 139647037456470) (lf 123708011454621) (lf 123708011454621)) (node (lf 57729259987013) (lf 134700240912392) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121032807) (lf 118759067353096) (lf 8121032807) (lf 8121032807))) (node (node (lf 81000833945388945089052676) (lf 3424633) (lf 891813893100847152) (lf 81000833945388945089052676)) (node (lf 11476967565) (lf 8265123215508996046876) (lf 11476967565) (lf 11476967565)) (node (lf 990904631520952460) (lf 1103472079396962336) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 811091) (lf 6272586616372495335436) (lf 811091) (lf 811091))) (node (node (lf 12013756563) (lf 102258474123275) (lf 7674755369545411149892) (lf 12013756563)) (node (lf 16644571321) (lf 1035933474257109046) (lf 16644571321) (lf 16644571321)) (node (lf 12618104419007622332438) (lf 134704671473726) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007229) (lf 891813891221798932) (lf 2007229) (lf 2007229))) (node (node (lf 18143888187405) (lf 1144016568389681163) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197744801) (lf 981894675970031688) (lf 141300197744801) (lf 141300197744801)) (node (lf 1585320401457250336) (lf 693636807732150280) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3195163) (lf 7010510430214329516058) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597575) (lf 3473749) (lf 7010528451209908797478) (lf 1597575)) (node (lf 15235063971) (lf 1144037459110920203) (lf 15235063971) (lf 15235063971)) (node (lf 128107668906183) (lf 14496473096) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040878283) (lf 118760006991880) (lf 16040878283) (lf 16040878283))) (node (node (lf 253963) (lf 3408255) (lf 8560181059691454447664) (lf 253963)) (node (lf 4228243499) (lf 126450682740788) (lf 4228243499) (lf 4228243499)) (node (lf 16040730831) (lf 1103503965503078436) (lf 16040730831) (lf 16040730831)) (node (lf 991349) (lf 7010528436916257636364) (lf 991349) (lf 991349))) (node (node (lf 10256632915856606773254) (lf 1138740) (lf 8560289163674697580624) (lf 10256632915856606773254)) (node (lf 855787295844221082) (lf 139646433148982) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 121510733373595) (lf 1103509465343000646) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153061708850118846) (lf 8781587009179482718228) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 121506572181645) (lf 1035933476472012864) (lf 121506572181645) (lf 121506572181645)) (node (lf 5570601027) (lf 13690912844) (lf 5570601027) (lf 5570601027)) (node (lf 141302345375905) (lf 909811792090447880) (lf 141302345375905) (lf 141302345375905)) (node (lf 3227943) (lf 7674737332057157451802) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630683653) (lf 3277151) (lf 118759605190694) (lf 4630683653)) (node (lf 95668720124038) (lf 85767544537116) (lf 95668720124038) (lf 95668720124038)) (node (lf 120410416455883) (lf 936825696159399948) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826438291503) (lf 1044946171204288520) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1695903) (lf 85770967105564) (lf 936856486981271620) (lf 1695903)) (node (lf 1450033) (lf 109956800512052) (lf 1450033) (lf 1450033)) (node (lf 123709085573325) (lf 1103509463195516966) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712130791) (lf 7453376395475658784780) (lf 16712130791) (lf 16712130791))) (node (node (lf 101165808402580) (lf 9060401206) (lf 101165808402580) (lf 101165808402580)) (node (lf 69823350956087) (lf 109963645616186) (lf 69823350956087) (lf 69823350956087)) (node (lf 1008927827197264028) (lf 134705074339934) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3350935) (lf 8191102048734865047574) (lf 3350935) (lf 3350935))) (node (node (lf 6375596055) (lf 1144024265575612488) (lf 6375596055) (lf 6375596055)) (node (lf 46734143692867) (lf 1144040757645852756) (lf 46734143692867) (lf 46734143692867)) (node (lf 1892455) (lf 1044923081459761160) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 972868789714862112) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1630343) (lf 3309935) (lf 8191246172719034187814) (lf 1630343)) (node (lf 1333122667527847944) (lf 8043645193033766928412) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 44535388872717) (lf 747680009770287126) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315726417) (lf 7010429357724455305228) (lf 7315726417) (lf 7315726417))) (node (node (lf 14026940557) (lf 85767678558219) (lf 127557845844072) (lf 14026940557)) (node (lf 102266595197074) (lf 15435874356) (lf 102266595197074) (lf 102266595197074)) (node (lf 5839151123) (lf 108864000188486) (lf 5839151123) (lf 5839151123)) (node (lf 141303956054201) (lf 972865490374623252) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 102814874558611) (lf 900822189115768890) (lf 102814874558611) (lf 102814874558611)) (node (lf 1144019871287689390) (lf 9371864829330008408128) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 140202833862875) (lf 891789696731021320) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326221) (lf 8191246163922941165590) (lf 3326221) (lf 3326221))) (node (node (lf 53330676293661) (lf 1106004) (lf 53330676293661) (lf 53330676293661)) (node (lf 56630687899719) (lf 126458467762266) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407277777063) (lf 891803990382395400) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440961) (lf 8191246169420499304480) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 548875) (lf 3342667) (lf 118759605174308) (lf 548875)) (node (lf 123708011454609) (lf 14630871130) (lf 123708011454609) (lf 123708011454609)) (node (lf 57729259986953) (lf 134701314785288) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274569) (lf 107764488110088) (lf 7047274569) (lf 7047274569))) (node (node (lf 112710479126669) (lf 3539321) (lf 1071957878195994672) (lf 112710479126669)) (node (lf 12684927117) (lf 8486511165991677591580) (lf 12684927117) (lf 12684927117)) (node (lf 5436465223) (lf 1103490771094913056) (lf 5436465223) (lf 5436465223)) (node (lf 2023669) (lf 7674539165976971395084) (lf 2023669) (lf 2023669))) (node (node (lf 46731190509587) (lf 109955995041803) (lf 8560226106682844512324) (lf 46731190509587)) (node (lf 11585104751532957909018) (lf 13422362678) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16711885001) (lf 1103496271069052996) (lf 16711885001) (lf 16711885001)) (node (lf 69826438225983) (lf 7674728321559367811092) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1279039888305586188) (lf 918839882200645643) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115288670369) (lf 1144024264971305032) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025212113) (lf 882787994900283400) (lf 123710025212113) (lf 123710025212113)) (node (lf 3375389) (lf 7674611231267590848538) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335443) (lf 3408215) (lf 828759099599880230) (lf 1335443)) (node (lf 12013887651) (lf 16643981319) (lf 12013887651) (lf 12013887651)) (node (lf 128107668971721) (lf 134705073340424) (lf 128107668971721) (lf 128107668971721)) (node (lf 15973761226) (lf 909834881834975240) (lf 15973761226) (lf 15973761226))) (node (node (lf 1187979) (lf 3539327) (lf 999917876343980080) (lf 1187979)) (node (lf 7449600047) (lf 981886979388424244) (lf 7449600047) (lf 7449600047)) (node (lf 14966972615) (lf 792724802137096230) (lf 14966972615) (lf 14966972615)) (node (lf 2023543) (lf 8781415867995595816972) (lf 2023543) (lf 2023543))) (node (node (lf 84023517546408279781031942) (lf 136347495333899) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953559227) (lf 15033172022) (lf 12953559227) (lf 12953559227)) (node (lf 120410684874907) (lf 134704671572042) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249067257) (lf 7010456384819777716246) (lf 17249067257) (lf 17249067257))) (node (node (lf 8117414157133615939724) (lf 1144019867529101376) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 6644359235) (lf 126457528238156) (lf 6644359235) (lf 6644359235)) (node (lf 9445746397716005126304) (lf 738678302235164680) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3457321) (lf 8191291202118238208026) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221601413) (lf 3408225) (lf 7305766428382346068006) (lf 13221601413)) (node (lf 1035923583015338118) (lf 837755296490635292) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698520779) (lf 1103509461450686476) (lf 14698520779) (lf 14698520779)) (node (lf 16040911023) (lf 122060286967816) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140957193) (lf 837755296490422283) (lf 909835988728627270) (lf 1140957193)) (node (lf 532529) (lf 13690830900) (lf 532529) (lf 532529)) (node (lf 123709085556881) (lf 134702523875376) (lf 123709085556881) (lf 123709085556881)) (node (lf 1693419988264583272) (lf 8560181039900245147660) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 118759605141654) (lf 119856096297014) (lf 118759605141654) (lf 118759605141654)) (node (lf 69823216705567) (lf 12482953274) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332690001999) (lf 134706148081774) (lf 53332690001999) (lf 53332690001999)) (node (lf 3547567) (lf 882806692101259286) (lf 3547567) (lf 3547567))) (node (node (lf 12819112095) (lf 1008918473160097803) (lf 12819112095) (lf 12819112095)) (node (lf 11953832472922519257092) (lf 1035947767908483158) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 57731273252903) (lf 855774093314916360) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359035) (lf 7305703374689027883040) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1138699) (lf 3441009) (lf 8560226090190170095654) (lf 1138699)) (node (lf 1342097980609806346) (lf 900805693153017884) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 114912724082885) (lf 1103490770423824406) (lf 114912724082885) (lf 114912724082885)) (node (lf 1657385143260479536) (lf 7674512144379207122956) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 936845490254913676) (lf 10469212167) (lf 7305793463174249873470) (lf 936845490254913676)) (node (lf 11363716796102272647188) (lf 1144050653250650164) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1531287650685304900) (lf 16443441336) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 9445854497302812229816) (lf 7674584206371291693076) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 120407194820755) (lf 102260219002891) (lf 120407194820755) (lf 120407194820755)) (node (lf 1144019321196232862) (lf 119859653066816) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 140202699612367) (lf 675621309442588680) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260687) (lf 8560226081394077073430) (lf 3260687) (lf 3260687))) (node (node (lf 87046201075363972919820304) (lf 136347495596043) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 98531217821735768226848774) (lf 126458870415456) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143526599) (lf 999890383049900040) (lf 131407143526599) (lf 131407143526599)) (node (lf 3547567) (lf 828753601907441700) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3178833) (lf 7674728330355460833316) (lf 1106053)) (node (lf 2885984291) (lf 1144034161180262490) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874249) (lf 16443179016) (lf 57729796874249) (lf 57729796874249)) (node (lf 8121032777) (lf 14497021960) (lf 8121032777) (lf 8121032777))) (node (node (lf 13758472325) (lf 3391869) (lf 7305793455477668479024) (lf 13758472325)) (node (lf 103365502861452) (lf 9371981903129110954012) (lf 103365502861452) (lf 103365502861452)) (node (lf 6375989323) (lf 999887086058979360) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 7010483400919983849484) (lf 2023651) (lf 2023651))) (node (node (lf 10182836931262867980292) (lf 5637570571) (lf 8781695121958818873412) (lf 10182836931262867980292)) (node (lf 105016045559979) (lf 119852807913526) (lf 105016045559979) (lf 105016045559979)) (node (lf 52232909840411) (lf 1044942873944719428) (lf 52232909840411) (lf 52232909840411)) (node (lf 141304358887647) (lf 7674737328758622568468) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 103914386186389) (lf 981890277923356683) (lf 103914386186389) (lf 103914386186389)) (node (lf 9445602264933595545776) (lf 123158724870216) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123710025179297) (lf 118757322309640) (lf 123710025179297) (lf 123710025179297)) (node (lf 3490077) (lf 882806692369694746) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3391835) (lf 972874287675736102) (lf 872488965)) (node (lf 11074289796) (lf 17046757502) (lf 11074289796) (lf 11074289796)) (node (lf 1044953874296258756) (lf 1103469879031496716) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 130857051963562) (lf 1044942872669356040) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1695889) (lf 102263641554955) (lf 891817192172601406) (lf 1695889)) (node (lf 16040468655) (lf 918839882200645684) (lf 16040468655) (lf 16040468655)) (node (lf 5436465225) (lf 1103489671985922086) (lf 5436465225) (lf 5436465225)) (node (lf 8121147447) (lf 882806691430170636) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563860629) (lf 102258474139659) (lf 14563860629) (lf 14563860629)) (node (lf 12953559197) (lf 17046683702) (lf 12953559197) (lf 12953559197)) (node (lf 990912328639266970) (lf 118761215451216) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 17249018049) (lf 7674566193072293806102) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214846491) (lf 109956800512011) (lf 2214846491) (lf 2214846491)) (node (lf 15235326147) (lf 126450683002964) (lf 15235326147) (lf 15235326147)) (node (lf 6913024067) (lf 101165807435784) (lf 6913024067) (lf 6913024067)) (node (lf 3260715) (lf 6493992592248802672672) (lf 3260715) (lf 3260715)))) (node (node (node (lf 882795696851353733) (lf 3539297) (lf 8560145025396877279270) (lf 882795696851353733)) (node (lf 3288653833) (lf 981870486713974812) (lf 3288653833) (lf 3288653833)) (node (lf 8043708269824413548682) (lf 1103475377126588436) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 140203773452463) (lf 5534689831825006821388) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2214731785) (lf 900805696441352220) (lf 1044943977549987910) (lf 2214731785)) (node (lf 105564995960976) (lf 126450682986548) (lf 105564995960976) (lf 105564995960976)) (node (lf 941365585509941392) (lf 134704671359024) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 141303956300009) (lf 8781559983183671934988) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 50031738740763) (lf 442379) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691405487) (lf 9371954898024021098554) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825498701855) (lf 666609712007053320) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227913) (lf 1044936278686892054) (lf 3227913) (lf 3227913))) (node (node (lf 14966579355) (lf 1117004866834595916) (lf 14966579355) (lf 14966579355)) (node (lf 918844288368394372) (lf 15435874390) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 61029808136231) (lf 118758261948424) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506491) (lf 1044936279357980704) (lf 3506491) (lf 3506491)))) (node (node (node (lf 614411) (lf 3359091) (lf 8560289140584953397286) (lf 614411)) (node (lf 12550758563) (lf 9150485866255372320796) (lf 12550758563) (lf 12550758563)) (node (lf 121509793849485) (lf 118757323137046) (lf 121509793849485) (lf 121509793849485)) (node (lf 958547) (lf 8781316788803793485836) (lf 958547) (lf 958547))) (node (node (lf 1812127763) (lf 1035913685531148316) (lf 8560181067388035842110) (lf 1812127763)) (node (lf 34638307581975) (lf 1008908577555300406) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641470535) (lf 134705745166440) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007707) (lf 7305658332095684329492) (lf 1007707) (lf 1007707))) (node (node (lf 8043492070650799079562) (lf 981886982408585274) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 175926223028256) (lf 126456722931776) (lf 175926223028256) (lf 175926223028256)) (node (lf 1144037465621479582) (lf 792714901499052040) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3227925) (lf 7010483408616565243930) (lf 3227925) (lf 3227925))) (node (node (lf 123705863954589) (lf 119852807929867) (lf 123705863954589) (lf 123705863954589)) (node (lf 127007486189767) (lf 136354877866086) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805189808295) (lf 101166478606344) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162439) (lf 8191102056431446442020) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597573) (lf 3342673) (lf 8560226089090658467876) (lf 1597573)) (node (lf 3422904355) (lf 1035951068658057312) (lf 3422904355) (lf 3422904355)) (node (lf 119310502125765) (lf 134703462531080) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638249672) (lf 882809985133166600) (lf 15638249672) (lf 15638249672))) (node (node (lf 253969) (lf 3506557) (lf 8560172052492199690288) (lf 253969)) (node (lf 3288719399) (lf 5637586996) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 134702523777060) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 7231871351402665394188) (lf 1859763) (lf 1859763))) (node (node (lf 85771907383428) (lf 119852807651339) (lf 1044953874094161990) (lf 85771907383428)) (node (lf 105015911276699) (lf 119852807929910) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765696388194831515674) (lf 936857582399258694) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 140204310388927) (lf 7674755343157132083220) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 88521223348365) (lf 12885426183) (lf 88521223348365) (lf 88521223348365)) (node (lf 9445602263833815416992) (lf 139651399532616) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 123709890896033) (lf 747682203089190920) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244321) (lf 8191210137324945391642) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1409392645) (lf 3539291) (lf 882806693175001126) (lf 1409392645)) (node (lf 6912663591) (lf 1144040758250029158) (lf 6912663591) (lf 6912663591)) (node (lf 99739700883462732043010058) (lf 1103478675124649996) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449927727) (lf 999907975236206600) (lf 7449927727) (lf 7449927727))) (node (node (lf 1302663) (lf 136348502523915) (lf 1044939579503476798) (lf 1302663)) (node (lf 12819226791) (lf 12885426228) (lf 12819226791) (lf 12819226791)) (node (lf 6510223437) (lf 936839990213214246) (lf 6510223437) (lf 6510223437)) (node (lf 7986798679) (lf 1044936278015803404) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416458901) (lf 109960223064118) (lf 12416458901) (lf 12416458901)) (node (lf 35738356244527) (lf 8265006138411358617658) (lf 35738356244527) (lf 35738356244527)) (node (lf 14832853149) (lf 1044949471014486096) (lf 14832853149) (lf 14832853149)) (node (lf 3195139) (lf 7010510428015306260502) (lf 3195139) (lf 3195139))) (node (node (lf 2080595991) (lf 13422878792) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 15033172052) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 909815090625380360) (lf 15504007363) (lf 15504007363)) (node (lf 3424565) (lf 6494001599448057430048) (lf 3424565) (lf 3424565)))) (node (node (node (lf 319495) (lf 3457383) (lf 8191237165519779430438) (lf 319495)) (node (lf 7046832165) (lf 1144000075715231772) (lf 7046832165) (lf 7046832165)) (node (lf 44535388921869) (lf 1103490770289606676) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449976881) (lf 6124985642184786214924) (lf 7449976881) (lf 7449976881))) (node (node (lf 5436088337) (lf 918820090991050763) (lf 999913478834339920) (lf 5436088337)) (node (lf 3959873587) (lf 126450683002932) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 107764488511556) (lf 1728595) (lf 1728595)) (node (lf 136905775456441) (lf 6125012668180596998164) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85232590957989897410068490) (lf 139647037456438) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200686117023) (lf 9371981919621785370682) (lf 140200686117023) (lf 140200686117023)) (node (lf 105785658228184424664121374) (lf 747674506507681800) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195149) (lf 972885281718435862) (lf 3195149) (lf 3195149))) (node (node (lf 1318945) (lf 5772050443) (lf 1318945) (lf 1318945)) (node (lf 112163609419908) (lf 1144050653250650198) (lf 112163609419908) (lf 112163609419908)) (node (lf 128108608643271) (lf 792724797103849480) (lf 128108608643271) (lf 128108608643271)) (node (lf 3309887) (lf 8781505950983259668512) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1663115) (lf 3506547) (lf 7674737340853250474026) (lf 1663115)) (node (lf 12550758563) (lf 10469670940) (lf 12550758563) (lf 12550758563)) (node (lf 121509793800333) (lf 101165405528090) (lf 121509793800333) (lf 121509793800333)) (node (lf 974899) (lf 8191029985643268849676) (lf 974899) (lf 974899))) (node (node (lf 14161191059) (lf 1144000075715018763) (lf 1044953873557291070) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 918839882200645686) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 65427317907479) (lf 1103489673596534846) (lf 65427317907479) (lf 65427317907479)) (node (lf 2105589) (lf 8781397857995132813332) (lf 2105589) (lf 2105589))) (node (node (lf 1286173) (lf 12482723851) (lf 1286173) (lf 1286173)) (node (lf 106115691389105) (lf 9372062987713613070400) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843297) (lf 936830091722391560) (lf 1843297) (lf 1843297)) (node (lf 3277079) (lf 7305649328194964455450) (lf 3277079) (lf 3277079))) (node (node (lf 12953329821) (lf 1106006) (lf 12953329821) (lf 12953329821)) (node (lf 1035941177416278150) (lf 134699570651148) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9076843046387410583718) (lf 882802288551657480) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342663) (lf 7231916400593078714404) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 548869) (lf 3195211) (lf 855785095276511268) (lf 548869)) (node (lf 12953329809) (lf 139646433148939) (lf 12953329809) (lf 12953329809)) (node (lf 40136939708425) (lf 82471626653704) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274569) (lf 999895880608120840) (lf 7047274569) (lf 7047274569))) (node (node (lf 9887797105876965343236) (lf 3449251) (lf 936849889374634032) (lf 9887797105876965343236)) (node (lf 12685025445) (lf 119857237147676) (lf 12685025445) (lf 12685025445)) (node (lf 990906280989720716) (lf 134702523744288) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 811059) (lf 7010456379322219577356) (lf 811059) (lf 811059))) (node (node (lf 14161240211) (lf 102263909990452) (lf 8560199085085080240196) (lf 14161240211)) (node (lf 1531963) (lf 1116998268757737526) (lf 1531963) (lf 1531963)) (node (lf 136904298930377) (lf 118760007491646) (lf 136904298930377) (lf 136904298930377)) (node (lf 1810621) (lf 936849887495585812) (lf 1810621) (lf 1810621))) (node (node (lf 1279039888305635348) (lf 1144016569262653498) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115557171377) (lf 13422461000) (lf 106115557171377) (lf 106115557171377)) (node (lf 1585320401457250336) (lf 720658405899026440) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3244315) (lf 7305658335394219212826) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1204363) (lf 3490133) (lf 7453250308979743342630) (lf 1204363)) (node (lf 11476983971) (lf 15436144742) (lf 11476983971) (lf 11476983971)) (node (lf 119311039013061) (lf 16443441160) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040878251) (lf 999903577189629960) (lf 16040878251) (lf 16040878251))) (node (node (lf 385035) (lf 3441023) (lf 8781541988576371720240) (lf 385035)) (node (lf 7449468971) (lf 139646432886836) (lf 7449468971) (lf 7449468971)) (node (lf 13893198023) (lf 1103509463061299236) (lf 13893198023) (lf 13893198023)) (node (lf 958549) (lf 7305676342096147333132) (lf 958549) (lf 958549))) (node (node (lf 10256777031044682629126) (lf 126452897726516) (lf 1071978771601277022) (lf 10256777031044682629126)) (node (lf 855787295844155546) (lf 1008926169741606966) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610245066955) (lf 1103512763877933126) (lf 122610245066955) (lf 122610245066955)) (node (lf 1153061708849987774) (lf 999917874464931860) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 6936696433977169445004) (lf 1035933476740448320) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 6644342851) (lf 1117004865827684428) (lf 6644342851) (lf 6644342851)) (node (lf 9445746397716005191888) (lf 936833390257324040) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3260711) (lf 972886381498515482) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 999900283486847014) (lf 4630814725)) (node (lf 1035923583015338118) (lf 85767678754844) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893214411) (lf 1103496267310956556) (lf 13893214411) (lf 13893214411)) (node (lf 13503584176538181550126) (lf 118761215098888) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1695919) (lf 85765531074571) (lf 118760410644548) (lf 1695919)) (node (lf 4362477615) (lf 109956934729780) (lf 4362477615) (lf 4362477615)) (node (lf 123709085573321) (lf 1044926381270302758) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114783975) (lf 7674737324360576057356) (lf 17114783975) (lf 17114783975))) (node (node (lf 118757994446996) (lf 5771804683) (lf 118757994446996) (lf 118757994446996)) (node (lf 69823350956063) (lf 112162668904506) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826911) (lf 122060287205470) (lf 1826911) (lf 1826911)) (node (lf 3449251) (lf 8560036930209727168534) (lf 3449251) (lf 3449251))) (node (node (lf 6375858207) (lf 112155823800331) (lf 6375858207) (lf 6375858207)) (node (lf 46734412128323) (lf 1144050653250650196) (lf 46734412128323) (lf 46734412128323)) (node (lf 57731273482311) (lf 747687700647411720) (lf 57731273482311) (lf 57731273482311)) (node (lf 3408183) (lf 8191102054232423186464) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4899020805) (lf 3342703) (lf 8560181054193896308774) (lf 4899020805)) (node (lf 1333122667527831560) (lf 105563585773596) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 59928820162573) (lf 134702523662358) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315529777) (lf 7231790286609372577804) (lf 7315529777) (lf 7315529777))) (node (node (lf 11879587985) (lf 981870486713761803) (lf 130856380727406) (lf 11879587985)) (node (lf 29140480991253) (lf 16643981364) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698569923) (lf 114361558278224) (lf 14698569923) (lf 14698569923)) (node (lf 136904835801273) (lf 8191075026037589147668) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 120407060603027) (lf 918836587625283642) (lf 120407060603027) (lf 120407060603027)) (node (lf 1144019871287689374) (lf 12885590080) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 123710025195679) (lf 909804095508938760) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162383) (lf 8560181045397803286550) (lf 3162383) (lf 3162383))) (node (node (lf 53330676293649) (lf 688139) (lf 53330676293649) (lf 53330676293649)) (node (lf 56630687883331) (lf 136354072559706) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805324288199) (lf 909818389160312840) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473729) (lf 972891879459389472) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 286739) (lf 3375437) (lf 1044936279626416164) (lf 286739)) (node (lf 8265006124671624773776) (lf 1035947770123173978) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 57729796874309) (lf 91267719806984) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121032777) (lf 108863999754248) (lf 8121032777) (lf 8121032777))) (node (node (lf 13758505101) (lf 3187075) (lf 7305766433879904206896) (lf 13758505101)) (node (lf 103365905563812) (lf 126454307012636) (lf 103365905563812) (lf 103365905563812)) (node (lf 6376005711) (lf 936836691275677728) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 8191048000041778364428) (lf 2007267) (lf 2007267))) (node (node (lf 46732801122323) (lf 112159246352436) (lf 999917877686157380) (lf 46732801122323)) (node (lf 11585104751532957843482) (lf 1144024264971190326) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 136354476007624) (lf 134704671522884) (lf 136354476007624) (lf 136354476007624)) (node (lf 14093884496544902529118) (lf 972885281584218132) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88521223397525) (lf 105558753935371) (lf 88521223397525) (lf 88521223397525)) (node (lf 141300197695665) (lf 119860189937736) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025212065) (lf 891795194289242120) (lf 123710025212065) (lf 123710025212065)) (node (lf 3391773) (lf 8191120065332397817882) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597587) (lf 3424599) (lf 7010555472807673069606) (lf 1597587)) (node (lf 8338730055520019054755) (lf 16644104312) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8560262142083443769540) (lf 134705744510984) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15973761194) (lf 936856480001851400) (lf 15973761194) (lf 15973761194))) (node (node (lf 1187975) (lf 85770966892555) (lf 1044953872617766960) (lf 1187975)) (node (lf 11879702699) (lf 12482723892) (lf 11879702699) (lf 11879702699)) (node (lf 16040714439) (lf 101166210785318) (lf 16040714439) (lf 16040714439)) (node (lf 8523817079) (lf 7231916387398939181068) (lf 8523817079) (lf 8523817079))) (node (node (lf 86871553228934) (lf 139647037456436) (lf 86871553228934) (lf 86871553228934)) (node (lf 1548475) (lf 1144037459110920246) (lf 1548475) (lf 1548475)) (node (lf 999920078253867210) (lf 999910175803162698) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 17249067233) (lf 8191048005539336503318) (lf 17249067233) (lf 17249067233))) (node (node (lf 8117414155484147122316) (lf 1144019866924613643) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13356277955) (lf 136353133035596) (lf 13356277955) (lf 13356277955)) (node (lf 9445746397715736690848) (lf 747685501624123400) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3162411) (lf 8560226083593100328986) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074183301) (lf 3440993) (lf 7453340380972290916390) (lf 11074183301)) (node (lf 3288653861) (lf 864776894657511452) (lf 3288653861) (lf 3288653861)) (node (lf 13893198019) (lf 1103512759985618956) (lf 13893198019) (lf 13893198019)) (node (lf 17114718415) (lf 127557845188616) (lf 17114718415) (lf 17114718415))) (node (node (lf 2214731789) (lf 837755301926486044) (lf 936857586492899398) (lf 2214731789)) (node (lf 4362477585) (lf 1144026463994478644) (lf 4362477585) (lf 4362477585)) (node (lf 123709085524113) (lf 1103489672657010736) (lf 123709085524113) (lf 123709085524113)) (node (lf 1693419988264583272) (lf 8781541968785162420236) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 118759605141652) (lf 123154362794038) (lf 118759605141652) (lf 118759605141652)) (node (lf 96114251527134608856825886) (lf 119859250413626) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 69825498701911) (lf 130856380227694) (lf 69825498701911) (lf 69825498701911)) (node (lf 3383707) (lf 891813891356016662) (lf 3383707) (lf 3383707))) (node (node (lf 14966595743) (lf 13690830855) (lf 14966595743) (lf 14966595743)) (node (lf 112713432342723) (lf 1117012562409111638) (lf 112713432342723) (lf 112713432342723)) (node (lf 61029808365639) (lf 891802890870751240) (lf 61029808365639) (lf 61029808365639)) (node (lf 3391803) (lf 882806692772347936) (lf 3391803) (lf 3391803)))) (node (node (node (lf 106507) (lf 3457393) (lf 999917875672891430) (lf 106507)) (node (lf 10994520702000933650442) (lf 8043681221830785957916) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121510062301387) (lf 936831193717538838) (lf 121510062301387) (lf 121510062301387)) (node (lf 1657385143260282928) (lf 972858892767887372) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1204243) (lf 10470088732) (lf 8191237178713918963774) (lf 1204243)) (node (lf 1387172460461588500) (lf 864793387331960886) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1531287650685304852) (lf 14497022075) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 9187586568371679461560) (lf 6272640663966070390804) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 120409073901723) (lf 102263910203450) (lf 120409073901723) (lf 120409073901723)) (node (lf 1581121) (lf 9150566950839874437184) (lf 1581121) (lf 1581121)) (node (lf 140202699612319) (lf 720657306387382280) (lf 140202699612319) (lf 140202699612319)) (node (lf 3293455) (lf 999917874599149590) (lf 3293455) (lf 3293455))) (node (node (lf 10625756967207516225552) (lf 139647037456468) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 98531217821735768159698950) (lf 136354475212896) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 127008828350631) (lf 1044926379994693640) (lf 127008828350631) (lf 127008828350631)) (node (lf 3178821) (lf 7305658340891777351716) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3211601) (lf 7674737337554715590692) (lf 1138821)) (node (lf 2886000675) (lf 1144034160575987723) (lf 2886000675) (lf 2886000675)) (node (lf 12101532530700077023300) (lf 134702925594632) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 136904835915977) (lf 122058139484168) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13758603405) (lf 3416479) (lf 7674728336952530599984) (lf 13758603405)) (node (lf 103365905514636) (lf 102258474139700) (lf 103365905514636) (lf 103365905514636)) (node (lf 7449731147) (lf 1103509462792863776) (lf 7449731147) (lf 7449731147)) (node (lf 2023635) (lf 7305631306099873546252) (lf 2023635) (lf 2023635))) (node (node (lf 10182981046450943836164) (lf 9060401204) (lf 972891882009526342) (lf 10182981046450943836164)) (node (lf 105016045559963) (lf 688182) (lf 105016045559963) (lf 105016045559963)) (node (lf 12765696389844703002698) (lf 1103512763743715396) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 141304358887615) (lf 972886381095862292) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 121506572230805) (lf 981890281211904064) (lf 121506572230805) (lf 121506572230805)) (node (lf 9445602264933595545760) (lf 9150593976835685220424) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 141302345490641) (lf 999881586956746760) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522845) (lf 891813891624452122) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409359877) (lf 3440987) (lf 8191147093527231856678) (lf 1409359877)) (node (lf 1368103) (lf 17046683659) (lf 1368103) (lf 1368103)) (node (lf 1044953874766045382) (lf 1103472078054785036) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 893005) (lf 909835981346619400) (lf 893005) (lf 893005))) (node (node (lf 1302667) (lf 112159246352395) (lf 936853188446388286) (lf 1302667)) (node (lf 11745452199) (lf 105558753935412) (lf 11745452199) (lf 11745452199)) (node (lf 6510223439) (lf 1103490771497566246) (lf 6510223439) (lf 6510223439)) (node (lf 8523800679) (lf 891813890684928012) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416458903) (lf 102263909990454) (lf 12416458903) (lf 12416458903)) (node (lf 1548445) (lf 1144040757645852726) (lf 1548445) (lf 1548445)) (node (lf 999919527894007962) (lf 999913474338046032) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 17248821441) (lf 8191075027137100775446) (lf 17248821441) (lf 17248821441))) (node (node (lf 2214846487) (lf 109960223178824) (lf 2214846487) (lf 2214846487)) (node (lf 13624729795) (lf 136347495612500) (lf 13624729795) (lf 13624729795)) (node (lf 6913024035) (lf 855771894291628040) (lf 6913024035) (lf 6913024035)) (node (lf 3309867) (lf 7305649331493499338784) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1105927) (lf 3195235) (lf 7305793449980110340134) (lf 1105927)) (node (lf 7046832167) (lf 1008892084880850972) (lf 7046832167) (lf 7046832167)) (node (lf 1679437) (lf 134702523645972) (lf 1679437) (lf 1679437)) (node (lf 1144045712428351662) (lf 5682263784414951669772) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 3288473609) (lf 900805692213133323) (lf 1071965575314260038) (lf 3288473609)) (node (lf 1466419) (lf 136347495596084) (lf 1466419) (lf 1466419)) (node (lf 1008921229322190992) (lf 999895882152001584) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 141303956299993) (lf 999917873928060940) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 85231410240267290920763402) (lf 126452897726518) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691405471) (lf 126456320278586) (lf 106115691405471) (lf 106115691405471)) (node (lf 69825364451415) (lf 675616911396012040) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260681) (lf 972881983183503382) (lf 3260681) (lf 3260681))) (node (node (lf 12819095703) (lf 1117004865827602443) (lf 12819095703) (lf 12819095703)) (node (lf 918844288368394372) (lf 16643981398) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108203214782563847118798886) (lf 999889283538255880) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522875) (lf 7305766425083811184672) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1155211) (lf 3391859) (lf 7305703380186586021930) (lf 1155211)) (node (lf 1400995) (lf 8265060165114212745244) (lf 1400995) (lf 1400995)) (node (lf 121510062301381) (lf 1103509462121775126) (lf 121510062301381) (lf 121510062301381)) (node (lf 1007735) (lf 5682272791614206427148) (lf 1007735) (lf 1007735))) (node (node (lf 10134659219) (lf 1116978478555529244) (lf 972891881472655422) (lf 10134659219)) (node (lf 65424633159703) (lf 12482723894) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232641470487) (lf 127555697860712) (lf 52232641470487) (lf 52232641470487)) (node (lf 1007675) (lf 7674593213570546450452) (lf 1007675) (lf 1007675))) (node (node (lf 8043618172539944263818) (lf 981886979388424203) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 175926222913568) (lf 136352327729216) (lf 175926222913568) (lf 175926222913568)) (node (lf 9371954918371161129118) (lf 101165002031112) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3162391) (lf 7305631313796454940698) (lf 3162391) (lf 3162391))) (node (node (lf 12953329823) (lf 119856096297046) (lf 12953329823) (lf 12953329823)) (node (lf 927851487757353094) (lf 139653412798566) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9076870068535266394310) (lf 909820588183601160) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211591) (lf 8560036937906308562980) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138823) (lf 3375445) (lf 999917875538673700) (lf 1138823)) (node (lf 11208532131) (lf 1117015861950873696) (lf 11208532131) (lf 11208532131)) (node (lf 128106595147973) (lf 108859906113544) (lf 128106595147973) (lf 128106595147973)) (node (lf 136355080093896) (lf 891817184522125320) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 385041) (lf 3539325) (lf 7453376415266868084784) (lf 385041)) (node (lf 4228259887) (lf 5771804724) (lf 4228259887) (lf 4228259887)) (node (lf 14027448523) (lf 1103490771363348516) (lf 14027448523) (lf 14027448523)) (node (lf 1728691) (lf 7305658327697637818380) (lf 1728691) (lf 1728691))) (node (node (lf 1237015) (lf 425991) (lf 8560226109981379395658) (lf 1237015)) (node (lf 105015911211163) (lf 704566) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825607806998102042) (lf 134704671539270) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 140204310257855) (lf 972891878654083092) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 103914654638221) (lf 12886007872) (lf 103914654638221) (lf 103914654638221)) (node (lf 1597507) (lf 9150620998433449492552) (lf 1597507) (lf 1597507)) (node (lf 141302345441489) (lf 101165404733448) (lf 141302345441489) (lf 141302345441489)) (node (lf 3277089) (lf 7305793443383040573466) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483134469) (lf 3162463) (lf 891813892429758502) (lf 2483134469)) (node (lf 30239724199971) (lf 1144040758518464614) (lf 30239724199971) (lf 30239724199971)) (node (lf 12175202411205714526218) (lf 134702523580428) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 8523735119) (lf 1044943972181000200) (lf 8523735119) (lf 8523735119))) (node (node (lf 1433735) (lf 85770967089180) (lf 1071961177267748926) (lf 1433735)) (node (lf 16040452263) (lf 1035933474257109044) (lf 16040452263) (lf 16040452263)) (node (lf 6510223433) (lf 134704671277094) (lf 6510223433) (lf 6510223433)) (node (lf 7986798647) (lf 7305766414088694906892) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563942549) (lf 112159246352438) (lf 14563942549) (lf 14563942549)) (node (lf 35738356244511) (lf 105565599039546) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101305037) (lf 1071971068376105040) (lf 15101305037) (lf 15101305037)) (node (lf 3227907) (lf 7305658333195195957270) (lf 3227907) (lf 3227907))) (node (node (lf 4228112411) (lf 13422911560) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 15435874388) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 936836688792256520) (lf 15504007331) (lf 15504007331)) (node (lf 3473717) (lf 828753601639006240) (lf 3473717) (lf 3473717)))) (node (node (node (lf 581639) (lf 3211631) (lf 8560172046994641551398) (lf 581639)) (node (lf 7046733833) (lf 7084387479601361141788) (lf 7046733833) (lf 7046733833)) (node (lf 59928551710789) (lf 936830094205911060) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449944145) (lf 6272559594774731063308) (lf 7449944145) (lf 7449944145))) (node (node (lf 5436219409) (lf 85770967351324) (lf 1044949475108126800) (lf 5436219409)) (node (lf 3691405347) (lf 14630469684) (lf 3691405347) (lf 3691405347)) (node (lf 5839167571) (lf 134703329247300) (lf 5839167571) (lf 5839167571)) (node (lf 136905775325369) (lf 7010456383720266088468) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 87421711769747) (lf 139646432886795) (lf 87421711769747) (lf 87421711769747)) (node (lf 140200551866543) (lf 9372062984415078187066) (lf 140200551866543) (lf 140200551866543)) (node (lf 105785658228184424395685918) (lf 765688905285599240) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244301) (lf 8560172038198548529174) (lf 3244301) (lf 3244301))) (node (node (lf 53328528793629) (lf 119855827861588) (lf 53328528793629) (lf 53328528793629)) (node (lf 1630279) (lf 123159932829786) (lf 1630279) (lf 1630279)) (node (lf 128108608643239) (lf 101166210138120) (lf 128108608643239) (lf 128108608643239)) (node (lf 3350935) (lf 7305793446681575456800) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1155085) (lf 3252619) (lf 8191291210914331230250) (lf 1155085)) (node (lf 11879669925) (lf 1035913683047972892) (lf 11879669925) (lf 11879669925)) (node (lf 990906280989769924) (lf 1103490770692259866) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1007715) (lf 8559964867118130970636) (lf 1007715) (lf 1007715))) (node (node (lf 10403111059) (lf 9060139060) (lf 7674737355146901635140) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 981890277923356726) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 65426780905495) (lf 1103490773108179006) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105565) (lf 7305703368091958116372) (lf 2105565) (lf 2105565))) (node (node (lf 18143888236565) (lf 1035930177937129530) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691389089) (lf 112163608428616) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332689952801) (lf 118757188075528) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293463) (lf 7674584209669826576410) (lf 3293463) (lf 3293463))) (node (node (lf 15100813469) (lf 126452897726550) (lf 15100813469) (lf 15100813469)) (node (lf 1035941177349128326) (lf 16443179131) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870068535266164902) (lf 891809487940616200) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408201) (lf 7305703376888051138596) (lf 3408201) (lf 3408201)))))) (node (node (node (node (node (lf 155659) (lf 3244363) (lf 891813892295540772) (lf 155659)) (node (lf 15100813457) (lf 1008926169741606923) (lf 15100813457) (lf 15100813457)) (node (lf 57729796874311) (lf 134700912082952) (lf 57729796874311) (lf 57729796874311)) (node (lf 860263) (lf 1044931877552914440) (lf 860263) (lf 860263))) (node (node (lf 9731940485) (lf 3473785) (lf 118759605272624) (lf 9731940485)) (node (lf 11879620749) (lf 9150566931048665137180) (lf 11879620749) (lf 11879620749)) (node (lf 1695823) (lf 101165808181280) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 7305604284502109274124) (lf 679987) (lf 679987))) (node (node (lf 7748434236364146507923) (lf 105557411659787) (lf 972891881875308612) (lf 7748434236364146507923)) (node (lf 34638576050203) (lf 109956934729782) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101272265) (lf 1103509464806129726) (lf 15101272265) (lf 15101272265)) (node (lf 140753864720572) (lf 1044936278552674324) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 1279039888305635340) (lf 900825487650652224) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115557171361) (lf 13422477384) (lf 106115557171361) (lf 106115557171361)) (node (lf 193520556703776) (lf 747680004065902600) (lf 193520556703776) (lf 193520556703776)) (node (lf 3277083) (lf 7453232287984164061210) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335435) (lf 3539285) (lf 972870989140803622) (lf 1335435)) (node (lf 12013854883) (lf 15435874315) (lf 12013854883) (lf 12013854883)) (node (lf 128107132035269) (lf 14496522248) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040681643) (lf 1044939574134423560) (lf 16040681643) (lf 16040681643))) (node (node (lf 647215) (lf 3473791) (lf 972891880533131312) (lf 647215)) (node (lf 4228243495) (lf 864793387331960884) (lf 4228243495) (lf 4228243495)) (node (lf 14966972619) (lf 1103512761596231716) (lf 14966972619) (lf 14966972619)) (node (lf 958517) (lf 7453250294686092181516) (lf 958517) (lf 958517))) (node (node (lf 10256777044238822162438) (lf 126453166161972) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 846779546229620890) (lf 14630469686) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610245066907) (lf 936859781019861066) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153061708313116862) (lf 5903651740395191353366) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 8117288054694580748428) (lf 1116998269764829248) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5033746499) (lf 119860458373196) (lf 5033746499) (lf 5033746499)) (node (lf 8302034753247350751392) (lf 118757590777864) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3309863) (lf 7674755346455666966554) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 3342687) (lf 1044936279760633894) (lf 10000375941)) (node (lf 126455045701766) (lf 10469408796) (lf 126455045701766) (lf 126455045701766)) (node (lf 120410282221763) (lf 134704671064076) (lf 120410282221763) (lf 120410282221763)) (node (lf 17114718439) (lf 999913472794427400) (lf 17114718439) (lf 17114718439))) (node (node (lf 7600842271574581133446) (lf 85771235541020) (lf 999906881764573252) (lf 7600842271574581133446)) (node (lf 401455) (lf 981894675969933364) (lf 401455) (lf 401455)) (node (lf 123709085556937) (lf 1103512761730449446) (lf 123709085556937) (lf 123709085556937)) (node (lf 139654621749478) (lf 972886380558991372) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 972878685320429716) (lf 119855827861558) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 34638576148527) (lf 12482936890) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690034775) (lf 134705745428584) (lf 53332690034775) (lf 53332690034775)) (node (lf 3482023) (lf 972874286601994262) (lf 3482023) (lf 3482023))) (node (node (lf 10805829787) (lf 112155958018059) (lf 10805829787) (lf 10805829787)) (node (lf 46734412161093) (lf 1008926169741606998) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029942616135) (lf 792723697592205320) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424567) (lf 8560036935707285307424) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4899086345) (lf 3375473) (lf 972891879862042662) (lf 4899086345)) (node (lf 1400875) (lf 8486367050803601473564) (lf 1400875) (lf 1400875)) (node (lf 12248998395249496195084) (lf 101165137092630) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7047094321) (lf 7305577262904345001996) (lf 7047094321) (lf 7047094321))) (node (node (lf 14027071633) (lf 1008892087498440732) (lf 1044957171689521246) (lf 14027071633)) (node (lf 1387172460461703204) (lf 17046683700) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14698569875) (lf 134704134553680) (lf 14698569875) (lf 14698569875)) (node (lf 9445854497302812360920) (lf 6125057704176870785044) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 120409073885339) (lf 918836583665713163) (lf 120409073885339) (lf 120409073885339)) (node (lf 9371810785588751483038) (lf 1144019866924777536) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 140202833862863) (lf 118756651139080) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211535) (lf 972891878788300822) (lf 3211535) (lf 3211535))) (node (node (lf 10625612834976808796176) (lf 126452897726548) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 98530627489893313900199942) (lf 139652607492186) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805324288167) (lf 936839987327189000) (lf 135805324288167) (lf 135805324288167)) (node (lf 3506497) (lf 1044953871544025120) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 548883) (lf 3391821) (lf 1071957877390688292) (lf 548883)) (node (lf 1335331) (lf 1117012563415990362) (lf 1335331) (lf 1335331)) (node (lf 44535120437257) (lf 134701583253512) (lf 44535120437257) (lf 44535120437257)) (node (lf 991337) (lf 111063023042568) (lf 991337) (lf 991337))) (node (node (lf 10537246853) (lf 3219847) (lf 972881984928333872) (lf 10537246853)) (node (lf 96768433094796) (lf 136349911810076) (lf 96768433094796) (lf 96768433094796)) (node (lf 7449747535) (lf 1103496268653133856) (lf 7449747535) (lf 7449747535)) (node (lf 2007251) (lf 8781343810401557757964) (lf 2007251) (lf 2007251))) (node (node (lf 46732801187861) (lf 112155286732811) (lf 1044953873959944260) (lf 46732801187861)) (node (lf 11585104749883086422042) (lf 13690830902) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1794139) (lf 118760410144836) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902529086) (lf 8191237155624174780436) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88521223397517) (lf 105562176667712) (lf 88521223397517) (lf 88521223397517)) (node (lf 141300197630113) (lf 8486484168583169130568) (lf 141300197630113) (lf 141300197630113)) (node (lf 123710025179345) (lf 909809593067159560) (lf 123710025179345) (lf 123710025179345)) (node (lf 3440925) (lf 7305703371390492999706) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597603) (lf 3490135) (lf 7305703377987562766374) (lf 1597603)) (node (lf 1351717) (lf 16643981323) (lf 1351717) (lf 1351717)) (node (lf 972891882211819716) (lf 134706147213320) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 15973564586) (lf 118760409694216) (lf 15973564586) (lf 15973564586))) (node (node (lf 1302673) (lf 9060122635) (lf 8781695110963702595632) (lf 1302673)) (node (lf 11879702695) (lf 1035930175722176564) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 134702523793446) (lf 16040845519) (lf 16040845519)) (node (lf 8121147495) (lf 7305703363693911605260) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805764245) (lf 139646432870411) (lf 10805764245) (lf 10805764245)) (node (lf 12685107357) (lf 15435874358) (lf 12685107357) (lf 12685107357)) (node (lf 999920078253867162) (lf 1103509465611436106) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 17249067201) (lf 7010483406417541988374) (lf 17249067201) (lf 17249067201))) (node (node (lf 8117414157133615890572) (lf 918844280247222283) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13624713411) (lf 139651667968076) (lf 13624713411) (lf 13624713411)) (node (lf 9445746396616225063072) (lf 765699900402040840) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3195179) (lf 8781587012478017601562) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221666949) (lf 3490145) (lf 972881984257245222) (lf 13221666949)) (node (lf 2617548809) (lf 85767544553500) (lf 2617548809) (lf 2617548809)) (node (lf 14698537163) (lf 1103473178103300116) (lf 14698537163) (lf 14698537163)) (node (lf 17114718383) (lf 1044957166320730120) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288473613) (lf 864776894657298443) (lf 118760544862278) (lf 3288473613)) (node (lf 12953460911) (lf 5772050484) (lf 12953460911) (lf 12953460911)) (node (lf 1008921229322191048) (lf 1103490772168654896) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 206716307161204) (lf 8191264172823892541452) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1269787) (lf 123151745204235) (lf 1269787) (lf 1269787)) (node (lf 96114251527134608588390430) (lf 9150566947541339553850) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332690001951) (lf 1103509466953613406) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178761) (lf 936849887629803542) (lf 3178761) (lf 3178761))) (node (node (lf 10671579287) (lf 13691314252) (lf 10671579287) (lf 10671579287)) (node (lf 112713432342661) (lf 15033172054) (lf 112713432342661) (lf 112713432342661)) (node (lf 61029808365607) (lf 909817289648668680) (lf 61029808365607) (lf 61029808365607)) (node (lf 3440955) (lf 891813892027105312) (lf 3440955) (lf 3440955)))) (node (node (node (lf 221195) (lf 3482023) (lf 1044953871946678310) (lf 221195)) (node (lf 12550791339) (lf 8265042150715703230492) (lf 12550791339) (lf 12550791339)) (node (lf 114912724082829) (lf 1103496267982045206) (lf 114912724082829) (lf 114912724082829)) (node (lf 1657385142991847472) (lf 8191020978444014092300) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1543675923) (lf 10469212171) (lf 7674737351848366751806) (lf 1543675923)) (node (lf 34638307680279) (lf 918836583665713206) (lf 34638307680279) (lf 34638307680279)) (node (lf 12544308434414017740820) (lf 134705074077790) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9445854496202495295672) (lf 6494001592850987663380) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 120409073868947) (lf 102263641784378) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356162593) (lf 123158187999296) (lf 35738356162593) (lf 35738356162593)) (node (lf 1144037465621479630) (lf 738671705165299720) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3326223) (lf 6125039693076896153626) (lf 3326223) (lf 3326223))) (node (node (lf 10805829789) (lf 139646433132555) (lf 10805829789) (lf 10805829789)) (node (lf 113812943986883) (lf 139653010145376) (lf 113812943986883) (lf 113812943986883)) (node (lf 135805726941383) (lf 1071947978161569800) (lf 135805726941383) (lf 135805726941383)) (node (lf 3195205) (lf 7674593222366639472676) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 972886382169604132) (lf 1204357)) (node (lf 3422871587) (lf 15033491552) (lf 3422871587) (lf 3422871587)) (node (lf 12101532530700077023240) (lf 134703328296968) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 136355080093896) (lf 127555697704968) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 7526974222789667537028) (lf 3441021) (lf 972885283463266352) (lf 7526974222789667537028)) (node (lf 1433647) (lf 105557411676212) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 1103473179177041956) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 6272640659568023879692) (lf 2023603) (lf 2023603))) (node (node (lf 10537312403) (lf 5771788299) (lf 8560226107782356140102) (lf 10537312403)) (node (lf 103916399648923) (lf 126450682986550) (lf 103916399648923) (lf 103916399648923)) (node (lf 12765696389844703002650) (lf 936857581996605510) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 141304358756543) (lf 8191246162823429537812) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 103914386186381) (lf 1008911878707740736) (lf 103914386186381) (lf 103914386186381)) (node (lf 9445602264933595480224) (lf 126457259802696) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 123710025113761) (lf 1044917583901540360) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178785) (lf 936849887898239002) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483101701) (lf 3473755) (lf 8560081975002093977638) (lf 2483101701)) (node (lf 3691307043) (lf 17046790270) (lf 3691307043) (lf 3691307043)) (node (lf 1044953874766045380) (lf 1103473177566429196) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1957999) (lf 936857579513495560) (lf 1957999) (lf 1957999))) (node (node (lf 1433739) (lf 9060384779) (lf 118760007991358) (lf 1433739)) (node (lf 12819226795) (lf 105558888153140) (lf 12819226795) (lf 12819226795)) (node (lf 53331750395977) (lf 1103492970520854566) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523800663) (lf 909828289194442764) (lf 8523800663) (lf 8523800663))) (node (node (lf 14563942551) (lf 105562176487478) (lf 14563942551) (lf 14563942551)) (node (lf 1564735) (lf 1144050653250650166) (lf 1564735) (lf 1564735)) (node (lf 15101305051) (lf 1044949470611832912) (lf 15101305051) (lf 15101305051)) (node (lf 1157564758855778496) (lf 8560009908611962896406) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 4228128799) (lf 1008916276754251848) (lf 4228128799) (lf 4228128799)) (node (lf 14161600707) (lf 14630469716) (lf 14161600707) (lf 14161600707)) (node (lf 1594330349826490402) (lf 882793492458504200) (lf 1594330349826490402) (lf 1594330349826490402)) (node (lf 3375413) (lf 8560027928508030550048) (lf 3375413) (lf 3375413)))) (node (node (node (lf 73735) (lf 3359079) (lf 7674728331454972461094) (lf 73735)) (node (lf 7046750217) (lf 10469425180) (lf 7046750217) (lf 7046750217)) (node (lf 44535388921925) (lf 101165002874900) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449976937) (lf 5903624713299868942348) (lf 7449976937) (lf 7449976937))) (node (node (lf 5435957257) (lf 900805696709787676) (lf 936859785516154954) (lf 5435957257)) (node (lf 3691421747) (lf 119852807929908) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229322158224) (lf 1103509463866605616) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141303956299961) (lf 8781650055176219508748) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 85232590831888008332066826) (lf 126453166161974) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200686117051) (lf 136351925076026) (lf 140200686117051) (lf 140200686117051)) (node (lf 69825364451407) (lf 693631310173929480) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326217) (lf 8191210135125922136086) (lf 3326217) (lf 3326217))) (node (node (lf 14966579351) (lf 1144026463994478603) (lf 14966579351) (lf 14966579351)) (node (lf 109964384813188) (lf 17046683734) (lf 109964384813188) (lf 109964384813188)) (node (lf 108203214782563847118569510) (lf 1044925280483049480) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3244351) (lf 972881983854592032) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1269899) (lf 3424627) (lf 936849888971980842) (lf 1269899)) (node (lf 1532075) (lf 112160655638556) (lf 1532075) (lf 1532075)) (node (lf 114912724033677) (lf 765696606900404250) (lf 114912724033677) (lf 114912724033677)) (node (lf 974947) (lf 6272568601973985820684) (lf 974947) (lf 974947))) (node (node (lf 10403094675) (lf 1116978477548142603) (lf 8560226103384309628990) (lf 10403094675)) (node (lf 11437260579116744491030) (lf 1035930175722176566) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 47834326425623) (lf 134706147819630) (lf 47834326425623) (lf 47834326425623)) (node (lf 1007725) (lf 8191102047635353419796) (lf 1007725) (lf 1007725))) (node (node (lf 8043618171440365453450) (lf 981886982677020730) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115691421881) (lf 139650862661696) (lf 106115691421881) (lf 106115691421881)) (node (lf 1144037465621381278) (lf 882786895388639240) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3211543) (lf 7453205266386399789082) (lf 3211543) (lf 3211543))) (node (node (lf 15100813471) (lf 123154362794070) (lf 15100813471) (lf 15100813471)) (node (lf 8486430125394151096454) (lf 139654620758136) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266394278) (lf 101166881308680) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227975) (lf 828759099465662500) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 8560289139485441769508) (lf 1204359)) (node (lf 11476967587) (lf 1117015860944044043) (lf 11476967587) (lf 11476967587)) (node (lf 119311039013063) (lf 134703730999304) (lf 119311039013063) (lf 119311039013063)) (node (lf 136355080093896) (lf 909831583300042760) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 647185) (lf 3359103) (lf 7674737344151785357360) (lf 647185)) (node (lf 7449485359) (lf 119852807667764) (lf 7449485359) (lf 7449485359)) (node (lf 14027448519) (lf 1103496268921569316) (lf 14027448519) (lf 14027448519)) (node (lf 1108019663920054450) (lf 7453232280287582666764) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 47832446984211) (lf 1105972) (lf 999917878491463760) (lf 47832446984211)) (node (lf 102816351084699) (lf 126450683002934) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610379350219) (lf 118760544362566) (lf 122610379350219) (lf 122610379350219)) (node (lf 140203773386943) (lf 8191291198819703324692) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 121506840682637) (lf 12885426187) (lf 121506840682637) (lf 121506840682637)) (node (lf 4765294659) (lf 13690896460) (lf 4765294659) (lf 4765294659)) (node (lf 123709622460577) (lf 882790193923571720) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326241) (lf 7674728324857902694426) (lf 3326241) (lf 3326241)))) (node (node (node (lf 4630618117) (lf 3211615) (lf 909828290939273254) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 1144050653854679160) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175256455500821782538) (lf 1103490769752735756) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 8523735087) (lf 936859778536783880) (lf 8523735087) (lf 8523735087))) (node (node (lf 1695879) (lf 85765396856843) (lf 891820490707484740) (lf 1695879)) (node (lf 16040583343) (lf 1144019866924613684) (lf 16040583343) (lf 16040583343)) (node (lf 101553310987325458780586000) (lf 118758396878886) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986667575) (lf 8191210129628363997196) (lf 7986667575) (lf 7986667575))) (node (node (lf 14564139157) (lf 9060384822) (lf 14564139157) (lf 14564139157)) (node (lf 69823350956091) (lf 8486367067296275890234) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101304989) (lf 1103512764549021776) (lf 15101304989) (lf 15101304989)) (node (lf 3260675) (lf 7674593214670058078230) (lf 3260675) (lf 3260675))) (node (node (lf 6375596059) (lf 1035937874518523976) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 16643981396) (lf 1613893) (lf 1613893)) (node (lf 1859779) (lf 118757993480200) (lf 1859779) (lf 1859779)) (node (lf 3506485) (lf 7305658338692754096160) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1237127) (lf 3244399) (lf 7674737338654227218470) (lf 1237127)) (node (lf 7046832137) (lf 102265050841116) (lf 7046832137) (lf 7046832137)) (node (lf 42336231399437) (lf 1103496267847827476) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449944113) (lf 6493920523659648335884) (lf 7449944113) (lf 7449944113))) (node (node (lf 10805715085) (lf 85767544340491) (lf 1071971072872398928) (lf 10805715085)) (node (lf 12550824099) (lf 1117012562409111604) (lf 12550824099) (lf 12550824099)) (node (lf 6107603027) (lf 107764488560708) (lf 6107603027) (lf 6107603027)) (node (lf 141303956185305) (lf 6125039689778361270292) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 102815008792731) (lf 864793387331960843) (lf 102815008792731) (lf 102815008792731)) (node (lf 140200551866527) (lf 109964048269376) (lf 140200551866527) (lf 140200551866527)) (node (lf 105785658223678075989245982) (lf 792710503452475400) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260685) (lf 7674737329858134196246) (lf 3260685) (lf 3260685))) (node (node (lf 53330676293663) (lf 119852807913483) (lf 53330676293663) (lf 53330676293663)) (node (lf 47834058006599) (lf 8486511200076538052698) (lf 47834058006599) (lf 47834058006599)) (node (lf 135805726957799) (lf 855775192826560520) (lf 135805726957799) (lf 135805726957799)) (node (lf 3375425) (lf 8560172043696106668064) (lf 3375425) (lf 3375425)))) (node (node (node (lf 42333143965709) (lf 3375481) (lf 855785096081817648) (lf 42333143965709)) (node (lf 11879669901) (lf 10469687324) (lf 11879669901) (lf 11879669901)) (node (lf 936861435992506508) (lf 936833392740794394) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1007699) (lf 8781325796003048243212) (lf 1007699) (lf 1007699))) (node (node (lf 12013723795) (lf 3624304651) (lf 972886384317087812) (lf 12013723795)) (node (lf 11437512784544503480342) (lf 1008911876090232886) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12618104422856248672326) (lf 936853183950094398) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2105533) (lf 7674638249566820237332) (lf 2105533) (lf 2105533))) (node (node (lf 18143888236557) (lf 1116994971229945914) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197744825) (lf 9150503904843137646664) (lf 141300197744825) (lf 141300197744825)) (node (lf 193520556818512) (lf 999880487445102600) (lf 193520556818512) (lf 193520556818512)) (node (lf 3326231) (lf 6272640667264605274138) (lf 3326231) (lf 3326231))) (node (node (lf 106113677893777) (lf 136348502523990) (lf 106113677893777) (lf 106113677893777)) (node (lf 1646665) (lf 134699569741832) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 909823886718533640) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424585) (lf 7674638258362913259556) (lf 3424585) (lf 3424585)))))))
set_option maxRecDepth 524288 in
private def p39728 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfea95dc45509a54ae61d38440a56f03a43fb52298fea201644788048fef01e415680c68ed302a491481248ecb02a43b28769111a21f43a787f700d200141f352b581c24ace03082af018d4ac620784bea55f06f403780f305e64912124c06104914ab60198084a55702cc16952a78912015c1d392a6a553015c953c40907d14a962cf84d68edf1dbc05452a380ae0492950c753102d4a7e06080bb04854a763b280a890eb225443a8688a537107c26b529980ae00e42088068a52f0db416947d990c21f6294ac0f3037601c418382f302aa4a14949c7790f09485600880a9242a1cea3dac8450f694a4606284d68fe321f43f8528f843e0a423fdc7dd0ff548ee91d80a88ecf1d9c0545217860e02a490b81548ee300d402b80d302fa01a43b88112a51b49b41ba528ba48e079a944c0570196020403492878ea61d72942c0f302454a0e27085470a2d4a062a38beea4cf01849335279818249e2134c07104d149fe13087ab110d498e3519262a4fb0cfc1b847cd912a1f3293dc05701a606d40f381230ef21e6a3d9c8610f6549e605782d2a4ef0394169527590361f743b143f580c6127c1d683f4a4e71ed44228760a4e30abc169526f841216ba936c8830fc549ae15782428d9b1b34934c6f91102225444947bd8f7a1eae43787aaa40f02a490380688e931d244125267855e480a932c4d90b01498e35686cca4c3228c419c8951065497e21084d2a4bb0b2c1b84883910a220a3b6c76d0151496e41788511151207e44a881ea4b31a9c16c82e8a3c30dc43e5d1e10f951c4635b854d0e21495e16c82e6a4ab0b6c1a4830a913f228444f91f28ee31dc44478750a4a71a8c16c830b0f96228443f86cca4a3128c063524f83a20daa3d2c05b0ed61e940548641047d493613587af815248543d747ad911a1eb2925c0c3018a0daa924c2150ba608fa3d1c87d0f45491e3cd875390fa1d4a922c059015248a4095524391421f2a3adc88f0eb5450634486f9228221ca920c74d0e2148fe44787aea47b080c1cd523b8eca22343ac47438ff602a43a1876ea4731da4054523781520fa43b4923590fa1fda919c3a709f20fb2918c0f3244d48be03d922d893a031a915d2290151489e91380a88ef321f43bc52298ef221f43b452278ed646440914775911a1dd2912c0a9240f481c3a75223857648860308242a43f21843c3521d8fe61e5a90dc2b706d548660dd81228f07223c3c147f3911a1fca90bc783242b223c3b348098f0e218440452138f2e07a2908c0d903ce02a4903879682eb01dc0ba520f86d60ac41cd477b8ef621843d2520d8eea22343a7520b8f321e9e44787708e831d043d352098f4e02a43a0876c82f301dc07e8178a40f22343b2520580c20aec901c21d04854806453886d8cd61d1e3a3886ca3ff1ab438791fda26e1b2a8fdc063075a0fe28fcc70f0e9b227c3a6889191221be289cc07702f10d96356913886c70d9406083628f9312f430691ae8e971d2c3e451cba3961f2a8fbc22704521a7a8fac23b1e811d263a48888a3e71ab48e751bba3761f2a8f8c8810f7322543dc474591061d143f18370a3df0b0c1b851ed8d4a137427651eb8d760f8c27f51e983b20d9c8f3c0c50aed474e37c858323a6224a8f2c84f0e921f9c1b951e3844600c28f0c74d0fbd477e2c086a509ba213441084eca3bb1ae438851db8fbe1f0e45087c2a3b30b2c8a851d78afe475640f91d3912a212a8e8c1e306e5473e37887108f771eec1b987450fc5473644f91cb91421eda8e4c2e9230f1be48c387ba8d9f1a8c36751c785ae08ec17c487790ee1a228e2c78f104322144104831906222843c551c38d821c8a8e0c83910a21f4a8dfc81d237b228441851bb914221fa8dcc689106a221443b4829914220a28dbc78f236b22143dd51478d1a451a8d9c539089611f28d8c6f10e1a19a444f88a110cd46be36591ad8afe136644188851099133e26780b309b146ae39586e8a3531ae41a182f8a34f1a9426e84eaa34b005c01683d2a347088410f8326a3430d5c1915155876a45528cfce45080e38e2377c7310ddd46761968326a33702bc0598570a3331cbc8cbc3310e0d465603183f4a3271fe48c8c8610ef5463e1fb918d8bb6179434f518b83ae04b28c4c0b9017e00c28c3c885112d088e11082230d3d461603184a507e9460e360856ea303018c37386c307f945fe25780c6a2fb03ec274517b8a7a12028bcc4a122ef07342b851758e661bba376c6c30dd945ce016811aa2e315242c1483d911a20f28b7c53d090945b605680bb041945ae35486eea2d31aa436086eaa2cf165c8b2c4a109ad458e1699161818208328afc6210c361b0c34f515d81ca0e2c169515b897e1fcc4468812a2b31b043628616a2af0acc32a515580f6129422945a38b46166c38351538b2a162c383457380f60ebc8a9456f8ae6030c2b7515388d6127422951518df20dc444988950fc1453e347914d8a82452e19a8706a2931a3c8a3c333228b150438351438a2a1be441891419142224289fc68f0a7a1c1a89ec0fb020a06a289dc4c5099a031a89cc6cd0e1e44de43f91359142227a899c6a30d621b3a898c6990d2a17ec2fa82bd048544be35186130da144b635186b30d9d44ae37a82db06720c22125c225056a092a894c6f30a8e138428a512784760982365c6a30d95) (ReplayFast.packedGroup 6 0x4e762029096a7373b4c2e98ec2a73314dc29e8173002e025a9cbc1cf01fa05c22d6c5070b4f16b437e85a6a72b02049a581e8a72707041798122a5630a8410a92b0a723034401f846301094e3e0b88175020a14b2977c5c125dd4e362878570a71712842bb45ef805a03e407d83fd0bd717ac2f7869e87730ee41db869ea42f01c4151921684db01c4151830704d94e262cf84cea70f0ac41bd937ca70b4ab41e94389871e0e243835383893e0fda9c0c861106a14529bfc4df0a294df607482d2a6c703949b1537b883a0fda9bcc17f03cd4dde2468802a6eb017c0ea80c6a6e70e1438353718066103c231806926df4a1c041536da3b60dc29b5c64d0e41484e3ba9212a5af017c96b5369856249da9b3c2a524714d9606284d0a6c70e04169536183b20d829afc30705461e043d6935f001a09a29afc307037a05529aec37b26b70ac4169535986aa031a9abc2b103b24b428bfc1d922fd00463ce8010a6ab19549a9c5b90c614d461cf83e6a69f03d409652f583aa017c97a534d83d2020c9a5c75b0f314d2695683d6a67f12bc99f534789560ff28bfc2bf22fd4d1625583faa68716e42fd53418956465299fc71f262d4cf601980cb25614cee16c8308a673118c0415337816202bc1b053359d86172c7685333805e08ca998c49f23294cbe17387b90fc20dc2996c41d23294cae2f083fca6531dec11f5327824a4c968c88010a6471b94310532185161c1a98fc5c30c3d0dfe1bf8706a63b0eb48ca531b89f204aa98cc80324254c5e15f8654a62b163c26b531382f6046a988c1d90ae14c269848360a61f0eb41fe530d860a0d82985c5c307f94c2615f8720a60f0e7c1f45305893e0ff2981c33303514c061d6841d07ad4bfe40984bea5fb1c7c15f8368a5f713fc4178688a5f315ec28652e186da0c0a969c0f303661d643af87810f3a05540f3830506da0d82960c3ad07ad4ae63da826aa5630204939826aa55f1be43f48372a55b0ecc1d8869ea55306fc4014715857e1c541b451698e5645a2951c2f9253b1f0c3db52898e9a1c3292ac89324a7213c2bf524981ce1342920c4df078e13aa91dc6e50c3d45ce00d9172a46701b491d51ff8de249028eec6b324a51e9615487a4a31f018c8c7518b89224b028c0c0d72561458e03992b891430a9c957489d80ba492244dc49324651dc60788770913301b494443658de20d9244bc6a9230122560729162911f06d4970488d80c64b4a442c1b5254521f624592a890f701b495648778dea4952437c6f123fd219637891dc90c7017c8c5406980ae01a228ec6f30a39146637985188a2b1bcc28a415580de0552042c06d010909ae038826a82af01bc0ab415b80de056a1f4c05d07d102060368080887b01cc21e43e780ba0f9a1f6c05d07d90fae02e83ea82b301bc0ac423f80b608fa095c0590255049602c8124824f0164093412980b204a2091c059024510ee039843a887f01cc21f408380da020a175c6a705d50ba635382e885db1a9c17644f18d4a13c2277c6a509dd13b635284ec85cf1a9c173444180e61102386c6f10e190c2637a83088a371bcc28d45178de6145a188c6f506210c3e37a830e861b1bd4186430b8dea0c2a368c6a30da113ae35284ea8e1f1bc43874861910a21da42cc88510b120b6442882c8fff22143ff47c7910a1f1a428c89510f5203e44a880e8f1b22543c6473d90fa1cf23b9c87d0ee5200e446929c8e73223439c47eb911a200a3f4c7eb0fd11f563f587d48f831fac3e047958fd61e52427c851109d20e64288838905f2144417482590a220923c9c8510f25216e437885a902321bc408480190de200239fc8a10e7d215e45088568fbb1f7443248478fba211a40dc7dd10352116422886290872184421479d90c21e722dbc88f0b6d1cee447873a8fdf223c3f746f9913a1be2449c89b0df121ee44986f890f3226437c4873912e1be2344c87b0d11215643c86888e7f21cc34445b790aa16da008c73f00211cf639e80108e771cec00847398e72004290cc0f300b24862978c1b325e14af624f92bca4d7018493552578d4e495a941c6f325051c463788710a3571aa48d546ef8d521bba376c6a90dd945d63549174a2cf039c8b3445380f6114a123c061048d091603082448dcf1aa437343f780c60fda096c05f0259025e03a80968dd31aa437446eb8d521baa0b9c07702e505c603b817082ef01dc0bb43f980c60fe21fdc06307f546161da91848497018412552f78e5a1c1a97ac2bf24a14bce3cd81e6a5e301bc078817d02a94bbe2df8030a5db11dc26952eb8e0e069e3468630834b069c38281a4a50b06f402d82f3250945e62cb917887fb018c1fe52e98ef21f5a973c59325cb07342bb47b3865a0c923c3c7b30f0d1f6e07384d2873321143ed439187321bfc1c8480b8fba202a971c7590f0322343c05209a41208fa121c0610056090a970c0ef02454b7e14992dd81c20b4a96dc02d07b14b6603b81d325a1480e0309202a5af072406347af843a08ca3b5c0af016615e2136c7af04d902a63b580a8a52b016c94a52d58a0e16ba969c0e9093e031a968c0e9259f128406352cd80560084096523ba476021252eca4b06862972965c2b305a54b26158836aa58f0dbc0f352c580e24912961c7f30e9d4b0602b80730e864a9a95fc7830fe94af603084210bd2)) (q (ReplayFast.packedGroup 6 0x5282aafc6490b7217d2aaec3af08a5556e078818102ad033e14f80cf247155662939138aaaf47dc9105145865e4512aaac51302b5554e0dd80f30255554602c81c30ed9553e1de869eaa9b02b405583af009e00c2aa5c52922a95526150823eaa8f013c1ec5545820204b2aa1c33503564e8caa0c0f7227154fe1009528aa7b053c185553b80be54e61048144aa6f01841228027018d54d64188186aa670cac38355318d8a1c82a97c6af0d9554b639a9196a60b10cc9828436aa5719e433d94d0aa5314fc2d555278396518aa92c44b0905548e2a48514aa430cd404a8290a5b7005c96d551f86860dca9a9c07b00f24d4aa8ec393058619aa8c3c6a7230d546e6ee903b080a40f2a8cc23b208d544e3539512aa2f1b0ca8ac7330dd1544e43991b505cd54462a28582aa1f20a4280550d866e1c8aa83d50708fd542e03d80770a7614c2a84c2a11005541e05c80ab09ad541605b9503804e4882a80c50b0dd553fe34c8630a9fb02e405a807b00ee1a5436085770a6953eea338580a9df14f4a7754f98412051aa77c07b00ea00a400a94ee8d131a2441284eaa9ef150424054f5910244b2a79c6550c6553c631b870ea9bf14dca6f54ef8906120426383d6a9db043ca75d4e105d153a603a8079294e0a3aa73c2d705d1536e199807500ee536aa72c8450ed90d96351834906c939d673a8e8105e63a12a0ed41d0df1461e8c39256a9c722043dc9256a9c31f0444586cea9bf01ec03b85630a61537635193c8a9b714fc10181aaa9b35334a6bc4df09d953563df882509d9534e3df882523d9534627694cf85d253363e08826a99701d403c8292a99302d4012812c8bb3176434f4fdb83c63f6a7b7c07500ee3dbc76d81831d01531e43c87470cd1531619894c380ea005403c8027298308cc149486d90da21e2a5fc291297702dc05582d2a94f005401382329ee752e43654edd8dea2142749c07500ee3a4c76e4ee18d6652ea749d4a71dc206047494edd9dba3dcaa5ed4b905f552a63e094a8a9770bec36794b98e96222aa5bc2d9239152d62a48516a50f00cc034928710f552ce0fd8394a96301d403b853f03fa06aaa57c74909d924160878904a7e34fc443954ada82a13aaa55c705073552a644586ca9dbb3b740c18e84a94f05f40bf8e62a94b0abca5054a380e20a643b654a1843a0912a4fc335012d52762bb949b815e1352914d2290881526607484d4a6f70eb49bd5497892a0e9c2e983eca92b03cc3b4549380e6124c401549184be411aa47c2a7038a48e2a46c0cf01b23562a45c1d1063a05c2a44c6b50e1d521e07294858396031aa41c0e529030734063547f895a0feaa3ec49f09a551ee0e582b107020d8244fc89f10fd51e626f8516a8ef518c0638077064d51d622d84571cc951ce33594718e8e221a9cfd39f07cd0bfe930851685ef0bdc33d82fea8df00cc22d8082a8db144c21d5273842a02049398268a8d717c4122475fa43e1d7c0414155837603cc0aa546985620d82a33c84f1125519606b84890ed1518e03c82b7018d518607780f31ca916362c6819f0419517e08191388ed301643b4545d837605549498124a8b70144119545980a200c2a2bc72d0e4151561688331011a0a42a29c299042609aaa28c1cf01fa04b2a0fc4a5283d48ae0da922b0251513e0e8831d056e0d82a26d1b50fc5512e1a4912d226e473aa24c541012a06baa23c5a90b56141c26954458c1e2b92a1ed43d0735510e89484570afd510628486eea87f0cdc9de543da6ae16baa1bc4dd286d50ee38885812873213c45454378e2213b441088a4a86b142429f85a8a8671ccc3835431866e0e52a17c2771d0550b615b8368a85716c431554298d4a21e2a13c4af0ca9509607184d4a8471ccca10c3010dd5507e1da83f6a83b1e540c443db8d4e21e21e8c3d100360f6aa0dc8790e8e19c2a0cc3af07a5505e16b87c105cd50564128892a827076c2d454118a92160228ec5550a39503e26e940d903e13aaa05c33f06194f1e31a93c6a8130b5c1a182faa80f1f3c8da9258a80b09dc8ce5403a7ee13b2a00c20307294f7e29c93dea7f714ec9fd53ff903e15349fec84b0afd4fee0b3852ea7f3197438645198a9214629fbc82527eb222436753f380de01cc9dc84df106a4fc641084eca7df1a1c18753ed8d5a1b3a9f5c2b706cd4fa644086ce88d312ec31a8468a7cf13b42758109077e06bc24281db0962161a9f2c32d0e0d4f8e9368372840308040f980c6a7c3043c0c453df889614b29eec33706e54f6e921878aa7b309dc31653d79072146a9eac13f03514f4e37c86750d9d4f4644882d924860c3a9e7c27706414f364088836a7970b6418753c780e601b49e353c9a4d21b3a9e3c4bb08d14f1638e8322a78701bc03693c183c6061a9dfd283277620d29dec1db07294eee44186ce86230b6c1a48310a773137c28d524f856e0c7492753b780e6125440153b580ea037c06353b38a7214ca9d8c3ad0836465242ac5d510b621529a5c1e7269602029d7c04b012d0d4618383509f3701341194f2b9e5606ec9d74f2ba7623cac0e18f9aa76307040de81c51e594ebe0df81bd1ead4b3e0e680e7259d4eb602c84f91136464c09553ab830602029d4c5b90c554e9e067845f007e02129d2c0cf08be00fc91953a38a7e06ba9d0c039080a0fa49cfd2c300d1) (q (ReplayFast.packedGroup 6 0x13bc27b89f6abbb57241ff95b1080a10241ff80bf015a135c88355c987fe02fc05680632b5a56e471c90ff081e5722aedc3ff0c41576633d82e8abaf22043dc94e6aba70bcc87750179f36093c80b55c580c601848304ef5a22a104c88d43a98752018c77a8f131aee56b61ff95b09deb018c1d48f171dd6163c78a4eeb87fe55ca1d4d5ad07fe0ea4ab984091dea55ec7754ef580c2093c77a43a987fe56b42028409075257142c795b11e190ea6ad88f0e85eb02fc05684d28433086410b873e85e3174c1549239246a0fb400783ab0752491417a82f10d961cfc43f55ad9aea56b46b681411af956b66bf805f07fe008c00981db028a56e42c795ad1af5570e1ff80bf015a15ec25e95c32ba6135c6bd55d38af6574aaeac4031c59574e25e95c307fe02fc05695d309ae3842ae9c13f2b8602fc05683ff097a574626b8e44ab9b007c009854102355646ac88decab8f23d40f189a6ab87571cae6813f2b85573e40287a0ab9b571c25e83ff017e02b4030802109ae572e8338f9b049e4062ae4c4d7222917f63dc82ec8bf317f434985f8ab8f12f41ff80bf015a018cae384d71e25571e25e83ff080a55ccae2d5b11e153166011801307ae3162ae1c4bd07fe02fc05695b909ae4362ae0d0cd1eeb10148614e879d0e3dd40c08e949d0f060c0be8e86ab7f1ab438655bd889618aa915c2f3054e48aaaddc095090956e61ff83e10a1956de1d3843aa92b06eca4a55b58236050a841c8810f720b9a6ccc2f3244d35668418d5903023662841c18302fa355a4cbc6e5132e02f4056806305a60b2c6fb8409210556ceabc8e0c9b2f018c02f8d97080e36328d5c6c1235556c6011801307ad563e197958eab5f00e4034894d87961fbc3a843e187c2253450b850b097a26eaad6c3d71aef018c6bb8409081e3c226bbc0631af210046bb55798812103c85f55758c2238f24dfc24d1ba525364df894d060202f405680610026008411995791bd2374c1269574aaf302f405680610026008411995ad1fe20964abc55ad817a02b4127825305a64002997c2d7265d56ae1698dfca7430b2c1ba502f873e4e827f6c06300c2378c7f68259205d56a60308de71fde096481855a192a208ec5124987847624921f0c3e1130e02f4056801300420b4c11995a92b42494e126824f1c0521c69298870ab53004c0108233015a02f41698061217337a485c8ff0ab43374c80c82532b41569e72295a5a0ce568e12990a6ab4302f4009802126fa55f61199000aaf30b4c819557585a6380a4c3c301130d42e612c90329c4b279c11d893e9437093c80049bf80c2004c0108e4b20da093c119901c936f4df485549b192862454129824f05e60bc499749a3868641424c3c3e1129a43824b1c9fd0476250a4a6c0bf017625343958576929b02fc05d86eb0d8215da478c23f0ef604aa469c05f1b2a0bcc71243e187c21b944df80bf0176142c2bb957487c3142c46983010dba04fc0a088f1129a55f41f0494d80c601849a148f18b8655e41f048d38a1623c4469894d12a9234e4df88f1017602fc2bb850b017a568c46983692172258c4c386bd07c656924c3c9c30686261a4b1c9a3068628ea478c06300c21b0c9a148d3817626fc05f85772b46142c39995150d561b0cad090b92b4a234c1f18a3b1436279c1a4897d0afe0cac4258395103e07ec8f688f1021e2492469c0bb137e02fc2bb90b90e66142c4e189b1136e0d244b1857f0656212c1ca881f03f647b4469810f1211569605d80bf0aee018450189f713fa15fc42491350e1a174c2e39072ab430cdcad295a707c6280cad089f6ab4f28ecad08a1aab4b270cad089b6ab47018c86855a18d56567eacd91ceab3b18e4386559ba4a622a2accc36d2b19565e1a188652b2b0dc4ac9c7e9115556461268e06a8930cd4a24558f8a76059c0d4558d817a02b4169558b86ae56261958396ab0f14ec3834f019e0235cc12b8eeeab0b533492c51eb9fde095c6e8507784a6093c7fb49bf8a1626fc83b9574937f142c05f80bd015a018437283012b0a135c1698de720d6097c81843e180c20f844df8a1b13ce27f44aa84dd0d7e15fc425884d103e20b427584ff080610146f643e180c6018402f91eb136a27dc45c8943131e245430586bd05ae3f1c7a290651df215fc0f281df01de0f8442687690f8e0d0417c51ebab0e26dc4d891eb0afd561e03180610c160f8c83251eb89ba213441691eb137555e611d894d927625344a19579127d561605f80bd015a004c010823309ae0b4cac1901b1ffe097c6e8558384a256061278e48aafb286c4f389551346249416b857f1096213442987b9105a1fa4173824d06e227f426e86bf05e6140283bc0bf017615c439586a9015a55f426b8e1100c6433402f8f4f017a02b402a80230026094c127908520120b4c13e8287066241dc75c8707054200cc06585390a3e14841e990d71f2e430c248845f037648caabfc253210555f605f80ad00c2135c820557b80260084119557989ba47acabbc57f10522122abad0db2ae702fc05684d6aae302fc011846d0a46114aa60c703298155be3aa87f908120f9cab6c00500d108b634c869d045955ae08180f90351556e1968322a5c703440df81810a264ce4971955aaad314ec0d755678fe2201aab2d18907ed558e25683f6aac316e431954a18bd2) (ReplayFast.packedGroup 6 0x56ac3328661279221444d38a3f11460dbc3874d6d859a018c70682f10af636e445c8e3701b635ac60d87069ad7018c02f8d8d036a03bc0308de3017a02ec6b581e90f361e643bc8783272638741bb8361060a0c549788da09ad702ec031801f02f605f4af34cdf83064d3245cc8b900c655d245cc06305e238e43008063096238341ff84171002221c36880630dca167405680bf09a614f402f8d8d00c2378c60d895905e6387438380bd01760e161bb832d06c10bc61ff80bf015a135c0318e0d1c720ffc011801305e21b941eb83a885e3018cae18e38859b0ffc05f80ad059a135c17895ad00c60e147068e0b080238421c2d5ad05e20e121d4c063075238a471b840d1c790ea66bb8e33080239221c2c38519bd0b3617895ad059a0ea445c8efd0b3e04fc6b648b987520bc4ad682cd00c638347058db30802167c70843a9917215ec17895ad059a0ea41ff8063037235ac6098d751c1a382c24b8401073e38442cc8d791be6358478181a12bc537ce3b180bf015a015400f806d019a00fc3b782a70542134c7048df308aa020c0bd817f291636726bcc0631c1a017c6c484f9092e02fc05e87fb108e0fb42ae85c30ba61c2432a8e189ad70bc416680631ad604fc6bc4f038b3a1c1a6b5c3a905e2017c1c28d6b09f227ea77ec13f19bd3b6602f8d8b080236426bbc4072ba9337e6bb8d7a99b7286c9be48b985e20b340308ddd027e35c2178c2cd00c6018417888b9207a04fc77948b985e20b3403188b919b616642ce8cdf1e06338438383352bc5337e2cc80bd00c604fc76c8c5b1436337a76cd37d19bf094c77e4cdb9dd622e645c840f05e20b3403190cd027e3c4a45cd5ad05e2018c16690bf027e3c22178c40b081210141d495ad059a0ffc05f80ad00c63b6478895c109ae018481d8cdf19b613e40e1849700aa167c7e6850901a622e412989ff05e21b44a38866e9e230ffc16695ad080a102c09f93231e213b6602f8f4b027e3b6278ac05f0372070c6c24f0d900a10f26bec2531cbd3166ac68a1b871a4dca4fbc6e52bb527861bd958c870b04fc166c2cd07fe008c00f8013070a14f429f83d3023627da1c2c385059a0ffc05f80ad09a211d44f089f780c635f478a84051e19278616683ff070a02fc05695cd09a126fe0f18586870b0ea403180212bc2286c1c289e1202e57121c2c545070a04ec030802113ee1024ae543858276169a166c06100420e141668a1b18b2380c6f48f9b137d3166ad28c589b7f094c84f4c5980c6571412990a0859b31641ff8385059a10146df83ff2b624e726dfc0612b62416262cc06300c241841c280632142094c1664c278d96308e8f882e8870f094c84342cd9c263bac6be838507521514031805f18b2380c71c8d93092e070c27c95ef184a180445c8c2300c237a4613805f1b26018c71c80550e0e0e1c2d186e10e5a263c6df89ff14060b341b782f110dd57be0308de9070a57a670182551c99316637f813b0b510e1e39a8707070e16a21c2c3851afa0e1450d83ff017a57a42028c592ae654b49be55e980c63c5250dc0631afa3c542048f1c870b0ea450d95e92bc20e14ac655e98e061bfc2a283ff017e02f405684d70b520e249be4a1b9436384caf083ff017e02b403184d7219e57841ff805f080a57cc2d1814aabc3018c70990cf0812436250dc3a914360e34ac6522ba1fe104488d510d880a102c88750ed9a32103c6844a1b8a8a04ec2d4958d07fe55cc1bd8a1b21da27de02f8dbf1c8a364c2be84f913ed43b624b806100be01542048fe520ce3d9c87a80d309f222e49154a1b87fe55cc03189e11dea0c0431049e180c638e22cac409081644821d4c3ff017a0ea44f090ed2bc21654af78409080a443450d95e921b245742d755e987fe1024202910d2be6165402f87072bee052c05e95dea21b57a4886858b220d4e76129939c9fe341bc12990ac94370ea487695e100c200847f890331f36286a7f8c3a921da578403080212bea3e6c12c8ff0abef165c09d90e0abeb094caf042f587fe0bd2af9d5b11a19569620480612b4957c61279014abdf43b403183a92bc201848308021202d578e00f80130235447e16182531fd93ff61278ffc8b2b1cd4af1859500c6563485045958e6a02f420489b70b2a563485349b7936e447aaf1c0612bc61024129906d0b2a419aaf1c063219e1cc439a8302abc343b44f083a900c6578c71c8e1307fe02f403080211bd239142008e2f2bd23e6c6e995ef0b5e4574af055ef80c237a439a958d2bc157b61268e00abd7227c93155e98046004c29e83d2abc743b4af18e12abcf3684af2c32d02e1578e4f090ed1c963094abd85950b161c1c6e980611bd202f4aef95e1849a380aaefc38526f9577636086e6aba309346f455b98c8e1c8a876c9e1075243b4adc858f027e3852adcc3a921da56e4ae8813f080256b470555d1a1da0ea409f8e10ab7343b41d48063027e3832876c9e1075243b4202840f077e018cae8858f2b715746031813f2b8143b64f083a907fe018c876858f027e56c4abc90c2ab93538492c55b9827e4342876c3ff2b7142668769387213156e6ad8813f218d2786adc89e0ab870ffc2864a1d849e40224f0d5c907fe02fc05695dd13c238bc20095d093c3570c1f08a1d13c2577402f8d932b920ffc03183bf2ae6467c3688881103e)))) (q (q (ReplayFast.packedGroup 6 0x17c0a282cd0212358ca9d85970af60bc44cb80ef0aba0bc420480bd00c241b412989b68abb02f405d80610386125c27c83c1131e1dfc42389430aba1c241a183691362413a6b1c3ff017e02b426b82f1132e102420295ad220d342608789d8932f0b34084805f028a0bc44cb8e45080256b4717499785e20b341ff80bf015a265c26b4cdb86ea161c63ec84f0fcd265e07780bb015a007c009857b0b2e392c0e1849709f20f043bf81fd108e23842ac850f02e6369c0c085131ace39042378096900320041ff89971c220bc420095b11c1527862dc85fe932f0ffc05f80ad132e135a11ec03b00da03bc0da8c1d019a1d743ac87790e7a200c11e8122932f336c400859f1c25239e05f80ad25d92006178840900c22004820824f2af64022400c2f1080a0ffc05f80bd015a0184ad690c519ba40ec129908126fa135c2cc952c89f711ac26943c1838613e409242f180c60f041788061207a004c010824f0466401a1e0c2f1078213ecabd88008ec31d842078411222d1d8687e8413220113ee1c5958c833b067438344b3882234221e0c2f1059a018c03084b31f9e3efc27d8fcb07820a1c47343c180c600d474a80cb07821d843ae808091cf093c7da476180c6017c79880ef00c23efc1ff877927263f54ad893871fba103c7f043c180c63a5402f8f3101de01847df80350176007c0bd8e8702e20c141278fb504fa3f2403080631f7e085415080cb00da0ffc02a8023002609a43d887b50e7a1d8443d845507820f547ee44fb85e212cc030806304a63efa259c4fb09660bc403180611b420bc41ff806300c2103c47382532b624152473c0632b62424a259ccdb13c212f41788413081e239c166810907fe018c011801309660deca2483d3060643fc8808509132d12ce1ff82cd05e212cc4f0840f082631f46b180ef2b3236e263ec06307fe018463e95c49ac7018c02f8d629b73018c93d82f32b6243aa4f0c4b309f60bc4166806300c2017c866905f1ebe03bcac6836d06f6574c93d48e7896613ec17882cd0212018c02f8143028a27844738fa3006a017c0318f5f00c2417c06980bd0176093c80a828704fa3b1483d8081252a4b4c87748e785e2103c20988e70a12237447088f51aeb137435886cb281a22024f0c8ad05e20b3406983ff00aa36e42098dbf13c2239c2bd8d750372123498c4dbf80c6018463e49e1854e2784031932321e536e600f80bb02e20c14031806120be36e415382a121de522c83d4db980c6018482f80d3006a093c80a828704fa3b14939907a896713ec17882cd00c601840c184b320be3b146dc82872be136e603180611b4336fc82f44b385e2018c1ff805f082612cc7a68d639ec24c8c7b244b385e2104c03183ff00c212ccae2903d18fb4c8c83244b3859a05ec178840f082631f40c1806307fe12cc6b18eb49af314e424044b38176007c0b984fb05e20b3408480ad00be004c04b84b3028614e41ff95b100c643b462c44b3896602b40098097081e018c2388253212512ce6d080bb003e05c418280631b7212cc6bc4db980e6094c84e4da180c6007c14d82a705424234a4590749af306d407780d300c601543b39227247e094c4008237050609a483a4c7d82fa05ec03180ad00c2004c63e8e871f0a3e547ce809708f631641298f8e9aeb142446e88e111ea13746b5c6b109fe20bc9fa48e7897a239a66dc2cd0212017c0a14c9d8eb6020260cc0bb003e065caf244fb89f606d402f806303723d8c16681091dd6163c0a244fb87fe02fc05684fb09ad200688f80631ae913ee17882cd02120ffc03184fb1002306464e850905120a2c3088621223e428a64ec05f028930660318061183232d462090609833042402f824f18320514620c5991e0530660318013004208cc64e480185e20b3401a87990eb612c4084806300c2017c02a8cdb2746306445681450a12237447088f50d4a137435886130d96221c43f88011052105428183c7078603bc60e873b1d3a310410c4cdb85e20b3406980350f321d6c1ff80bf015a35ac66d92bb010535d67fe8fec99b71c143818063017a018475a8e9d04a6336c7574d6b8176018c00f817b2bca3a1a27dc57b05e20b3406980bb00c6007c0f4817b09f63a1c0b8832d183302ec0bd801f00c60b3417884fb1d0e05cc29b81831831358e76393231d9530660318c3f0e0e167476344fb82fa05ec05d80ad003e004c04b853d09f630640b980ad0026025c237853d00c6358c3478d1d0b1e14b26b1c0ad0026025c29e810900be3c0c0a24c1980c631f47818fa489f705ec0be80bb00c6018400f828b065a05c47bd824f1f090bc603182cd1836383427d8e39183236e41788d751c6e16646b580cd01b2358c6fe82891e0535ae2cc857b00c6306c6b58f029aeb15ec031805f1b1a06d407781250ef21e6c3bf8847183602ec056801f01b607a46b5817b030605f46b18da102e64e6428787070b2238ec2468558983b060c60e4d6d80e2085439d4c1d819a020a60cc063028238e227dc06309f638e245cc1150ccb1dcc3c244fb80c622e471b82f11c1a0b341ff80bf017602b4011801f0026050427d8d6d0b1214dc29e853f1c7605cc1e98453012e36847148e351ac6010c97144fb80c6383417881411b72017c6c685090b2238ec27d82f10e5a1cd403188b91c6e307460c80bd015a) (q (ReplayFast.packedGroup 6 0x458a44ec2a51139226e02e889a913300cc44c4e1d8a763872757c227048d35562448d549d5b0abc60f4c1983a6306274ec1d30479307601d8c1c9d371504add4e95857a51aa743c34310c939f60ec92fc911f0164447487b819621ea720c32b2341357e0e98d5e9c6b1cacaee4e1f8e56470a70ec1670a61386e0b3852f0d3a0c9a6ffc06f00e24f2a6fec4af1bf70ae40634df589564ec26f9c4bb0afd37c637886f3142937b634b83209b9f0b0c1cb47498e9244ca6dfc8830d9536ee10195289b730abc12447658056005c119400b8eca0004005939e9b6f0e2c1064db5843a091a6d7c69b0bf5369e33894710da1368e0ed85849b4348340344d99a69e05326cbc2152a91364e39687249b1f013408d4d8b8c062d526c2c0e901ca169a6c1c6050c1a2fca6b6c4090ec12e763078607173916562ca919e9ad316547264d6795922e140878a708b2b165477a4d65821e50da6b1c6110c1e2e626afc1052ab13576068848f246535662de80309aaf1ab48fe870c9aab0e8422b843a99bf1784ab14c698c420a0436f8c410e0e11d42674c2b820a14ac89c4c1f8bc60922022c045081a0f2a60cc4a70a5215d24fbc5bf089218aa473c1d506d1216613b828c900318e438788a50f8e216417c86850ba90c560fd83330e5e0e52178d29302b50b3603780f30376485204fc05f059a027c178831507fe1014ad88f5a862b017c6c942cd859a017c04f880105e20ffc18a8409081655cc9918f6a901315040d74315813e017c166880107fe3bac6c893231b2d0bd63f5843c859b027c40082f1059a0ffc4fb8809080a0bd4620805f2b6231a217ac58f0b3e02f405d805f05ea239c0d981b703723cb418a8f5691cf017c05e80bb1e6a06fc0e28f271e5e0c5618a837706c10bd6205859f00be0ffc17a93231e6d0bd6205840507fe017c17a88e726463d72473c05f11ce4c8c73e42f581a600d42bd8cdf08aa0bd2404c9f70b1e167c02f809f05e20b341ff8c031b0a365478a8c411012307c6aa4809892e017c056801311ce527c60c8d8b08aa11bc6c1839f1b1e03c40be8513087620240ab4c1f80be027c4fb859f0b1e365478a8d850af60b3401d80cd03064e524fbc3ff05e2027cad8805f1db210142048f589363063c04b48d389be13aa45ac81f1096161a423c70d226e1b3a2aec03b19bd0f7e16581ec870b519c2c343198b1e4e3204fd5ad013d08f62948172813f211c2ae8801059a0bc44d889f7070a3bac0a0831907be03bc2bd858f11a60e7c02182f5036a1154237823d013e125c66f8d68847b018402a88b51bb608f46af48b5836a03bc03080d919be356c45a8d6891a706d40308de11bf638c414d80d909f2125c3b443df81de0ffc05680610026301c6d68db105360f7cab9858f1b82070c24b84f90ed25234237949e87bf02fc05688b6870b0bc42ae884713ee0c644d8880102820b34077806100aa0e141ef8491074e234c6f08db71bf6386c14d81b501b23662469c0ef00c2015402188d31b5a36c46da829b03824e4c17992270eee523439d8d6d042236bc1418daa91a7010c077806100aa06d44698df91bb64e4c17982a70eee489c39d8d6d019a08446f88d5f0506371a469c1b5080603bc1ff806100aa03644698ded1bbe1b941b7829d1ab24be40f648d381b206d407780bf015a015414d9227185613e498a88d287bf0ffc03080551b7637946ff8e1f036a036414d836f1ab207b42bd9572870b0bc42ae884713ee0c644d8880102820b34077806100aa0e146dd8de51c5637fc0da839f0086036414d83df0eb61cec6b682111bea373c14193ab1ac90e1640080bd01760e1460f4c2b836a03643b44c1f85e220042ae884713ee0c644d88141059a124407780611dd6163c6208c2b180e302c60888b5838613e406c829b0ed10c666ab831900e60ffc05f80ad116a11bc60f88b79882135a45ac31907fe02fc05684d1116a310445b83c7182d355e18c806f00e601b41ff80bf015a2ffc6ab8d652ae23c0c26b431980de01b403880bb003e358c6ab8d5d06320cd40b84d6380de01cc05680131832527c2378da287bf1ddc1ef876693ef211c2ae880113ee0ea26acc79b0f2e1de440183df87be04924d8c8470aba200417882cd07fe26c499183a8936f03349a549b187fe4c8c4db83ff2646050405f80ad09ae16642c7859d0a1226c24dbcc2d0806305a4d8c0bb003e1c1c19a8289065a05c46ac88f511c213e43068e4e908f211c178840b080a1574400814107fe56b49918fde908f211c2ae83ff017e02b44d8859909ad26c642382f1080a0b342ae880107fe02fc05689b104a6135c06980ef017a15ec2c7859d1ac656c40da80ef136e1de43cd81e903da060c1b6937d1d59358e2bd81b501a602f405688e7136e1de43cd81ed049e0db41698ccd26423fea4dbc3c1272642624d8c1b501a6211c178840b080a0b342ae80ef07fe0184ab9858f0a1226c44db83c111ce416a4dbc57b01a602b403080130ef21e6c0f4817b012e11dc310905c936315742c7857b036a0b3407782f100c256b474d905b0306484c1e0484785e2157442383ff2b62157440082f1080a1024205910b0dca570a423c50907fe1014204840b108d265e48a83e31249211e31095b12215157616682f1021201844cb84091ac61574833953b2b1a568a2aec2cd0212) (ReplayFast.packedGroup 6 0x59de15c8e1eaceb08ec2ea56738e56387c2578fd4a75b129c2b844c189824eb2b38c4bb283559be2a38580acdb0ee41fe566b8d9e44dc38747e58e8e1f929dfc6b1277d59a606184d0accf0f8c88d4da78c1e0b2c6d353bb8d8a1c8a435d3bb10d619a2a38d4710ce159968de8516a7ff4ffc8d351758a160c048ba56638a9a49eab30c4bb19d1597e2a38df2acbb0f1ca56565bac7614caa16c327285a0c8a9eac02b005e13a2433c14127a9215e42b8866acb302cc2bb5657897646b2b2ac3c7234d594e31b8720aca30b5c8e4564f8e721fb63f683caac9b1514392564b9022208a9fbc3c727ee234a8d6d1ad0d9d4f269e987c105ce1a0433d93c8a96b137ca5a48018d722002b24c2352c8f0b5c35982f8ac8b15bc870564380ee0074b1b5641ac660c821c3d043070e384a560c4bb097a2b02b1fd2830a8e4ff2b1ec4a70952570ab1dc4a70aed58e60e581a89ed71a8c7b5563786460c9403c9632ac6b01dc03c8324ac670b7c1708030ac6301dc03a81aca8cb01cca32562f83f205128e4c6a723915566aac9622ac5b0d5c1ca53d391164f4ab15c4832c53038c26b562785721c8ab12c6250d3d482e08a920b03d1588e39783570e4958862a393fd225148c602c9230ac3f1534acd95beac3b07fc1cb561bab2a1c3ab0cd47324c5585e31c86030cd158562569194ac274e741a19594ac23053c28d548d89c25232b07c50b0dd958363599548abcb1bccaf2560b90a21f841ba55d78c6e19aaae1c72b2b85462e195918b0e5e575ab04c4e10a29521e2a49486ac0f0d0c3885605a082094c70856038d5e1ac45ec46cd8d461b328eec1e323b9580634d8320abff499436755fd8212539aafdc1e32a3d505e3539416abf30d0c8a847458e8a1b2aafbd1ad24c557d61a1932eab8b0b0cae24bb589c22ed2af9c7050a7e05cc19355f189ba2f32af7c1990525579e0ed85a6abcb137ca5653e985ae21d49f455e18aaa2f3a95dc1e325755776345868d0be957660b995d8abb7155456c55d986d20c92aebc3571bd9533ea6784f0abab153438655d382da0d7c29786950e49573616b86bd0e7d47be19b91ee9ad3213c41788250d6e13742a68d68a9ab1374a6a94e6ab9714ac34f54ad8d4a52b2841d083225956b619781672b5957160ed8374ab871b0439055c185ae0b9a70dc53b065e386aaa7c3bb2a9d56ee1959162ab5b14bc3478706a82f505c37c55ab821e4bb2ad2c049012d55be16b956eab470b0c146559d893a1692976d52b25d94aee1a192baab33038c04b55758a1a410aab8c10f2a56485aab7c22f05cd558e273816f0a5d556634b8e40aaab1efc3e088250df219fc2775099821e4262aa4c6a72791477e2a691dea9f71534a7d4ded9bda1c92aa1c1c703960c92a97c32103a205caa92c3030285420e16b9082aa33024c14853f3821e4fcaa5bd1c523d9527e24e84d6a93b1b0c2ff548fa4b20ba416b8af4a42f485c367548d8aaa1452a44c0c306d113662c084d90d95521e2a68bc8a8cf1ab49dd545d8662458aa25c8ab29e150ee3958fd4a86b027c4e154338d461a9c494541d83f65122a06c2b703a20d9aa01c6bb22814ff641993fca7eb053c9e553e7a72a1b429e8c2d705d54eb626480c6a7571aa43988706a51b4a34367539d8d720d0c387539983de031a9cac5411102222440f884f27cd4dce3978720a6e31bd435394b6a3e349648f89262a6971b142ff508d8c0649ec84688a4a673180ca975315a9ce473438752fd8c1a1b2a97cc1cf01fa05ca976c6cf1f3b22043dc881f1f394b8e34384eca5a7039c26b52bb8f76539a8c5c35723154a564288873110246d4aec86ca9fdb3fb42765293a82a13ba93dc6b52b3949ce36185f4a4d307d41808394a457142c21652178bfa2202906c10f241935a627584ff080215fa2cac5951ad1484e26f93b9237e13aa5e8c55517a148360f194e723fb51341ba51dd86ea49b436550ef89ba43ba8e1c01b046546863458706a1db13748764d999b32052a8cfc2d10529462e3978fdea2c71aa4a19489f913e1b3a88fc33f16ad44362a6833f03c650ea87ec10f23d922d608781e3116a47b2879c4c70a0a1692877c10f21db1ac4a0150eb80a2121285fc3cf0909427eaeb912ca13b209c84cc7c129cd308e16b810f184644b2849d3e32259423644192629f931ae41a18fc895ab1a8c3528ad4a10318e4a44507b838e031a83ad1b529cd41962e58d56a0bf1bc4428888124c5415604f8908a02f1bc435694dca02b0b2ca0d4ffd855a0b4a7fdc10f09e23fb6a6682ec9fc3078c0c24fdf8c4e1c9a7eec4210bfe18627eac6c10e493f2e07b811a9f9308ec4004fb5838e08327d2c21f04653e8e64a8d4f0afa34e27cec4ed0d0e0ba27c7c6f527a13dee352810f28393dae93486d09ecb15346ab4f618d624f227afcc910afa350a7aec53f2a853d6e35c944a9eb301441ec4f57819a4e5279bc1bd242d09b60de826c9e631bd48ee455d819a1572797c0d72add033e03680ce9e5b1824a8c4f2780b6523a78ac4a129393c460e193ac86a30a8c1a845ef895a17ba784c0d7231536de0728db69adb12c46b64d77881635da781d10d245506fe0df95549dfb14e4a924ef583fa50d2775c0d1267116360e6858c9db30ac4a434ecb81e65172763c03b27551476270851c9d8b03449b84eb58922))) (q (ReplayFast.packedGroup 6 0x140427f811103761244ad88deb20d2035c903575789ba017c45188a9103e20cc42784eb23da52d4a91857f0b020424087814f08ae076c47a89d302860ccc2a08866adab1374031806100be41b47b695b1114622a440f884f1ad213ac2bf89c12ae70efc258842e9e1f285c1d48a3f2e9e02fc05d857713d227fc34a806100be3c3c8368f6d2ae656c635591cf05e62562787ca17075228fcba780bf017615dc4ff89e909ba22ec1b686ab0d2a015400f80130a1a1b642149573239e1c346bf884b103e47b408788f527f625fc1a489589aff0aac2bf8581091e036c0db80a910061e743a781e702f6043c08d8d7f1e5e3c3aab9c8a311521f3440f884f23da1604084810f03b623d4199853b27f606a44ac897f24d3053c43b46d980c61b6445188a9103e213c27592690afd1b66355806300c21c3431b85f90d8d0ea650b83e10d825b5436c850b142e018cba995732b620ea43b08d6d1aee5d56202910a9427285c509854d0a9227c2b6ac6c12daa5d2604f9752adab02ec00f801322ea0c046cc97492da928ee030805f0a9a5d548fa8a3aaeab018c030854d09f228ec11d9060aea726d42a689c2aea312ec4e9574f947e15344ff55338176007ca998707066605c2ba6c9430a9a256aba5c7cd06115d260fd811aae8f4e74b6791a8ae8b018c030903d09f24112ba1cddd0ba63832a57d4af0d955d0627c8884ae7f0b6c19c82f8ae7b08bcb9dc26705194f3e19693ceac034f6413b9600ae730e7cad75269877e12c421850f38e6649a21a8c53d21e506f60de8350ac5b1cbcb1656c9812a5b22b4fc53b2d3d36ee39a8dba90b30cb442c4ef58e623bd22c6c0df0b193b1e0668ec69fab1cac7ea56b78a765ada634c42718d1489e02c9226a73f06d4b784f2f881e00e403448859e5e10248c88885001e000c9cf51fda3fa4962b9bc2d1059e031ab8fc72d0a6e5c7ab9ac7e124b93f563608721057e3f523eec76f0fba1912b99c6c50ca61c8aa38d4710d9d5cc60879258ae5f013c1e9572d8ad216aab95c0e724a146de8db9258ae531c8c15c84cb064a040c0b9572784165c829f1d3e30d955ad630196b4ae4b0e4cb91c2b329055c861ad8359018d5c7e2b185aaac5b0cacb16571d83c61602b8dc54910c9467e044919eaddb01dc03d85329e073c0c71796ed1c995c6624985132b6d5c5e34a8697020d590e19780b5016e0da4b2157158f061d42b89c33304064e8ab88c1d906cd2dee9f581cb03a206aa5aecb5d16f55c3e0e581a4ae1b40e41278e08ae1700c40b19636ae13153492a54138a8a504c1b9570785b25bf2b82c26726755c0e03b8079064d5c0637f81ae80a7046402956f380f65bcab7fc1d906455bf619f830aadf74e2c29856f986722a92b5bc1652d6d5bde15682b30c5959a605796689dd700fc77556f583a244e2b79c3af0061417e351905eade303bc09243bb8776114a3ddc7bb05cd14463e688750a220c2a56ac6a715a93fc67f88e4ca8131ae4a04549589f252525aecb5d06722cdab77c33f06e55bb62018e38abe342dc870870b21c92ed65da95f117714a76ae0929d281152f60b0852ea23f1ab4a5e93ec960b447c58256d3806a01a283bd6d31b9241dc7f556e3adc6436ab75c40708263832b70c1d702955b4eb7096d2add312842685035a122389c12990529c0b381481a825f1bd5381612a82571c0959ae15e824496831ab4b3548478d5a211a582cb4106922c12b73c4b70b0d5b96821900b049e384ab71d0df0e1642d2b70c259049a3772510c16103de06a2509ca211426151c50156df9c2e5b768448253208d5b6e0d781ad03de44e2b6cc09529ed3e3e3538f8eadaf0cfc18456d58db61b640968148ada740ac83b8df6ada30b8c956400b80ba002ab67c7c711495b3629f93aaad9703e407d869ea733142c3734b218d5a2c820fcc1f927315ac6b58902b04ae37dab64c54109055b1e29d852cad8b0d0c54c497992f215344b756c3a9c6498a8e6d1cd27395b061659596ad7f1b9486156bd867e4202b5dc6350df15ae604481aa9ebb080406380891eb95ade273852e8bfb17f4434541b8c6a506ab5ac6350d99580e36592632c055ace19c932ead63095412f8ddc954f2a5c1a48aa6a24f18d4a6e47bd8f7a449ab57c3432d115ab6165886cad5715146f6535986a64d62b54c15f06495a9e29f952cad4b0cd404482d105215a8e009802300c60f6421756a18026008c03183d908655a7e0b38532ad3b421c86c866121c95a6e05880af06d15a662d285af0ace0802b4bc2b106d15a561a18370ad27423c7118253209d5996b328890a4b71adc92d870c96431adc35c8b20ad231b0c39885052d1f185437342ff8d6e155427082ff0e19508639885092841589e35b91f8a5ab0cbc1af815f06453d8626392d4976b137c5da44cb86ba589c19044c38996130c0634d598d463d822ddc5bb1ab15a362a28726a4b7496c280568b8d0e145a44fc6ad113d519e38894671149543ea87887eaca71514b294b1b8d621acc58d56898a9252d49308864ad0f49d425f56858fd61d629f4c6b327d15a0e414887e89df53342775681acca1edab0ed61d018d59fe35b84e10aaa0bfc8e7567d81222022430c2d70d7e2182b3dc14f035119e633c8516870b12ec1c256799d0e47368e695c08fcb1f941b855d790a20cdc43495d71c3d) (q (ReplayFast.packedGroup 6 0xb34342853b2a6614ba342c2cd0d561b3c444884f0d2a02ec056801f002605c429785350e0a14e42c0809703b61aac3678881103e24ec4a18685118653b449f493b803e004c08d872f00be420c1178143052a0a4c1bd8fde8d07054494145d580c2017c0be81831ce90b3635586c50d9e2224427887f0f8622042ea83370e3615fc2c080db0d060b3441987cd0d26250c4989129267610e41338632859b1bcc41487c310661f343dc86a300aa0b5c17c82fb047627f44be84e122524a0c92c9257267613fc10c83a70922010415082cc9213018c71d85d31ca11a0e4a391c71419175605d801f2272017c79586ab0d8a1b3c444884f1102207c3dc836d0afe160406d809f0baa24244be893112d208ec8f681110d05242604f925924ae0104ad0868380c237ac7c4806902fa4a2a2eac09f00c601844ec89f112c6234c25d8deb2e72418a281c72f06560d5c13b8dec89e70bdc50b801109e6140c2ea86c50d06289247cc10f29cd1a0e35586cf110213e42a3872f0386151434189e29167462c2964683903e47b4087868311f122b64568dff27f622ca47cc68b128e56c44614683813e0db403180610d0608ec77990608d0708ecba245d58e5e1b14355894305ae1b3c440888710fe207c42d87c313b2027c4a189fd038615144b1860905f20cdc39386370bae175424b8683075613b41f391932de11b6616c830a8a0713cc0e182f70022284c2818a030db225e416c850f0d561b3ca75888101de5bc468487cd0eee1e0c0ab887712851b6650b85031426151417b80110d561a549fd88e12e9a0b5c68494ea8a071b6450b44f3942e13cc28186d98a9a28ca2e2c6f51ab116de02f89ed23da0424087814303f623e2281c01105ee13cc4a18a0314261514355869505ae1b3c770888106921ee44bc93fb11c23424a7344f385ee004435586c509e6250c4fe82d712c618247b982fc89e71b1417b8a1700221a8c355854b09e6255416b9133110221fc3dc87c305fa140c26e89e68a071714414809f0a06086439f83ab07d216dc3fa45c580be1b62279ca170a8e00442a282f70d5613cc367887f0f86171416b823b05f9171635586cf10fe20a428183e31102207c3dc86a300c2017c4a3893b0d0a24242e28f4092131aac48445c580c2017c631873f0b8a3d14215842923663cfc492c4bb1279242602f85d10e7e1b66602824f05cd1a1634a82d912624fec46190fd127d13ce362806300c2017c26e84f31c4a3cf217bc915130e1b6400885450e5e1aac367888710fe216c3e18c0d121223f436289250d560bf417b8685066e1c9c31b86090ba9303635586c5124a23f42a284f904761b3c43f87c3110e216c606833706ae2404628c2db05f1303639787270c6e18242eb4987802224543558987226621fc4888829132f137427f498780221b6448488fd0d8a249448a86a30d560184367887f0f8620a44cb8501130e30346f587190e3a37bc6ef85cd05de1cfa4cbc68709ee0bf24c3c6ab0022285c48a86d90d8a249447e89970d9e21fc41483e5121222bc349806100aa140408f8911130e1bd466089010e324f624c3c6a3110221fc444881f109e469c2c0803901a601a43a7873905ba16d439f490991fa1b144c346d98022285c48a80bf017615dc496854d0db20184031906300be3d8c44f82f311f91b6650b8915125a153405f80bb0aee0044364806100be31448368deb1e861b648398d57093201846f59055085610a4834905b0d8e035c2e1902e8db3245427b86c90c02102c4848915125a153436c891098a31aac47e881d09ba24424e0c637108d21862e99064903b227c179950f22650ea602f82f31ea1004650b8011125224541f086c10a9a24b2008ca17017e02ec1d489ff1afe491c00885450ae21c6438e91f50d8a28e41f189c112b20b5c39789e909ba1a9c355806300c2017c77d8c51197e41c42e688610e7e1a24426881d077e47b421781090962368c0a24c518d4e1aac3458061027e314408788f52b630cccac34c5189ba31448f64efb93d213743538061003e004c7df831523da046c628c81d1df631442e6873ea48f0ea46bf89590d8a28e44ff89e906da018c030805f0476418479e850d02420ffc779903c9f7f017c084810f028607ec47a4ef380c601846f1813f02823bcc7df9207821e0444892c0d303ce491c0344011875227fc50b80110a8e283c6bf89590d8a28e44f486ab00c2017c27c83e3138244948fa92070b8a3d14215842923665d4479f520780c2017c63182d709ba1a9c43a87c505f947d63628a3904762562892ca3900c2017c8fa4011875235fc4ac86c5147227fc4f484dd0d560184008882b0a0213fc903906d05e6174c87c871b2249481e1d489ff142e35fc28683ff12b227a426e86ab0d8a28e4008882b0a02048442582d70afe160406d9207104e1f04174836d00c2043c08881e70f361d4c11d80691bd5481e06d84dd06da018427591ed021e079c3cd875304763c3e7978dea80230b5c26e88bb0d4e0db4031806100be015440f91ed021e044408688f503f608ec8318deb1e8633047e283e5024221d406981e70b6a00426bfc3a913fe27a426e8a1711760db435580bf0176018402a801f002615dc51f974f1e1e283cb6a850d07fe1b6421584292eae473c38682ab1afe212c426881f106620b48f694b52a46) (ReplayFast.packedGroup 6 0x18402f805509b65d34458895b126e33c4423889f1ea243448228585055612641a284f710c2086490444db942e44cc43f913511021ee4358806100be0b5c1d489ab2b8253ac11781090286076c456928c875301842a683a90e210f862dc93d8875707ec98142f785ee136c4ff42f7801602fc05d8577142e0eac17b83e1286624a44ac813f021227a451f84eb286e1b1c179974485ef002c50b82f72e9d0eae00580bf017615dc50b8551013e0eac1f0850b2ea50eae0a0806300c2017c02a9433147e5d3c45d892913d2154c1d589a70e3a2564b3c824d2b2d1c7639e89a687571b1c45d809f00c6018402a836d12b204841d582f31bd6481c77b43ab823e0b5c26e8d65286e04441d546c789ba1adc031806100be140492d8d951e863d8c41584990ba6034c40f902f234d0eae09091251c7637ac09086b70de20bcc11c82370e22567c45180db091621d41d592148aa737047728fc51fc63cd401a810d0aa5154605f80bb0aee285c02f814303b6136ca19974f125227a4275ca3f0d6e22ec02a84dd0b02212c426881f105a469c8f6850109fe010c7df84e3134e154c39e44db8016285c1f082f78a165d22005c00b017e02ec2bb8a1700c6018402f85510de21b1c35186ad27da21fc89a84db0a9a1c4488c906d1eda3c9417b82a709ee218407781c10246086499444db8d8e154450b800b017e02ec2bb89150e3a284c4ec809f136a4fb444587e91112213c440881f00c6017c0a281db0b0e4bb42588d09085e23841df81fb09d6263c26d96ef12f91c7604f806300c2017c88c906d1eda3c94423889f10c212641f580ef03821fe48c881248d8f154400580bf017615dc008871d13fe02f405d80ad00c2508c16983690d8e5a4a38eca1700c6018402f80550a9a0f84725911920da3db47928d41117600d4077814503b627a42a9c4f70d6e153437885811096212440f91350432469c388839f264a4e4a2a8c00b002202f4056806300be280c0a281db0aa228fc1f0942313560b4c1658f4709f242822a8c09f1386280c50b806322662204444881f109e258c4f6400b8016280c49681090022007c00989ed023647b441388250f82222450180bf017615dc05e925913020cbc8998a3f07c2508c509836927f6059c34e8322801702fc05d8577142e018400f8013023605ec005854d1c9641b404f8253049e42ac80e828711323b52005ca170212004448a89d90e3a154c2a892ed00165d3a49dc23305a641da005d423017a02ec0318061127604ec04f894306d21b1c7eb90f1209e388c11c80d3001524ee05e80bb06d21b1c85b471d87c24bb44ff43a987524112008c71d00220f84516490d8d2e1a540b393fb065e4f1239eca3f017a02ec030895906d2268a008c0110e3a1cf450b80bd0176018c030890d13fe1b0436183692e9a27f45018343013e5d4c28590b721e2413c36d85cb21f52436486871d142e5d3c00886c514721a541818959142e151c5078545017a02ec031806100be25e47a6903d05e624ec1b093fb2b8e45b47e7497980c2017c27c823b1e71243650b854d0d821b0c4ad809f2ea6142c51d48bda19e172c821473d942e269c1f086c1135615344c7471d8022267438e8a170e7a151c4fd473d8e7a22f435586cf11161fa444087b90d9200444a382d72b8253ac1178109060624324b1d1a72ae6161a486c06100be050c0ed8375115b0b0c83b473d80221cf429d916d0d92007c009811b11591cf650b871d117a1aac00886950a8a14bc0a7890d037207940f1873d05ae53ac08481db0d9222b602f95248e7b285c34a85450d561b3c440878d0f9a22b43dc86a300aa250c2a5854d118625e49fd8931127e258c37a82d90db2495c19d93cb09ba04340889239042621d42d9873c92fb23849fd896e92f3256c3628954921b1aac480c6cf11161fa49d048ada78622b245ec71d0a8a285c355869500aa22bc47e912d11022224445878d0f9a213c3f489150a9e151c2a5891912f20cdc1a0833912024fec45e81e30b0e4a3406e87670eb625f40a793c11fc200ec486898788aa0212486c4bb121925f634b86950a5e1c14191497992f24fec29d89010a5e0b6ca9e4979a3a222f249dc06300be3d2427c90b28b0b222c3f48889109e07942c2892581ba0dd2271c0ef09c6140238eca170d561b3c444884f1276220440f80110e3a2444364805f124a47b238eca170d5624ec00886cf1112213c4b181090d92017c38e49638d9e220440f91ed29d60b5c49f493b942e004435586cf1112213c364805f122a250c16b94eb124b042438ec58103b65492363c98f0686250a342c32f064513ce21c862a85ef018402f906d05e63db2166c7cd0db1004616684f305ee285c008868513c627ec36486c70b860db435586cf0bab1374440887f1112207c89a8829109e35a48f691a723e656fc27f857f0b02043c1cf81b709321752342c6c906da1aac50189ed09ba1b1ca1a895b0b860ffc36795ff110221fc444881f1052213c8f691a70a0213fc2bf810f073e048424585d581b6079c90e83e8859b13cc17b80110d16285c05f80bb0e5e0b342b8871d0d0a24ec35586950baa236622593b28bab1b3c444884f015a004c04b857f0b02249416b94eb0baa12ec46c493b8a4254ca342c68b0a070ccc3979586859b004450b82f70e5e13cc34586950a06))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc7bf8e9702fe06047dc813b1dd923ce7b7896d02fa060474848d78f725702305c8f30c16235a4c2c6971b5d157e03d80770d2a157ca7e49618aee157e29b853287ab534c6e683d5016e02e432a855e926b0c1c4b08935068626122afc07b00f218ba1eac0b7004e09141ea855f1bde171c51443d587aa157e2e58a2887ab009405a80b7004e09141ea812d1b0d0f5605b8027048a01ec6f283a7092201d46ad80771b3601e46ec870900ba02e405a80f303760f546f5871f1bbe0c1c6f4855f0ae2143c0ad8de18f1220fe40584408abf163c2c98de71b5a03440bf8f3687ab01dc6cd81bb00f637941d384910052005427c85130abe210441f9235100a0f9c21d83ff080611541ea8de0a9db02e405b807b00f253caa75c17f03d1534e51886010d8654149a154c180f201dc95f47b380f201dc3d952bf86560c9244dc89b257e06fa7f1c6c50b723f8aa1ac0b9016a15e26f1c2d3051d373605b80272442378c00a825104663732a12c02f005a0b8a4fec02d09ca4ecc4fe852ca7f30cb413f82b1064e0744063528b866a4a2a0b7c32d02de09ccb20416f806205bcb1b517b859e5cdc261844322f54fa613b832d10b24f8e14993cb81c2025a9e0cc2d278234e298bc4a9262d4f16222862aa783102469153338c062b8a994c0d7205d4c960138079002a01d4a60531b8a5245da10bc0d701aa3342093c0ef024d0846108821705cd4c0e25384af0c554b8635994a92b814b0e028933307ad4a761cb8302a51b1aa4310528bae6e5872923d2c30b0948b610185a88abb06e42ae521d88e20f62905c477275d48260728294a40f035c79751f78c6a2e8a8fac7010df607dc0ec85a8a3e71acc9f151d1926e2fba8d7c7010e0607e406380e1035d464e38086fb22db133488cc2070b5d42ae3be82f307320d3a852c5b90c59428635e9674a0e3411c7a982f3217541b61ab96732876387c195872f2e4a58b2832c5b90c8e18b2831c33922560dc413395a2a0c31bd48a8505b86ae0e4a82ac6372a19413e8859037ad7e441a80ecfe10bfd400e139919c9fef18dc3344fe38c8e17d27f0c2bb2aad3f7e37988729faf12bcb914fcf8c8e570a7e2c44b1c393efe25784a727513dce0e996fe9edb1b1432385f698a308ec6284dd79eda56446eb4f6d9eda094c12790029edb3fd412c90369b1b015c6c64dbd81aa036406e8dbc9b1b016402e8d8c9ec7122c24790a483d715f40f54f5180ae035414c80a89e9b00bc013802100320cbcb204f49843a3e6a7a3d5c326ae387a7a2c5492b7d3d0e3588547235d3d0607781b524153cfe29b853f02e53cf638282909e6b0e8421e8f25aace0f2a78bc34905b60c22787d5cb064d3bee13b832506421a6c0818e9d0c613bde07b80fb0a5d3bce03c82b92e553b96381870103512cfe5bc8b3f06922c0a770c1b701b61dba76fc6bd04765cfa76dc49f07f53b56895833923c139d673a900d211209348234e759cea096c128902a9ceb3fdc12a8fea8cf3152489a91bd0cf21c32728c72f2e421c92725d5932a3d38ee2d280e70b5125b671d8e5a920b24144b64e3b9db605fc76f4e25805a04b26e0c60f0c0e2fca6d1d503018d365601b8068810300cc040412581e604926bfc2231f35359607981569a830ccc0d54d1b894e14a4aae4d0983a20c749c74cc1894e5572631c1b5224930362878172980b1b243104a3b854e200a20cc41907e928ce1d3849107d128960198068942702bc06184d2941b0b6c18549fd83a605c24fdc07100de3a0a4f3c02f005a5b424f0c3352d99270e39885ae9383089415a9220936b12941da83fc935742041659594934f0acc95591569347126c247857e931f126c32249818a6e158c297497d857a09224bcc5612b3a14b24b1c6a727d1256e253845286cb18e4301836492ab0cdc434951c926f2d441a48b2a925b1144296490980a25bca45dc46f284922b642588a327f215fa430d6b12db920ae02f963701fa00c240ec6b925391ff62898f808e7b174c2e490d28e3b071c03b80e724591b1e0e38170833b067c0ce45d5a3ee091a2e6c03501e205f406981572e2a01a22dbc3fd005e091a2c2c491074e0f9a2a9c0f10366055a1c1c0fd1d390de61c183790e0d15460e1931a89d7038c24e846f012e006c22943a987c6346a166c2cd0fc10d1640f87fc85ef534c92c4219866e5932005c00b142e02fc05d857705ee27ec496913310fe44d4388854d108e0aac4578889109e20a4440881f0d62018402a891109ba47b48d395ff0afe140427f84e3036a036c2459239244e1d4c40e8f0e80170ea400882f713f6086450b800b12b644cc364854d108e18dc970834480170ea4008800b05ee27ec10c80bf017615dc50b813f0282256c2a689c1013e018402f854d108e13ac7a18fc51bd6136c77b44eb80c6017c2e989091fc63d8c78b84db81a6223c01a8da08753004417b89fb142e44cc43f91350d621a8c05f80bb0aee018c02f82d714661bc42a687112c0e211c31b834507520bcc2e98f628753018c030805f20c63d0c2e684f70e7d0d162a686b10baa018c03089e113cd086650b913310fe44d4440881f017e02ec2bb8219068a0ea42db43458432285c8998881103e02fc05d85770b6e018c030854d108e4344822863710c227844aa4219942e44cc43f86b10d4602fc05d857700c6) (q (ReplayFast.packedGroup 6 0x174cab3c069000a0fa2991d29f1cb6354c73682571cc24c8c738546188024d42450c1291cd6122c94f8e5b0362228472b80db2ace13e473781d903a6398c72a9461054e0bcc0379226aacf04a473588a11cae122c06d9561910a354a450c1291cd6122c94f8e5b038e07340e58d531caa39bc73180d709f22282094cd53253e396c0948e631cc24e1c6be4129aac239c494f8e5b0362030c05780c1054e04a472981cf03ae072472a8e6f1cae01bc06995911cbe5654ace87972acd567694f8e5b00b606c4a4988031cd2126c24b8e731cce10841da8cdeab2b0db49be5591a53e55ce1298e5aaacf07b42bd87a589ae0e662158e6c82534a7c72d82f30362030c05780c118620e6494281291caa074c1298e6f1cbe13e473095df1cda399c20f88b687334a7c72d82f3054e06c406180c10efa46441cc8741049e094c72c8e5f1cc24df48ae827d06da395c72e834f01a601c410a8d970e121e942e191571ce5558694f82571cb5554e9d88e64aa7b16e431385f6aa6703546a9551d893239ca94fcd53015e0304910821d1cb2096472f82d31aa6398412c8e5f07160dec94f8e56aa1f488472d54bd883e4612a2cc4f907d506f60de8e5ca53f4a7c7388d5301a6398c0d880c3015e030402b8c31240648844e082491cc2396400c802f0452089c72e85c30bd2179c2f182590d3e399c7398e5f09324adc81787531cca36541ff84091cd64df4aef83d3071a44fc26b529f9aa64a7c12e821d1cb116f67299459044a16f43165459843a3964a5e82251cba087472c802f004e00846e68e6709f239bc73684af22fe1c7c0ec945925ce4a1c075550d83aa04b2a82c1231cda06d40a08e56aa07129c73754fda4ce396296bc0e525ad53ce24483a10879534e0038122a947170ca698e6b056a39741578e5f057a39cc02c82972946211432280c501821c243858e6f0aee53b62c78e6ca9a70abc72f82bd205123c60e0805905e6002491c92450f46003411f4009800e002447854c9847e1decaa954bd9aa6178c12e8e70a8b303a473594591aa6093c72d80b12992399ca5e8244a993039472b8d53036a01c402b80e91cd60324204888509f23654737874f0ea6200c95b82a51cc64cfc73954bd805e02cc1fe54598912122c73489b51ccd39f61bd8e7ca86b13e4826541584be39c24b0c1d90e3e189c4b08578a6ab06dc14e8802a56f01c41519238a52f0a6c1508e5f256e3972943c4a30e3e163c2bb521da55a51628ddd29703d944c69c68d54a0a30dec730504d825a394a825c38b1cc140a63308e72a04b198473550239cba513c72a4fe98cbe39c27dcc2531aa53e267c18e609f0f096472c4f85827239b27c1c1351cae06cca288e549eff501c36c45d98bbe17627b7c41d19bd3cee19a8089035d3cae7958e2f0812441a795c401080a39125adcb65067e2d1a59fcb3f16b60ce459a4f2996662ddc19c8b589e373c04580834916793c061a1833f15e93be659f8343067e2bda5aecb0516b92cee8968b3295ff2bfc1a48b3a9ddb0cb46c34e958a7652f2749ce931e36117c7354e9388c6115c7344e91895a3a542f8802f07f93a0607792269c9755b443e4def81964a1a6f2c0470235375e0258dd69bb73c3440a4dd9809e046a6ebc3af2439373625683fc9b931aa41818c129b8f1aa41818cf29b8b012c960400f801e0f9a6d7cdaf201a411c1278e169b5f36bc12b82511b9136be7f5825d1bb9366e28486e69b0f46740e883209b030eec22994250d3d356e0fb85a895e75ac4b6f4a3d9f62095c6d54a2984ba09446d649f5845e21624d2c33f06862bca466cf01119a36041298ef8932b040c0b848cd919a09546b849859bae26546ad89851bae26546ad8dc6932b375c12d825d04a2376a4c2c2551b8925de20484011c6525b6206911492af14242b7494b803200bc1eb4935867e4182482c4bb0b0d0ca603d807900ee0c9419487050d3a14ca479c10f2391234689691bb22550076307801c8ec3392c743401d9462007405c80290ec20ff2466c25704be3bba3b0c0b9005200743b09194918f47b435294148ec318043b0850b017202dc03d80791c6a4d52460c32b2e0521868e0851a8ec301ec03c95608e871a5c34d85f48c174d5431743d58c02102c3b0401d87aa28c443094c50c02095c12f825d0e8638d430580b7016a0d8400e80b90156368c03a8077027e05040d288f311a2233446396b3118123ce03a807714523a4c7b7896d060e2412305c7430e56180471a86c104ae218400e80b5017202ac05b8da300ea01e403b9399027e05040d2919d130a23cc3054743816a02dca6283690f66531405b80b504be007405c80ab1b4618043a18545286a157c303934312ae28f4acb89a48e87007403d802700ee18043a185350d3244c4a764743a98a007405a80b9015602dc6d182571b0e0da403d807900ee1d0c7bf90252046144c4bb89950672252a3a1d4c5003a02d405c80ab016e368c12b8d87299201dc1b48f2b00ae01ec03a806b126a3e1c7c28e811e523e0c249840b019613e415187430b0924d6a6494c5016e02d41b48257003a02e40558da300f624d48268f3b2096144c27c89f49b0f02dc05a836900f201dc8149051126a3e22430c01d016a02e405580b71b46531430080b7015621826adc25704be09747f4486185a62182514c07500f2) (ReplayFast.packedGroup 6 0x394c07682ad0562397473182f30ef6154273ec5f31ca639f47498f111cd60bccae38e629cfb06f473387a11ce6174c7dc8e5f0be6394c27c8961113723c47318e6106f649da3d0cfb91cbe17cc72981c3037a399c27c896101da0acc7c287690e8701c4039889b1cb9056e3d0815b1ce61d0c72d85f31ca606ec03781bd1cce2584076801f004a001c1598f85231e031c0748e6b09163984a4a92271cde0bcc73e8e62a31f056c73985f31ca606ec03781bd1cce01644b08487095212bc251876f1cd239bc73587fb074e13e4a3a83e69137189c73447a19cbe1d0c18ccfb91cb5056e3a18e5b0be6394c44d815b1cbe54cc8c78d5305e65934731415b913603140de8e670e86396c2f98e53037603b400382ad056239747318215060e0bcca64889d231e39bc73687a11d261e0c735831902b5226e0de8e670e86396c2e985f31ca603b400f8025000e572c0648e932a663c440638e6b1cbe0bcc250849d1cc639847378e6906f64c3444d55cb8e86396c45085f31ca61d0c72d918f1cc20bcc73181bd1cce12640dd896100de01643b688450ba6001c1bd95cb06d158969538e68a31f06f47338499231d3c460de8e670be6394c076801f004a001c0648e93018e39ac250849d1cde3c4473447438e86505601582468fbb12842c785708e871d0c73885e30bba1f728c7c5f31ca601bc0dd8d7d81da258491347dd938218b23a1c5f3037a053c3008743057a090a3a1d7170e8617d434c8106837b354c8c785f31ca6007c01281bd1cb60bcc73187dd038606d47378e5709563b646be47dd8be6394c8c781bd1cb639841798e631aa65894a0a85c300b225840168017003e00940038c312c9a3ee472f888d06f639ac1b483611d261c24362963304ae39c42ed85e10d3e39cc0828e5500de1f72b26c2b11af906f6a0a802b0be217a493581bcac4b354c2439415231e17cc72980250056001cb1280b12c9a39c412f82571cbe4acc72d564d8bd2178472d8e7305e6094c2478e631cbe571c7355625800e488472d825704a639c472f85e12aa639caa35c5f31ca6007c012800728d55056016941507f951ae9ab80e91cc64acc1798e5aa82b00b401580c5048a396cb1283f8a31f463c2558e6f0be6394c24381c3093e39ac74980ed12c212947348073244d463e01691951aa6589472d918f1cbe39b42119414a31f00ac003918f055e51aab12cd5304ae4c2eac88e70a31f17cc729805912c200b48c782af05620ab472d8e631cba0704038930b24723a4c7359195083e39b23bdc77b1b2d463e2f98e5312c203b4016801f004a001c61880c7111a03240728e6b1aa6395c0da8123244e464403780010eaa39540348103020a0ffc209918f1ce151aeaa9946b1ce558761578242a6171e8c9858d96837f0c140df55cb8e12191241fc3a7107e1dbaae3d3871cc1568612b8d529f0b007c012800701923a4c06384a31cd517ce7c28e608bdb17b42f9869e92c30a5c015922112c151d62048d529bc3093c72c49619cb60a8472e82a71cc6568418e8de1055239cc00394751cde1c7c4b084e70af151d672d82a11cba0aa473986271cd20a9c73195a1063a39541828de1003e4a5c73580a701da144c0df87891016110421f83a728ea568e73393b11cd9568672d829b1cbe001c01282971bc20a9c731801f018e0b441b04de19cb60a9c7318297000e56841b582a91ce612a473484ad1cce0e9c2578e6f054239741538e63014e03b4182831d1caa144c6f081beab430aa43268e72a52f0aa4739800709464a5aacec71b2c49565639086930c5556462118e6ca9930aa427c85d32991554e2478499092a39ac7338e6900f62232a69ce9318623cbc73292ad00d20ffc20484131cce39c42f483f8a6d3123c1559238a53f016c72e80710e9e200c73092519cc6070472981b7026a395a91dc5e113693686159925091433ee472f47418e8207140dc8e631cae41449b4474189320a9403888a11b42174c3a04da180e20a9424c805d1d261dbc3fd88030e9e102472548a180ba3a4c3b787fb10061d3c20485c31c951f5e152826a84db170c13687419b72396a136c5c309163a4c02e80070ba639cc25782b322ae4cfc3848e630e821fdc0638e5d00ee08541368e548e830a9c02f8e5303820bccac6836d069e1f5c3ec877929a602a20dece5f1ce2197c73941298e82365a003cd53000e04a473581bd1cce030c20795531cd9001e0948e6b1d2606f4733929f1cb6001c247848d091239cc7378e6903ae07640e983b51ca6398c72a82f31aa6486412b91911ce21d547b78f2f1cc9001e6a981291cd63a4c94f8e5b114201bc00080071caa073c0e88e531cc636849c948a1a53e396c91d88a0a65b206c25f523b837a399c9968e730bc23984736842324754cb60948e6b1d2606f4733929f1cb6016c0d880c3055248e43a98f2f1cca4c8e1d6932c9d27035c6a94ddb9bb612fa450c2571ce106f60948e6b253e396c02d81b10186030424588a11ca607540e781d70392398c72a8e6f1cae0a9c037857d01b648e40548803246a1f644098d53081212fc9918e6d2b2239ccaca85c30b9619547388709085239947498627047606f2acac3e904ae0e7c73884291cc956460948e6b1aa6102494f8e5b00b6228472981c91cae036c24581cf1caa01bc0d881d51cc60a9c91c8753246a))) (q (ReplayFast.packedGroup 6 0x30c411b400991e239c42a8800902560e640ad88a0846f056ca9684d68257307c4788e71001215447338d5307ee39a427d8e65080a399c4788e710aa200241fb8e6909f639941cf812b1ce612641368d5300ae0fa491a95c70b460b4c7318e57055a034c11b44fb884e13ea2d1c8f1001239c42a88d531862093c72c82850b461e921fbce6711e200240958e73093215441368d53074e0fdc0698e570e820fa43fa923f05a60ab472e82150fad1d061ff84d70b3e39b21fbc07311e200240958e730552399c24c8d5300ae571c1698e61055a494472e876d042a4ae2004c5511cce09b40038e6b001239a444e8e5d00f21fdc9598e5b1b2e017c7298d5307ee3c24153874087ef06d40e083f6913b399c1368d531cd60024734889d1b42396c1508d7d1e123e247294da18aa2001c03082af1b4522760048e691cce39ac44e8c1fa4e2396a44ec26d1aa64a9c3fa923f042a4b2c3eb8e728013399c735848b1aa63a4c2a880570012001c03d92b31cb6307c6cb8e5d05a64b2c73082b11ce6398c92892b70f462274179904c9b2f001cac687f6983f1544003807b2566396c733826d183e39cc15980c700be394c6be86271cb935f62458d531d26015c730837b1cc6494417992b70f46365a60fc48b1aa61024749826d00ae0aa41278e591cc20e2c1bd8e571cc606dc13e8e5d253e4adc91a95668aa3399c0628c1f05a6121c13688f11aa635f472d904b1cae034c6f08e6b0aa239cc25784a91b4239bc734923500e63c9c3a0d0511cc515466a982a9049e3964730827d06f6397492887411e1215426f0cd532096395c0698487018a02fc05c80570012001c09592d1093a4a5c7398e6f1cd206e40399239246a50d4a4b4da19aa604ac25496251cd535f63828c599382499c1494c1f818a0b4c450cc31143639821fbc8a11cc509b64788e7104da4b2c73989611cb6174c73385c30c3623c4985426d91e239c460f826d2b22399a136c8f112c2396c16783f71cd6354c245826d18b2397413e8de098b339bc7498d5300ae01c4150821520a2398c0e2924c983f23c42e1861b1ce10fde2e18e71000e04ac73985d31cce127c446842100520fda4b0c5c31b7123c66a9825704ba53f472d48a18702395a44dce5f0efb09f472c4743853e48e22a8d5031cd111b62458401260d090e6dc84ab1cbe0ff4017966b205108de72e81b7256d04ae11b8d530256397c73895730162307a11bc12b1cbe39c4251800706320af42f19536837b0eb47b7412b856603a47388c311cc2577c0958e6c82b7134c29e84d68257128c21588b6825306e4a4940ed81d23682013cd53004e04a472f80631cce124473480611cb6398405684871862093c72c828518b2454c23684d4804f009c00380ed05664b42013c009004e0054014807b003a39a473884911cce1784210956482530184ab940ed9aa6397c1298e5b1aa603b4090d2031f0d03b615e9572801330c40de8e6702b6395408181050012126424b8491091639cc7378e691cd6188c34f871929da3062004c12b1ce6090c72d80091cde007c01280ed1cae3f5c45040ed825204ac7398743001239bc2a881210be6394c4b080ed036a1da2095c0091cde04a42a8812102b639540de8e670be6394c00f812b1cbe4b6473582372ac2395a11bc129001239bc0958e5f024217cc72982431cb615444b081bd1cce174c44d412b84860c62094c1210486396c0de8e670be6394c4b08129046e39cc2e988f11afa398a094c0c50242090c72d80091cde06f473385f31ca603b404d8e932a6639ac72f946b05660ab40958e731cba1df42e98128846f04841218e5b0be6394c4b080ed057e0ae47318e5d03820bcc96241218486396c0048e6f037a399c0038e6d02423a4ca9985511cd6397c062858f28d60acc15685711ce639742e98d972b9e3ad2090c1bd1cce17cc7298e6d0486396c0048e6f02b63954076801f004a08dc0da81c10242395c73185931cfa354c3d08e731cd2174c1d38f11259e39ac43e87f9232254147304f118b2602c406292e722ee0d640b28fb4846f090c72d918f1cc608dc6bec2b1114108de11b87431f0a39ca11bc5f31ca6090c72d8d7d1cc2463c731815b1caa01644b080070ece48fc11b8fb91cbe0deca2783611cba0c141344d7d9e2239cc3a18d7ca31f17cc72982431cb6258407682f31e2239cc3a192269e233c442f98e5312c203b49138f85837a399c1218e5b0ba618dc0048e6f02b6395400f8025000e01c40398a271cba39a42538529018e1dac314934a9e23090c72d80091cde056c72a81bd1cce001c0628d7d00e201cc72e8e69057214a473985790c52174c9a58a269afb17cc6be8e528487090ca0a82af1cbe54cc2f98e530576398c0e094a29d6b056c72a81bd1cce143c2948eb51cd139f6257871f25cd1e86253931a8aa3007c012800701923a4c06384a11cd5002601580091cb6488c2a8477ba89e493c39795308aa3398c0048e5b2c3a397ca9985f31ca6070c015824729464882004c5f31ca60024179877b1cc500267dc8e5f037a399c3d08e730ba615442f98e53038613e44b080ed1e220024922477b8ef6395c7dc8e5f037a399c0ad8e550be6394c4b080ed1cc20deca278e5d00e239f40698d529cfb070c27c87688ef73ee472f81bd1cce1e8473985d31cfa15460de8e670be6) (q (ReplayFast.packedGroup 6 0x3dc0ca815a8e873cac3a190fea53f56cc86652978d261a6c6c1527185760922932c4dd2729494635796b499b7078c66d524d858612c433852498a9a567a922c7c705f141ce2a69072a45b0b2cb0551eb90a212f442594c72ca615fa8dfc5b52c9d39663978e58a31f0c7ca8c96328ee7499489944e38a92567a131c6090476098a089c4dd0d621b3caff888110fe222440f8829109e47b48d3850109c615fc02181b50226036c3b992f2a2a710dc9878434a22b1854a8b507383c61d82334c6350cd1416e35b833f24fa564c8e750518e6a14fc199943d0ed9413629e92f6a0970544b325029a8e61b2a28bc4df29ae145c812c1092cf5408e29f922ca03f0ce4506817d21253fce25183188e871d0c88a4fe98c2a583a71dce3b09a616927ddc10f09e1061608781849f73128c26b4fb7837206dcaf54b6796ce043c5344fb39f661bf4aca4fb38a6214b49c786950d32588c394944f0c653ec67c480c70ada39427c4c56b0c9a4dca7c3c64727513e163528b849f0718c431582b90ca93dce038924c9edf167c9244f2f809e0f5a793c2cb0fc249f2788c3570c8e387a75ad021060e40e2749c2cb21111166270845908c214548df91a69cfb1a949f84e599cb21c92739d1db05f139c635986cc9cdf0d5c72c96229cdb12eca0d4e6b8e5e0cac82d4e698dea0b6c43a46778b6219dca78862c9ccf0fdc34c88d89ccb0cfc3884e638856133a730c4dd0d6252ba442c48b1109397e0da81e89cbb178c4be4e5b8d8a159c32887209cb31cbc1ca83931fae1c8a72bc8a30f9a20ccb45830a82ef05c40bb81d30a5939561dc91949ca70aec9b04e39809e4d226f5c04b2691378636287249bab4c243924dc3a2aa10bc6d8c49d08a5117622b845d24a936b6249946c9b57030ca4d4da38356011c0d44da1808e56626cbc047012d360e1dc83f89afb360c5ce4d538aca3a52618c68b2a59307e2e083f697bf2f7c60f8db1049e3eea60fc259049a36b25efcfb31b56094c7d8475f807e03340bf875f02ad2f2e13b832d052519a625d8668947b18d482f4a298d4e4542478c8f1145228f45e5857d23d52f2e7f982571ba928a6514825d04a237ac2be8de691e323c47db901f0afa406a478c8f11796093c7e3857d20e52f2e6e1857d1c9d23c6ac0906a91431f8485287cd04ce0c2244ec33503511f963f2866a913718d4b2e47d780f6129ca4047b5898e45ba3d2c635174d1e8e5e5854d17bd1e8638283948f0f074c9d6477dacd618b23b6c735066650023a1cf2b081e38e211fc061047d1d0619a8163064e0a0c0d245bd865e16f22f9cf1710ee09ac3c381568b7b4fecb4f8f732c75168ea2881a48aa307642bb44fb84ee18c21fbc44b0c610e6624681c510050c6615f9484856b03643a142ad86660e5a14dc6fd2e01090e0e8970e804f036c9bb400d8caa12a4318400981a65d02003c4452751001618186e50289000e0018d53000a396c14d82a1049e397c3be8e5c800b000c05380051cc60a7415a8e5e800b000c05380048007001c72f8d5304a6396c0038e5f0006354c0068f86800f000c0138e67001202cc058800701d2554c7358e730912090c7348e5b076a56849958e708487009c733848d091e39bc73985f10485009e2458499092e39ac73980271cdd003610e80090162354c122800d1cbe097c73894a10bc65474733400d801202c400380e92aa639ac739848b0be2399a001c00d0006396c002c5f31ca6002406480b11aa6488412492051cb2096412e8e5f1ce203a407285e91cd6395c73385bd1109000e00685f31ca6002406480b31aa6015c12995a11cbe39c473080e901ca0dec7358e57036a0c6440192390e9e48d479782ad1cca00140019227047621f49918e66863301c40379022855b002406480b31aa63cbc0348e650812568a006c5f31ca6002406480b31aa6015c73181c1055a397c0748e6b0632396c1798257049e39c40068e5886330ab472f8e63056b354c9338e59006e00246dc85f31ca603a473581c10192015c12e926b138239c41138e5d0bce4adc3a994d2855b354c12c8253055a396410e8e5a855b00240588d5304a6543a142c5930f4108fe10e921c801b0a144019239244e1d3c3d18003001a3cbc034823f1cca10242e1937b1ccd0a16038827d1cb904862c7916480130024090831882b714840b941218012048415e8e7302b64092136d23508d9056e09082bd1ce600247f4815b257a399a0adcd5302b600246da8f8682b7048415e8e73056a397403882bb1cc60a5c0628009048209b473484fb1cca0e7c0ad426d9ce6397403883a702b7170c24c95331aa6015c12c8e591cc2516c732840507d239b491a8139247207047294121801204846a9412b88aa10f2004ce5f11e239c4004812b1cb617a46dc412b825639ac72f800900c6001c142815b091e12247398e69056601ec063415b850a397c0048063000e056c73982b325965314063415b82b63974150812b1cd63a4c6a98057055a085413642ad9cc2397c9ae9250850b056c72e82150542354c730812b1cd63a4c72f800900ae121c25584ad1cde39cc1368f830386394a136c0710eda1ed43eb415b9aa6093c44d412b9cbe001c4788e710012127c1368e5b0256108426b815b1aa6093c72c82851cc24eac181426d855e17a4a9b412b91e239c4004849f0842) (ReplayFast.packedGroup 6 0x2002056c0bd03f602f44a8800b0e5e55ec51f8011066602b409f8867035e28b41bd87250f0e2672516c0611459267605e833304fe4baa056c0bf015a35c48a6899c937726ec7014d7180c2004c01082331adf309465e824f194128fe05e895100161cbc19980610026008438382331936304c1278cae947324a44f489ff05ee25fa11cc2db04720d1c17c49cf80c228e44e78d71049a35ca4e7c24f04b23bba4a8c9cf12a128e60308ee71ade094c7744a2d930a4d2c30c49cf817a1cd41048f610a0e273c9a59652940709dcaea89ed8d3613ea4e7c507139e151405e90232c7d273e4e78881114644b451f86b910ca49ec3868349147218dc1f0897e939f141c51680bd0e6a0824a9d8013003e046c29f85af02121acc25880bd06661cd41048f610c1e27b4af58337072e0b0c4e7947093db207c4f691ed1405594e30c96a0a01f1424807563f817a007c009811b2a755746a6b963eaafb143c22949bb80c20964ae840bd817a027e04f89baa99b0b5ca6649cf8c6a273a49dc3351275267626a96a2817b267405e493b812a0a5205ec93b017a02b416983030a16018400980211c0640cc127957cac9f142c4ff409b813601a24cec2cb13394eee39693baac9b046c0a247498e92469aaffc9432bfd590e0dc81e8a01f017c807814aac7f47b44f8500f83fa29a2803d00f200d58ee36186ea927702f405680610026008449d562580c241da807c5d3201d4d2e0318061237f16e4323934aa1f356f434c93de8b6716cc8df4f55a1f23d52a5cc1ff2d714b3e13d83268e2b09dca0283250d221a6c0ec87070e2a4f62737c32b06ae58d473749438d621acc4a1529382a258fa4bbc9771c925d5488b4d6d866e39624bbcd6d12ee38f242bd2cf05d21a0434392928cd7215c3354c5186723144a5c93388013439c869849721a63f4c86e8f530012385ab0ec1511f1d41ee03b907aac1f2b2456883c71595582e8c293a8abe70d849b9836a92db100c4b6511ba21e446c20091209d1301b40398e88a46301bc91855e18a4a129c1dd52cb8afa4b2a749c60f1d25577e0a8967eabab0cb419055d38eee1fbc1e54b238d622c8a93ac48908b612fc93a8084a1f343e427c90f0a46f017424c9236ab6f56dc2b855cf8e5a5ccaae5c4e709ca00c2ae3d0e50cc2421aadbc5790e5a1c8aad9c1cb041956b69be80c52a1d568e31a84bb0cda18dcae185451be5568635386f52bae4182acfc0fb1b1d56663968d930b523fcc2d2447b88f64ebaac9c4fb09524f62ac8c049046527d616189f4ab1b081c07555858b8209d431652ff865a09dc1484dfd80f237f2954c06f25514b2e24480db02524bfa4cac1d106362652530c0e9094608dc9654a5d815e030c26b4a4d94ba29345305581abc22fba5c5c5490a8e2e2aa71d4e30d9555ce1ab956586560c8289bd12d226e4e72ab0c6f1282d5556874873d208d554e05c844f0a6214cc8bf86990c6554de3918fd70e495476a8e81a4aa6706940d7853b2de95476ab481788f5f01443d7551980e20a6491c550f81d2135a752c07100da3a92a82c72f06ae0ab220ac6970d3617da1a2d1a7068a1052a81c335151d53f6254955ca9e718d444854f188964ea2a76ce550bfd0b360a782cca6db39cc1b94aab8de61bd45554edf86724db476f54eb83a605d23e7c7cf1042535a8e0d1c10a31472ea7391cb1419534eb7b937ca99b1acc61354c9897619c294ac6a3252949b619f926c859b0b341b947618a8a1d82a51c4a908a51d860ed8760a93701d41475497857e0d9a936c37324da498aa4ac635175d524e31a8b4494d3004c00f8a68a8e72c6c6134b19826a16a20c2c151021e0612578c64b27512a560a8968124b1292e54a8a4b021e2bc252dca5b021e2c62980c051260129765268a5c94d3046c0a44a4da8e629345345491a34a3762526c34914995216ac294d6a9030d0c19f8a9495635be4558467b867e1bc444891ff248619ecb7e54758dea3daa506c339141951ce19f833914b551b631c8668a8d7078cb774ab58d4a1a9c55a54619e522b9aa2cc4bd19b546de5708a4703c62aea0c2d1b7030941d683a878ea87b2d1c47c8a5ea86b18a434f541b854e0a8c810541582fa5bba175d4cd05d53ca65e095ab15213c6e78d8f28a80303fca8653fb88b637ba98ac34926294f4e270855509fd1c461a48710a7930d2443253778d6213842a386cb2d0613fa591c6b30d5a2c8a59bcb210d7e2cda795c1b31e553fce0738ff28b9b06cc2e6528783b24a1a9aec49728b14d2635b95d492ef101c4bb49fd888e27f277dc32d1df53d460388f5092f314dc4bc519f8666467a991c25329214c6e24895b6a61f115ca7952978d1a4a5a7dcc0e91f71408e39a9022986314f4618530d8916518295ac07525693db62dc8f6c944b032c51251938a0e464a45dc49d1175154e0be8552802b00a400a43518e620d4272dc72d1cb527ee03689fa82f3073c0bc520b81c6482a288c6f50a213f767ee8620a6170d74b9446898d4a1a22984c32f2e154c1e35393c8a5e71a8c9e952cf8d4a5552962c5372be5005600a96429ec314f47b04a218a76288295ec56d2ba54ae629d95ac87eb46141fa84809bf718ac31884ad1bf53cf6119821f1e794ace06f93ae9363037c4d847878a521e1a8f1c04d23c53cae06694ea824b06ec092415b83a6)))) (q (q (ReplayFast.packedGroup 6 0xcac1ab94c1004608142b185690ace13645c884e90e4618dc323864f171e031c30190290416373a274c023040a158c26c86f3015a1a5c362957316122e3c1258b9d0c3e08ec6624205804602b410286970d261c6472087870c550816379820509b22e4401180ad06ae0cac39786750dee1c8c31b8647095e2e3c3019029058645dc1cb44d98de602b41ab8f111c3e2e3c4be8b090476181c30d8cc4840b008c056856b09b20c0410244d980160d5ca608e6f1cd658b434b948304f255ca102c00b015a0cac1ab94c1004615ac2b684d90e5e0814b9b8396840b002c39782050282031c6a497330c3d1366056835709b21cbc36295b889b302b46be800b06ae5304180906c88bb181c5cb4023815a0d5c3978de1004611741a784d888bb50ec3798b910c062e3a011c0ad06ae50ec379845d096213641a78dbb17062e445368023021e2b1a26cc0ad06ae1cbca1d87271bc251fcaac9451065637b4125850d1a8a341465f8d1f18e613e41798b0688bb02b41ab872f0e4e18dc26c845d2c461a541ab943b231614b429c850d099e34ca22ed43b0cea1bdc379845c89b302b41ab872f0e4e18dca1d86750dee1bcc1a7845d90d62e421a7d6230d2a14dc45941138c8e54c205fc53908964f7c298914909ce05c205ec6c1284102ee2b1872d0b5102b637a8b42813f47942c340618c3638d202fc6f32285015600592ff04ee13ec317869b1dda03b2008c0e51ff9002e05e800b06020044807800a802302f40058733013e0154008950080ab002c18080bc804719d433f94ae8043433c82185d321c9007e39a83332479002e005809e8027151431b937280170154005853b0026256449489e911ea042c4ff401393c6247cad588ec8017254405e8a1706da002c494891111fa246489688811112207c42794d7122a4efc2a3966f02fa044a005c95100aa285c05e805f002627a4507800b0f6e1efc8de8825109e007c084810f11ea15040fd89d3028a593c46985472885007ea6b89e8801702f400989510016004405f80bb003e4964056897e803f004c05e895913d223e447a801f109601542a089d303f6283c4a88a1700be04240a2965f2c9d007e00980550a82274c05e81fb141e1bcc4f489512866285c02f881f1066007c08481452c9e234c894854708b9007e40f91ed13fd004ea1980550e021bf44a8801f00c20084009912c804324fc49e95ab0a82230a009c95100aa1bf438094330026007c030800b00221c141a7802100450d3e05e80bf017602b62b89622804725a44b295ab0a822322010c8810f72002c00882d924ae08bc44087cd017a02fc05d85710e4a0cdc1bd973b0611007e0058011017a008c00f80210a8a1c94b1184e912860cdc17186cf0d3e22042d8834f0de602b416c8510869f251c4ee89f112e61374734406192a2285c03089470d66595a030c0bd00aa2544005801300221c0438286fd017e02ec0308023003e0084379857109d2250c39296230d9e0cdc1bd82e31102381434f87cd0b6202b416c83092e7a538a056c969126225bc26e8962802701544a8800b002627fc4ac8929015a02f402f81432c5a042451c40ad817a07ec47a810b13d1004e0058011142e250c3678889109e004c05e800b12861b3c440881f00be37440a1962d0a760424ae889112b9225a2009c0bd0dfa004c01081db0b021514392838104665892031c48b205d01564a880bb00c202b4031834f00aa097c12b84d91b6e050481944d980c25ac46578a6880ab25446b9834f017a13641be805489b355ec1a780bd2c4a0e0402ac951069e02b40ed8063142e0ffc008800b0e4a15144ce88dd00aa27fc4a184d8869f02f419880bd12a2002c397957b00c601841a7825704ba325c383434f92a2285c05680631c020d3c09f8011001655ec45883ff133a237402a89ff145a276202ac05513d22564494810b821e535202ac9e30da221fc41487c3110e216c440881f0d6213640ee80d700aa1374ad5874923da13fc45788fd00720e7c903810b09161d3c3a9902f0e7208ec2da82dd05f24da485048dd817a0db447a88dd11c21ac436884dd2bfe220443f881f105247b4280803518c526764ce88f511c21ac48d6499d8afe212c426881f11061b444f489ff21fa24a2458c0bd0e5e0ffc1b680bb00c2007c2a296230e4a05c41bd89cf17be261401a857d037210ac89295a902fa093c7be434f815a2672031c951017a35c4abd8a3f1376388409f8ee7069e036c030806311621c1c6048c111803093460548b1866202f2031c0bd00c6018402f8a1b06f630546008c0b1806306c0e082a705e603bc24588b1244d3b9e05e8061180e286c5ef4e21947e38060568dd180be007c00995b49b2336cc70a857d1c2135ce05e8d718e5e002a51fc9bb028228fa534c389017928fe05e8061182655ec1c490769377254405680bb00be2674abd8a691ba636dc4dd4a2dab5624521a7c0ad12a202fc05d8a2d0aee076c00f8013133a046c05e81db00c2017c0a1957b069e302c6f3842b143626121a7c0bd0e120d3c215919918120944616434f817a0db402f8d7b1b2237440da80ef049a38041bd8e21054e0bcc9c992e9069d28b60ed80ad12a202f4030805f133a28b40a1801100161cbc392957b06f626142158de72bda3742516c0ad2bc5267602f801f00265932400c23b0c0e) (q (ReplayFast.packedGroup 6 0x1f5a5c0c00b2a7d16ee00585ba96ff002c9174b0980164872484c00b121103b600580ec8633002c18c4b0780164fe2563c00b22f52b16005928a82df002c0b74ac3801646ba539c00b1ca129b60058f4694d7002c7794a698016590251fc00b2e6d28e60059720945b002cb934a1780165caa38ec00b0e39283e0058fd693ff002c98441f9801607e24f8c00b2de527a600593588987002c26149e380163d72260c00b09812776005963293b3002cb1b49d38016549a3fbc00b0fed273e00594829377002ca31499d801651da4bfc00b1db125e600593b48403002c1004973801645fa4b7c00b26ad25a600592d892cb002c96840c78016031a48cc00b227500c6005803090f34754b37418b970a2d7c48c887906122e4c5388ac91ace078c4b2878f031601f497f82c3241a2c2a4b2c82123da2e1a4acc1e3274121e648c895910f10186284806092b31cac35483091592359c4ac863527ca14f45be49599f0a008c43991b529ce2c2a48cc87912b21aa4184872b228a3e140118b9316fa18d44498851109e21a448c495990f20c244a8c32f2d9924c641493d890f321e449843858c6a0e1243cc87906120cbc5cc8b5f170e2e4c26e895116fa02549ca912d1615254631a84bb1b4d251e2b193de9287002c396969890f32e645c3893112862df456492ed021221e24a1c6b1004618d4aa48ac8927f043c17b493da30a17fa498cb9907772e1c6b390ec86132e141848b431592359c17b8b8686130eec18489298e561aa48a6430992520c242a28f8500462df45c9892d897618d492a430986120eec4948f8516fa2e4c31a84bb2b8618dc011830123561804a634929861202f41dd491fa71e14c238bc00b0186284ca9f430987760c247c28b5f00462df431a885110d2212c38b8b9312330b2cad147178e56142438b491180160254a248e9b2d921c740d648fd941a44ac0a782671ccd23861b882670586548238bc5370ac61c5c71d869512f10eee1dd8b99170a0c2456488e1172656ac5388335012a112c7c38b871afa13749f348e1861223841dd48f586721acc16c8c271e6247cc084814f03b62272470c72d0ac614e422588b127be14c41fb8695229e34246c943bb96fa18d45cc80230775237628481fd13851f3e19a80952d9206b421c9610877735645c3430986122e12185c3330a82458a184c8dd06121cac35483bb066245345a1800b0d822e344de8ac91ace29c416c81510f9e0c2c1808d6c91bb0c241dd8b430d521cac5c6914d16be359c5648a7102a2472c58543099ac60c241dd8b4317322b2416c8b0b15921acc6138109283a359a43cc1fd2891117604a829286130eec5c68b4316be2c2c5cc82db067244b4440888b0f9a1fa4185830906e2054413382c32a4229c21ddc87911ba1cac1dd8f8716fa2e1443c88dd0e560eec5a18f85171a117447a48dd91c21884464cfe322aa3e1a1ddc695077657849b5487991ba21e42dc8f8722aa23f243ccb7d170a117446488dd16862e3426f86351f0a23d421c802329e621e402f91bd0e8e151428d95c302a218dc53886690a7e2e4a47ac4df172e18d447a891116bd245618091aa92231b040118b0b05b61af448894211725244625d94c7228218dca1548f58c6a0b2cad08ac891bb232438086fd11c21b142dc86471f0e1c8c8aa901c9193237446486c12c7a23d247ec6a90d82191ca4e8fe11c3d23d622983bd0d523602464cb7d11ba455446486211fc523b6198839a91bb237447686310b622df45c686351f0a008c5a18b85172e2b245c384df05b2500a476c5b90c8e18ca470c8c916f9237613388e10d521cac383833516fa2e3446e8a7091c32df47c388c891bb18d45a1961d159123265cc802324a22e5a461c0e309a5217e88891050a263e8238ad4af17310c4e196871484db09b418e88d884db112c1fb862f0b724cfa102d3df1f8a1a6433f402380461bc45cd40ad9f9e186a011cb8504da08141898563015a008c39586a9228a14ec2678167172602b41978b7d097634cc4338ce88cff14e422583f71a1214c2189cb85004602b4102872b257209b6340867f14e22b2408794d08047008c28682050de2230c2e185b90c8e56f46a683d1099e343c699848f0626341415593a90c8a461442f826d1a3d230e6be86171a9122ce00595cb125a00c2458c5370ac61a64349852d0c4619aa011c023040a1cb42b18113060635f430b8cf490d71a7c414c00b25dd1c5e005856329be5664335431380460c0c43580ad06be0cdc10286750dee33b441492f30d9e1fa43e0888106e6207c0ed88b1062633c428685372e3e558c0968c670e2e13e46719185266213942964717960e2b1453588f917010c4e43583370dee4bcc3f4837117fa081405687170e3e158c67c866119d20c4c26748b1815a1a0433f958f02120ba42768ac2905333b410280ad116220a44598e1b1c3a1434313866a916733c45c480ad06be081453988b318ce13e467191851f66191ca3f48b3a69e514409b8c5718f605f464348b197fa081405687170e3e158c1898b9516fe133cb3048af8cbe0dc2435c02316bd20a605686930fcb1c6c9ec467d8c8e0f82335c56328ad144616587e489d314e438343138a72112c31783130e0d13661ae864f0e45082e37b867d059619ac85042058de62e32011c00b015a19d437b86f30e5e) (ReplayFast.packedGroup 6 0x13e4442524ba616492c1fd534b81ea0e522f2c5e51ca94c562318deea53f127ca874003806a00cc001497781a607b21eac3d512ed45065ea8be50aaa2fda7bad141262921c694f88711eea384298ace1721ba1024869530ba68a51fcae14871aaf21004705467190e219c2984c0e709a90d1625c83c707c60d12977c6b10d994bb6b83941524b14ba65508a5725bf56ac58a52d980f201d4a5f52118a8a579a05dc5370175268e25d86350cd224146f9867113460a7c0dc92108f9f535c3e788d2a5a30ce492e51f989c247e2958c2cb24f94ab649d801108b94a2e34a8d92a0ff094c83f526f9d3627c4b6c4d099a1224ea926c4bd175105a601281689ab71cb46ad523d866252e2628c6af18a12cde3588b369d131adc9e94081819602020f5c0db03d5221606988849aef1a5c6bb48dd8a7e23724fec53913f92e0e0378e88862f0c5c5c14d9b8e62366a583c075160d48be060930a8e830b843a0521d81b24d52013c1b9004d47e635395cc83d706e40f5482bac6a20aa8c3c6f5230d05be3d9816e94d358d453451f3878e59544698bc887771a541dd4d778d3a35dc4c051e5a55a551a4cec35f06ba26728f1c2030a7e5c4c07b8d40a3971bfc14651af83b24b22825c4e10aaa412a07ac14b01ea54328c7c603151945fe283917b8e6a49ba8bbc73504123d828b1c2090299458656c91ed15a1452625084a32be5450e35886b3163903d60a680f502953f9e34e86972aae105277cd4871fcd2f4692b95c115e9276621a843707e20f620b4c32d005a005c53489d904de05a40634b3f9df22cfa58fc6af163d1e8e3d1854917a12c7e35886b3163d403e807828c90df1b244374d778ac626546c943d587aa35dc714840d1c6d4506b758e110816433289dd74b114544661959430a2231edc3e191a882d7321c0b593b28b7716ec2fb5105827a04fc1ca50fd9b9a4d1c390505184964142850c08d090141ee024804d035d07e60fc81ae9b9f373c2b38c728e9b1d349a4506d990e14b24b7c3950b5225bc2d75051848a0abc146437f8162031426a437786ee0dfa2d5c3890b551df6125877ca03b0744a4b500fab4a0a427fec0b3018608327fbc5370e0d3fce5e991ed17793f9eac08bdc9fc318245fa4fd78d3214b27e7c3332ad13f1605796589f67012c0d74fb1a81e228a7d0c52d0e021a7a7bec3ad2c293d762bb81d30a653d1e1469591052137ae23e8deb09013cc69ba814a9e2307640634ef3879a11f26e7c5070e5a356c48c8dce9ddf14dc2d785a90aca2462774d257289a49f2639c72d18e53b9e31a8fde9db31cb429f85071286356c48c4e218ac2113c2964ac5895e2b12329c6530ca2031a456c54d0d4622b471088509d671bc48fc4e218cc6195cb0f42eb89ba043c17584ec961b153442349bd865a5802437cd6317360eac4378ac903162c3444087b916160b5c173822f0d5a309c6b38277137a11746b849bd937a09dcb528e21172e0f84324864b13d2031c0af92be9c4321fc89a88870e8e49ecb0b85450962386c6dd8e21171924462a089109c3b09dc192486f97362c2c5af8ac90686008c70e83430d6621bc738865b0e89395e1a4971b0a92054472b4e6f89be13bc92c4e698a7a16ba72cc4510c55394619a8e41812a15040d54e3b8a9247fa43bc17d10ed38862a48b929c0b05447024e0185965a5247ac73504060ab21d5cb99170a0eac5a18b9b0d5a008c5858ac91ace29c416d931511e6195c8f843ab96862e6c5858ac90692380429d83ab004638721d5cb0b15920d248f88f3111ea04240a783aa9c032c2c5a18b9b15920d240118e011c3b583432b8b409737062c5cd4e059122490c43b4e0196161acc36588811066207c5c28b8d09be535c4698e010f9f04241df87ce9723080ca6d8b9120451f3e2a087ce961b1b2c93186b3161938064408f85004635c44284dfd8c92192c0634dfb8c92557c25293a8927b24f49d44d5b8ad2356a6f0d5350a35374619b96489b9f44640634c7398e61c826dbc4b11fed369e32389f7232a3f8a6c0c0b122c135ce36286470e5135c631a8b7c9adb002c3914d4d82be28fa6a2cd451a9a116c22b8eb29a9b43042318eb69a8b3ae486b845f218534ce01c91249a3f159c2b48d0f86b2278a684d24d1d35341675d803301964ac267cd5c129ce08bc0848cec99eb1b0463995c299e3112c7c34ceda892571449d4ce3866a0254b6d445d866a117247acb4317322d7c58588f515912e0696f828c8a2f509472a43bb8d321a74a7643159702080406380e327450c260e8963883170c240c58357062a53041808b9c862b2e145cc83090316145c1dd835706561cbc8a281fb062a1a441cb956504fe18846b18809027e351a28bc5171f0a008c5c38b7d1ace137431a93f08a2f145c26783d10612062c1ab836d02f607ec3108d630a1a43ec88791211fce036c0db81e70f361d4c9038e4c8e2b408c4a1856912c9145e184818b069e0d5c195872f17322e1c5c684dd0d6208241cb86cf1ac6220438a881f106604246b397130a7e09fcb558516869f158c1a749438a7e250a005c00b1bf93316005907a990f002cae54c7b801639ba639c00b2b31319e00591e298af002ca9b4bfd8016554a5efc00b1bf52e76005906c972b002c7f94b91801641425c7c00b1f612e260058e589707002c8c747d78016))) (q (ReplayFast.packedGroup 6 0xdf4a74919f06b654ea01ec867006e041c397803d06b654c49a98fbf147d00f6433872f0c1e0df401b835705fa041ca3d837b06b20d6c0bd86c90c3249c4a62900d208e3f4c51f848721d20aa4384844d094e2594255862f21ba1cf413f80db0c8a3aec42e803d1939113624390e90552016c38490e72b2a06e48aa849d0e7a4374513864501b65392083c03710ce183c1be82fd0d9253a48cf8a39020e175ca9f8618833b06bc07b96f4820f0ccca74872f233e0a5451c808f089a129c255862b0d321a6c34685bf105246640ce83d90332068c1cd8107027251da226c08f0e5e565422683d92ad1175eb5385670d164dca17ec867006e0d64307837d0a76467c8cc94c50d162e3a131c6952d8d00de36488670c1e0df439795ed059e0b44161817b06da45ec660864d0c8e18644be94c52a7606c40f88b1f0e2e1354365888710fe1eac42d87470f863b64a0794dd163e18dca4992511cd60b6c131823b1fea0bf48358fc70bae00dc44283e322493b66a4e8695171d1c5e76c85690e2d330639795ed05a24eec39187270d161a4c36295b10c5618648aa8cc1094e135421890b89cd72fac3348baa86fb219c73583312be60df2affd43d15e90df639786a315c22a8456584bb0d6644b431a94711102221c44482c31dba1d1c4278aad0cd20d5c1be53bba98a4eea735c8671cd657ceaf991430d9622043dc86a32c2e3b7451e53bb86621cbc39385670ad228fc9dd55f386621cbca3ac357205309dc77d8dec9cd71a8c5508acb0d6644b431a88811dba2ab41ab9475058657fc814437d9cd60e5c31b837ca8eb0d5c195872f277708241cb4f9d8c8e4eea51eca5f1f3a2d1a433c60f10ce57cca4a8a3d22f63ca251ed47516b1219e43386ad0de2587451e905f174658b6356854d161a19648d6561daabe53728bdc8591796467c03a808f1a9a27a4ac9869b1052058ca024867ac3a5a9c346919f040614fc39a886722f618c431686370952355c2a29446ac3b5874af9562589f6564c229561fab562e7ab0eca3d14ee3e745cf56178c6a29dc5a29611ae622e7aaf9d5f315cd493e444884f1209353613b8a03257e26f42548d4ca2f70b3c29f8203066209fcb8981ab249e1db409f917b12d2408a8fac27727b23bb46fe935490cf5a9c29f8331003e23d442c828d056e493c1b5886723e9580619b95ff8c6e26f2af9c60f147a2b2aa1fd43f282157b60fd82acabcf49c44c255e3994a330cae8c24f185941b603b807b0a611dae3b58d8493e327c48364053811e014a93ac0d124e93ece08c8fb2ab9b18dc2794f9d821e54ac7ce86ca89df043c27788f8ab9718d4a644ad795ae0544522500ba016384c12c90869f07112cade853909f63e0c25780c3123d57263828294ab8b074c063414d829a05240e4812c9b7f19d46df55b988521432adac089011e56a66fe8e58ab471cd47fb5005ae1a4012ad0c257206556661ea84310315560605580b705a653a26f1c07900ea02ac05b8de2aaf70dfc9be557989461284393493d8b7224f2ab9c9b51b9a18baab4d1551b620f54218886eaa77193c32680c6a6231b1432381130e4654ec988555f8c6a2ea222cc4590afd556631a8b60aaa71abc480550f8d8a191ca878f86aa7f1cbc36286471f0e044c39184a706b615c2a87d50f233154ee2538f86aa6f0b3c1c59535923216ba928cb2f24a22c3a1bec72f03b60df4b468580aa672fb454781e316e9549e29b85630e5a5c7c0a085a4aa1f147c9b9550786b605c2a80c4c71b6153463968647214a044c9dd827129a13dd67ba818aa49b12e49265421a8422e62a76cbd523da2efa6e7c5071b9d29d625e84b914e953462b48360a983256c39054bfadea44e40e98726a97318b431785bf08a5527e0ba81d103a61c92a4ec56d1d29525e22694898c9a18aaa41c71912b618aaa3bc4331e06062a72cd10f00f220a472c8030a8c712bc7c154578a2a582426f8bb0965b180c597467f8ac622c44a3867f25152bfe59689a515fd51362a2863721f14a5e1908d8706d118ce94b8632a8870314122543394fe0f8c546516d8a0e1c1437f916ca20f170488354319f8a247a59cd6e11b312bbe577834906862ce2577caef067e2bea944cffd25a54916a4f8482a20f20a48838079221d4626096814296e3542c643852e96a70314a444b2d96a62dc419c8b2ca23702c40598654a20f20a431280b7231143fe35c870f248a22925f8c6f125111e8e3d18bf092db446c4b69107080e43faa15c3b507de3e0a9f1d3e305195086a108bbea84b39c45995421878e2eb2a0ec635175950562bc85a6a81f1bcc37a8b4ca5034a045f351898b7e443c8c48654a807112431853f9acb614ba1c7c6fd071e35025f4c6f516b11e8e3d18be90a8e2f625f8c7a317e14fc603a807b2a0d3dd630b8f74a1730f4485c53e78b5e16a407493d38942134a9dac2af2aad4ece12790669c87144c72153a3805a0f5a9cac29b2a660e5a800c49f09ad39368009395081a103c72653959c8a1044890536b895a4dca829d01120a6093c7134633a30a18ca9abd3571bb94d66399963aa1ab4d642e485cb21a94d6681e85c7209118cea3f8632a6af40f42049040a6ab00343165253a21e455c00685bf2311443e316862f00f620a285cc3d5075540068879107082638ba6e9d0b924a6374c1299000a69f) (q (ReplayFast.packedGroup 6 0x1a26fcc54d20b5377e81a8ddf04be095c8164ddf9bf209546ef4ff981b612fc0f68635059245427d8c05d00e6124491c4e538eba48d423685c30c31385629b94149c1f39747294d9d9c1e38542898d9c9df33fe477c8bd69e0739349c18f0293db0cb439783571a9a40a2452c9ed2809223e1658ee889ff137444d43e589ba1ad42a693491f62496c45188a51152207c416884f23da13fc2c08043111e0f94ae94edba30a3b6c8fd847c8a2f145c8ca515b88c6456c2364dd1910221fc41991351ba157ce2f0947eab9b122422b9180aa130c6ca2f53d58fd6355224bc0712a11003e3ba87f309f2125c00783c09f8300e4034920701a63f02940d3d5044540465d78b0f06862d827fccef92501389e0e581cd28750ee61dc90fc9b97372c808909104b2389a6e5cdcb1bf209747fc4e539c3e394cae14dcb84b6097c6e552ab818a4aaaab4c9c11b720a3a9d1c0172745553eaa78452a6cb02c49b24d839c9a1d0c36d8d82aa9b0ac470f5531a4e225f470f5523a63a433a390d34528fe1c82a82c4a30ca94fe629d93f8a9571bf4a5554e9a07a125c82254e5950a2f94ad58adc80230a4c0088294a9a3042479d54c98a8a24b2977c5710e4147ae37a8a758c6a47aa537ca7514dd24462568910a3af15248eb94d69ecb1bc49778f650cb257daa5ac53928b9493631c86b50a8a46c25bed24d09762df2a4dd293176d35266a486cca27744ec38754978de6151c49654398a9a49ee2bf943924f551ee37886f317cd51de5cd85491719518e25c8b92a89b2a44573810f178150ae35286a715a1494eb7b9252a84b11448f7826ca8230efc77e5245a48a133a1e7c3cf01223bf2a01c33303f6347a9ffc4bd06f94fa637897089f633ec49a4468989ba1aec34453c5a30a0fd424153bb896e4ffa3d0c6fd0f414e069ef95bd07ee23647e281d300154d362b580c6a5e74f7c22591eea5bf37f42fb52d59bfa18b2956d10f0c6212a418c529784ea09b27a6c2731e994a566fd8da68f6b024c1e787b4a4a31d946c7524f80f2526a924c3d71e5e59f2918c7b90f9a1b62875c541012243aa85fc541012242fa907c0cd26990c9e0b18326a3df518c31551e3889200c2242c095066a1504956845d127651240d5827104ea4df407b82d329ee553424251c3828204fca24426d8a765adc13651478bfe108c2fb4e218d2a3882562d20f07290fc61f8942a92cb1504a6283330e5e46848cc8691158a451c8a780952892350407b91c312ca0e5a8e1d6f52b7a1c7c9ef4ac58e5e0ccc1ab92d50996588c562872281ab037406a8e1092cb4684392872303a60acc4b291390a521202811d0b918cd35366a692fe9a3f0464b3e4ac78a82112c0b0853086d7150404a8735228e080c6a091e32892453ca6d8d771a3e074c1b59139158e23d268fc73506664f7c81196f522090dae0ec836b056e0afc31645d79a3e0b3c2eb50b9805e470a812d6a513d1347e10194db204623d405d95051a3d1b6692c90250db127f64fe89fea14354ec9e24e6b82a252d26c3d06513823db24cec8fd2b7a1f5431b8e6a888b0cb413b8bcb0126023439e807513ba29a46c3899d2a761114317403d865a09dc42c8bcb0e7a01d404989dd14d22d4c01e501781260f5a7fad39d289a3a1a578c277252d27f613d8a68816b16e429c82051e8a112c4fe8af127520fdc13a8031016a37f426090a085d70b5c1754d778a7a53bca9686910d1a35da7ebc72f0662112c2748efd298a1a2c346808d0c6209c45c74f4581260f3c77e4e058c6e0f826e8cf452b9a548a102c44b09f6280c34c82049aef09dc9e7959328aa27a2660d4d7296a05f4a084a3d84ee0f843259296916710e4a9145c58b8a29dcb0f8aca8b8b330451e88b30b8a35dc87792df177644b40f1924e9aef18d42e28a3d1982356452b8e0525e61d2c54491331112213c44387471aee18048c78df30d8a3db432385451ba21ca26bbc6f514be2a24a6482c310b1330601b85c515c246dc9278fd6947b29fc56c95ab176122ce01b868194ca2aecad58b648b8b183c2e28ff5202e1a0431a90ef162a39c43798bb70c6a171480b8ff50d0243bc58a88b31ce21bd46bb8cc114791a0601b8bd70d02180c5fe8bd28d0318d4340905f821e2ec27fad017006e18d45508ae71fea2ff49994ff59ce21bcc37a8add1fea2ab280bc635202d171652b8a7f006e18d480b8a910b8a297c82f8bfd231d417e73886f3150a3fd66bb8cc09faf44cc56c4fc7963a519c5954f3f84762b8a51eca3d15593b6682f94249cd722ac9ce4be98de22fa2702d017152122ce82f8bc111662b9a6dfc01b2c49338e35187e10fc636fc4284cc197964fa4a0293cf10b200f400b81d102e63cfcac98561089e3f5a64ed3cf23de2162613c50f22a92ff633e94d096e309348d44b078de221ca488d3af085d22ce0878681a52a19d43408c26915b18d456548678e5a5cb242ec53b16e102d600b80b490b70cd448848298b7e525a3afc6990c591cf62df94028e2f1adc45645ab8e6a16aa38ac6f51c091916379938083f358c40fc416b8a82338a05ac0b502d5175ea6d87148417181c105426da0da22ca102c26d040911360dd923086fb1adc924431781662ff217ec077062d041e0d9875e807b0384583403790ce00dc083803d05a20d6ca62953a820f00dc433803d0c1e) (ReplayFast.packedGroup 6 0x40ac02e8383208212341ce80c919be12fc333866108aa411c824862720425464421923507cd210e1cf903b2086012c214941887cf0e741c1904101c240ac3309049091a032425f845501be3ef40dc8ddd016602bc1f3887d09f2170c79c8627223640843848f511086156c2878e2508a5337e06f8fbd1bba0e0c820839d019200040708ec698d3411466f92d7207e31a474c80e1247640aa634d04518d23772763d02b053e0a64763904898d30e0c820848d073a032405993a50eae206c63453a5873a289296bc383208212341ce92d7102e20543a98805274a40ac070965b1d314e9614f82c315e641241c19041037a4c3c81d52d7873a0e0c82080c9097e116c22b8e9920760384815829f2ca5337e1c19041208a337c74c80e101be377481592d70cc2199c91d9049208e40fc0de95cd20754b5e6ee8fbd070641041ce80c90003015c40b88130ea6009c0008068a4770e0c82086610cce412491d904699bf0e0c8209045091a0e7406480b300da4b5c79c80590386200c66f52d7816602c405593a51f7a4b5cb2756538cce41240de9046ac9f3774019902b073a0e0c82080c9264628943a8875b010a19842319049037a40eaa46cddd00660e0c820839d24e94e9603683832082411424693a5004e4e9e02b8ddca74b0e741c19041019202cc66fc81318d312fc231903b2762410a1cec39d2085261e778823d207d0e761ce80b3130e4ec481d4987870641043eec40f1bb910f6330902a873b4d5c1c1c0c9195e03a407180e720563a647de8ddd00da00cc02b838320920e7412c80691fd60ffc9d29323070e10f481e951b2cb231a43ad9021291a0a6481f84910ecd10f61c1904901d240ac6ee80e31d320e749918033019201a41ff95f2873b0e0c8248ddd01c63a64064874f0ea21fac3ad87dd07fe261c82293a7083240ec20890470bc2337ca0f839d207e117c249843ca74f0ffc6ee80332ca6546a4c3cddd208600cc2c793a7207a102c82389871cc54e9e82183ff1bea40ecaf98411208d4e969bc9042847b05ec0bf8f8101ee08f2763c62720411f7682183832092039c7de80e31d3203a49bc8ec71de21f7420f95f315e53b1e3a8875b1d8d4de60dc81b7208a4a1c81c47dda07a1d543ce83832092377402b80e71f7a038c74c80e9205603243ee849129d240fc2c792870f0e40e47c0836f26f11f763a7806d243a40e494390450ec7003c0998f38870737740718e9900660324b2787632a3601a43b1903d09324e9482280e920560a7c6ee805701c63a6403680e71f7a03243a78383100606cc7c04763a0864e94822964f207603a481580e31d3202cc057841f232a1f748c2839d0a1e40fc24a845f0876202c3b193a6a74b039c7de81b901c63a646ee849b01d240ac14f90432c9e40ec02b80cf0ea6097c823842b2cb6546c8c293a5207d596e5128ddc87071d443ad874f2c9e40ec074902b053e377402b80e31d3200cc03680e71f7a0324b2d8803036a3ce4042845f207e0e0c0bd8080acbb0c74810565b815e02c40558499092a40f481f954b0a52130c8cd564fa086106481e849901d240ac14f8ddd00ae038c74c806d01921094b2787670eb659660199653810a11541e8564f81ce3ef40d981b51f02586ea288f38a6c31cac36095c326c21c8aab3c48b01ae12fc40b92350ea6559a630cc610e0d4786354872b228923f619c91e111f92c2635e83430c72586a4b4c0951dfa590422595bd2b0a18bc34c869b0d1a1a4c13888d912d22c2414a564d835a4fd613393f48627059c13b83129c8349643db924305b20cd422e893b04ce0b0c18791fd029e076c720564986720b32b20c16509ce236294bc335052a0a340479296ab6f26ec00595b692d31504b6c89690a59386e19b8a6886270c4c70d518b8d4e1bd431a94f3255e1be492181db2315482619b87250e46151431b91d306de19b2470c6fd066a02249048f3a859b0b3408492590f6e1ee492187e111c24cea166c541012a0cd4a2481ad03b60b32b1fc3350519215e3528856a3171f0436c473d86624f3c13b89bd14063bec39e8697064a51542548a7322ae0bf285fc33104ee26f45018efb231612a488d9157201d130626090bf24dd58ee9e782770d364d52b1cc6b9069238ea1c2c1db070957e629c868f0d3246647c154af8de257e27f4c3011fd1523623583d0a5fb034c98c522da6a637f289fd13f0e6257cc37386c328fd44fe39885a50a7a0f443a18d712856169c89f87310b4a14f41e887430b4e08245af513f8046076c9164947928e291c1018964928f1cb4198913f128e2b746bb8aad0a7a466461886c902f60544a4f9177031618343108c8086d72b9c456948d25fa0dac523548d957644cc44587e9154244de89b865b2d294bf657388ad0a7a2b4497e88ad22661d2444083bf106611f48d98439291a2b7297ecad109ba22b46bb8aad0a7a54b435886c9098e2b2497e860d110252bc3e682090c42325443b8aa0ab371534acd934892b714a44ad56378066032c6d69685010558ce2508f10a6cf01c49b356318a1e15bab0fd1ef0a594f6e9ed93e08c8b13842aa8644ac3b15345c356178d720be4b678864abef08bc01b55d9a1725892ae9c6a71db924f685289c11279505616595f4a6b75a6c9ad52ed8812000a81ac7e90f821f54976502d865a09dcaec40038006)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x411c36f8707023605ec0c996371f010ece1d8810722c90ec61e8813d1f7a04cc79c8ddd0a1a0c7c81e904126ae221427c90451e5e062c1d883b32702255a2d6cddd08ee3a64235903f07ce102c8238491074e16b498f83ec8b5b3774065803308aa013c3fa875b010605ec0bf8fcb1f010c7e02792c081f703ec07c83ad195e0c7a2a7c107093a13521f5c4a109a90f9e9238a2487bf106481e43798b3e410a0b8cddd01ae32bc1bc838920723cdc0b8439d8c7641221ccc65d20910e46a539022870740ac0de8ec6863f46341fc423d826e3ce20f5c48f091a4124507904482e321f48104159837215f42468f510f3a0f7a083c1eb02b23e040b88e9902fe06047de8ef101ca041c0269076820f041c0f581591f0205c474c81811de203e49894171820e05647c081eb02f6037c7de817d1de203e46f2415983d605ec1c1904102b241142468107015e040c4ca817120720c7c0e29021047a3a6407080df1bba40ac7de8f510afa0dbc3ce8976847b041c0f5817b132a40e408180af02e20c7c8108159208a07141c19041091a03246ee805725ae4ada0f5c1eb1d3237741ce88988457118cb438eea83d70e0c8208159208a1234083839d0192038406f8ddd20563ef402b857d0456500481c839106de0a740f5879707d60e642d6899884570e0c8208159208a037c7de857d01c240ac6ee839d019202cc79c8e5f0f361e5c3a9800f1f820f9c81e866120764dec2f0904882b3041c1ce8383208203241158fbd0bd6056481d8ddd1f8200e43a787510eaa1e043ad879d0a9e3e0411e8eeb224a07a474c857b01c2466c815850f06de055c81c80f30bc908f611e8e9904563ef42a78f8102fa3bc408380f90f5a37922a7c15920760e741c1822b1bba3f043a787eb0f5a041c82080af020605cc74e854e847b056481d839d070608ac6ee8fc10e9e1fac3d68fbd020e4104057817f047a3e0481f810302e6143c6aa47ad82f6056481d83832082377476280891d3117ae0db81b520721796a008f3882b30564821423d830608f22ecc5cd1f0105661158fbd1bea40f40ac80e10096041c83b82210465156607f812c8457156481d80ab016602c44e7902b015e25e474c8ddd020e1a5c34e839d070641046578a250e9e1eb42ec845508b640fc1d7895b1f0222640c08ef101f2013c0188c6704563faca2990208bb30e746f74559816602c405789791d3237741ce8383262a41022a7c50f1aaa40fa1f3cddd073a289474c80e115e50eee244903e847b08f47784107a0860f9c74c8107207a0eec1ce80b3016202ac6ee81591f7a273c815854f0ab217942ec903a8bcb0e741cf8a25006625322ecc42903164b9a2a7c3bb07ce02ac05980b1020e40f40ac8fbd139e40ac22a83e71d320e0c82083bb08b640fcaf080b1195e199c33090472092188c31385d90d3e1c6400641599d32377401983832082122c1ce80c903b64b5c075875d0f0a1e6c4038817058628943a793912076056425f8f2b08aa116c293cf811a3640fa0acc06d07064104245805d019232b42bd919b0a1e149c22d8465207e14a47c0817f0366079c0ac880306764182293c0c9015e3074041931b130d0f9e08383bb01c2377481583e72076097c8238429011a0f421f5c33706de48741c8898887cf037c7de80e1205637741c19041207a122c02e839d019200e481780690b861d3c3a987eb0cc2412499f9039036e4adc98788412041041e1dd8383208202cc65783e7208e041c74c80e1023f199c8154107995e02cc1dd83e7208e37d41c1904107d640ac0728fbd1bba179432e9049020e59b438c9156820f40ec1c1904108c601f482383bb073a03240578caf0bd6153c81f847f091212fc2bd8fc5233646ac28785270c1e3e045d295451622041c08f8f388bcb4b5c40b454f8a4a57848b7919a87d70eec1c19041195e02cc2a783e7884617949a243bb870641040598caf208a0f9c2be8fbd2086039481583eb207a156421195f307f60eec8c64559870641042a7c667208d0fae1c19041208a12ec05780b101660e0c820857d1f7a25e474c8ddd0066015c072902b208612341ce80c910f61d7491a9323058e48cc2a7930d07d640ec2e184290c350f9e8228c69207a0f9c74c85591f7a2054a46903e902b377466f8383208212341ce80c91bb612fc40a875b10f5376e072902b1bba0e0c820839d08aa118c313903b2042376c91d87b09bb70ebca298f591fd504be0978f388ab301b402e83832082123406481b90ab248e496b8ddc8ab315646ee48418c4e40fa2acc1b919be18dc1c19041091a0e7406480b3195a32c496b8817108212fc22a845b08ca118c81f903b2aba189c287941b0ab6589c2ac4cdf87064104246839d0192337c81f83a708b6376a66fd04919be40ac072805d1e12337c81580e51f7a06e46ee8383208212341ce80c9016618ec31f915b20764b5c40b8841097e156c22a850f2ab94b5e1ce923b8ea62892784cfbd00da0e0c820839d004e1d3cb2d4cdf8706198482043e798d240f482283832082038481583e719be3b1e330904899bf40fc6ee8383208241147128cdf20753896ae68815100a4c3a66fd03f01be3ef40dc80e1205637741c19041073a337c81082991e12170c333911b208e410c214818a99bf038443ec28320ed210e313904887cf037c7de81b901c2) (ReplayFast.packedGroup 6 0x41c0538d970a7a3774657828705060a2c0f993212056408462090450b4236f482081591f7904be0228ddd0af640f4097819b20824d5c24580d703421154ab384bf0b86205c3a984fd144a365474c8feb0a7a0a2c9d5861c83e716242c89320834304ac81d80d7014e01142bd8107275e5cbc74c83af144a40fc3ab845b2659066e097903d008a029c2cf858f1f7a41140cd903b0266142479c84f90b5a52420cdc0450b3e3ef42c790451bba034c81e8405007201a43b1874e825f141c022412b814e01142bd83cb240e4a848c040a7808a15ec0bd812b1d32066c0c88fbd1f0206cc053903b025e410406d81e9031b1e6c3a992071bb904be0958e9903420be2053c12b1d32068402281f302563a640cd8fbd03223e040d9806f02f601142bd904101b607a43cd8753025e40f402e848b263237749ab8d95058e029a097cddd02563a640cd8fbd03223e040d980450af605ec82080db03d21e6c3a981a10a7e04bc6ca8feb27560a1c579841d0c41056e22a8471077612fa097c3ad02563a64820804700ea0ffc209904701f6252c018412b808a14fc0bd857b00fa04ac81d8ddd025e3ef40c6904101960ffc9ab83ad07ea5cba065c0cb144a056c3aa90450f3a590a0c6c18d1f02064c17cc04503e732bc6209042831b04bc7de8ddd0066032c095903b00fa011429f817b0af6041c0a78f2b03561e6c3cc86ff0ea61de43ad8a2501060ffc22a818d03e64f4c2d441f3808a163cb97904502660eb479c903d01e60f020c6c53f0b5e54a46fa9356825f04ac81d817b008a06340f982031f0204bc1bc8ddd0196015c036904105f2411c18f81550916122481e903f083a461218fd0411bba032c3ac874f28de289481f83ff230a4d5a0aac1bb0eea1e04401921902aa0a5c1a3830506c240e217cc1bb0066104c1d98a2508aa116c3a7903f0f02359428794fd073104ae09582dd81963772095c04520860be479c803f077e05ec2bd81071bba3b14820859f1f7a397c3cd87990ea61d6c51292990106546c8238455093e497a022c31f07fe011416e903b02560e8c0bd83a508aa11bc74c803f1bba0ece51280cb26dd0e96022854f02550e8e0958045020e0e8c2378d968747377418f8045025612741ff8e99020e135422a8dee825704ac17cc133208504ae022831f025610ac821412b9e7240fc8218045063e0ffc20f8ddd207a04ac1f382f88257011418f841f207a13e409590448683128401c903d003a016408380d3036a318c94c902f0e9e43543c08803250e0a5c81c80c70676074c0aa8f8082570114250831f083e40f424882dd20760e841ff810705de1d3c3f5812b09a90bbe25a8ddc85bb011418f842520850116022904282b7036c0198a250ea21d543ad879d010651bc79584550a4d00060dc80db102e206400087530f3a28946ca89771d320b14053cfeb050e40aa022d041063e0ffc09e81331f7a377479c815b207a106c211903b208e481c3a787eb05ba41140538f81008a047a16ed2070eae206c3aa879d01b615f42468e5f230205ec1e540a789561e1c0e99131207d011690387510fde1d3c3ba801d007240f40da805701b6041c6578cad196201bc079812524321afc0538027100641142478489209240fc4b985ef076a40e417782dd0e76083c018804d02323fac1e5804485bb0e8c1d292fa814f481c3a7877524321d5c40d87550f3a00e40da8107195a32c414b80a705ba40e47fc857d208a12ac78842dd8682506c631817f04fe3a620adc13d1f7a04cc79c81b51bba015c82080db063e0ffc656848b110a13e427b904502b610a4823801d05ba3e0403784fd0eba1e1491c85eb20560ecc74c803302fe020c2328d6528de017a2f5c107056a0a74824897320710ece18f815b08520eca27ec4fd1bb90b768238ddd063e0ffc3c381d3207e0b7427ec753096b289417cce9907662bca16ec01d020e3ec414b80c7095e0e620adc1331e7204f47de90411bba221427c904509160f7406d831f020e32b4658903b086200e4903839f205e18043a787510ea61dd43ad93911d320b747c0819102b61e1c23e8d9685bb221427b84fd036a015c06d806f01e6486439d82dd0b6a21d442a87c526d20be21e5c10708aa118c6cb8e9887670a1c6d7431fa0860c7c09e8fbc863f0ecc08390431bba034c18f903b007255d48b981331e7206d41e59331207a546c0348b870e9e13e43c087eb208a5ba422a818b2716255c0e9850f1f02359498d817f207e11bc74c43cb8766041c6ee831f207600e482087dd240e1d3c3a887ef096a365c22a85e5207e461481e839f079517963f5930e896b40ec82092070ea21d6c9c88e988767377418f903b02f60ecc82084b51d8a3a6225ac7dd02f606447c0806f0366036c0838ddd00ae00e490391250e9e1d541b6879d03d212d4401829705920b4c81543b3820e377406985eb1f0217941d9874f0fd6459426784d71176411424f903f207a1154b8c43b3863e40ec6ee8039076601a22f2c31f2076377401c817b0bc917ae18f903b1bba00e40bd81910bcb3a642f280830eba1d4c1d98a248bcb041c22a845f2cd24d945bf903e87670c7c81d81070fba546c800904087630b5c88894e6863f410c18f903d07a20ec4235903f074e11dc74c847508aa04cc79c8ddd0a1a4e8c0278caf0766411427c8b870816)) (q (ReplayFast.packedGroup 6 0x1004245839f00ba036c02188030fd905a60ac80fb08e6410c6578169032e1c1c2c8878682d3047c083807b02b2074c06385291d3a53ac0b4835d0af1056607d846f20820c7c81d8401091603447de80db08aa41142be8001897e00046ee411f81f611bc820831f2076100424580d11f7a036c22a80451de2129c2219045031a06e42be81e9097e05ec0be88131f02003c97c8f3881f703447de831f207601147788107023e410406d80fb0186121c25284a7095240f4822818d209206e42be81e902f605f404b8f811bba005c903902f02e61d3c287883d0c72156a07dc0fb023e41040688fbd008a3bc40f98159207a4554aa5850f1f0208f62e68ddc82b3377408f904109160c7c81d839f00ba07cc07d854501a23ef406d80451de2010c21c8cad1962481c817874f0fe61e0498686bb02b215ec3c38f8100de03c40d9817d0ee2055c97887392c12138416c85b52371056608f9041063e40ec90387550f3a122c02e80fb01a23ef406d904300f60114778810702b2031c14b823d1f021e1c294895b0b2215e401683bd2a764f64a5f423d80de06cc0be92fc81f703447de811f2082036c18f903b008a3bc40839045091a06e42be818d03d207b40bd817d06da025c7c08ddd0036103c90384530e9e143c41e855b0e1203ec17c903c81f7410418f903b208604bc07d81d102da2bfc81c418d863e063481d41f3863e40ec1ff8401230a40f208fc0d11f7a410ca5e819a81a3410c08380d11d32047c24e846f03e5047e18f903b00f6041c8208ddd00ae035c903874f047a40f4252811f018e1f5c66281cb208a3e0481c848d255207ae15588432835047e03d9043208208f481e84a5230a108c09b8f39063e40ec6ee92070ea603048208ddd01ae015c08382c72072070408f81eb0fee4adc810411fa08e047c82042c7a08e410415f8398847b410c11e848b20860a1418f903b1bba481c3a787750ea6035c02b8107078241142c987870fae3e0414b806f037648e2142c0451de203bc11e40d1863e03441ff91852a350346022831f1de203447c081811bba40ec02183b308aa0b1a068c06d2086011477881371e7203bc14290450386034438e829705de40f4a7484f905ba1da2177d4bd2085034682181371e720a1482281c3008a3bc4077805900da0c7c81d8107208203441d1848d207a12948c28cc507fe108c14b922505dd0e8e200848b06f30f0427c877f0ff64d4218fd043008a3bc46eb8e99074640f418f9041007603440c181811f7a3e046ee935700061d3c09b8f39001e0a14822431fa0860e8c24e842506f10ad62cb84d4839303c40be88b925e1032e25583b522aa115403d80451de2041c8c2934707fe032c0ac81d3039a07643cc87970f3e3e047de90390eb6206c0be82b526be41048108627097e123c82440cb8b72031c2b8857925aa26ecae74081808a3bc40e481cf0bb23ef201dc0451de200ec0778f3901e2029a01dd043074a41040228ef100763774040903f08b60ecc1ff935708260eb46fa9047208a06f40979301232a143483b95c325563be4a5a83d0810337741d2904101a20114778803b00fa0e8c81e935725da1d3c3a887750f021e9c08a80cb1f7a020482283c10479020602280d100fa0e8c81e92ed0b261e1c04040cba0820114778803b076611941d283bf063e032c822857b0f0e57942a98f80874b410481d8ec51bb902060408f808747106c8c2437988d6066c7b78fbc863f011477881830afa032a040c7510eb60202163c0451de23e040c08ddd020e40ec7629041208612740f9c59f09a902060228ef1030202020cdcddd033640f40228ef101a607cc3a787550f3a0b1c0bd81831d3213ac90585292a36411417cc00f2c350b1e24e810709aa15ec2c781e9037241120f9c0d3008a3bc401a849d020e01a41ff84d2833701147788f8101e205f40d98ddd006a034c0cd879b0f321d4c3c1806902ae07cca8d419ba07a377406980451de200d47c081b302fa12742588439020e07a42bd84d107fe109403485cd20761d3c3a996210fe61dd40cd812526a23ce40eb94e8856b0114778845508de0a2e60e8e988337041c5bf849d008a3bc43c292f1033640ac3fb82b11d69066e0d9810716fe0a2c824819b20720adc82182b5207a0ed420f862d0b724e0a15ac1b300de017424c82b485170acc15f902b033640e20f9c50f0ae5066e06c92c6825f04bc82083ad033658548249195095603140838caf0cc240ac0f983d10a7a4f120f9c3ad00960f4c29e85ab05a5068622a845b07a6012c74c419b8836410a0acc0451de2075c0e681d31e723ef47c0817d1cbd03ee0838e25207e01ec8c289b5084603ec823412fa08640ec2bd90411bba38940cd903e825712ac8c289b50a52108c7b6857881f719746fe9048814f51447c0404788324102022d043008e3a640978ddd02b2410402283ff083637bc231903a808b011481f9185025d01160ac9041008a029c6ee80471d3200cc097857b091249d409583ff082640ec82380fb1bb1056602280a71bba011c74c8033025e15ec657859f0b32163c2ce841f1f7a41140dc8f5727ca05fc7c09185266203dc1db8176808f01146ee8caf02b23fac023904118820a2412c902a808f12c40228107014e365c29e812f008e11f40cdc5072309011e023812f075a106c1eb4159808a) (q (ReplayFast.packedGroup 6 0x1e6c0f481ed02f605f4164847b1f0240ac13f828701fa4be44f8822d0a59020614b800f014e41042be80db0372041c040902b019a412404e87790f3646ea04ec0451de203bc021903b003a027405340cd801e00ec74c82a5019709fc8104081801e41043308081209102761e08f7d207902060228ef101de010c81d80a7001e41042be80db0372199c164904703da06f43cd903d0ef20f0200ec043207600748214043800240fc053800f208215f40ac401d87fe003c01d8e99014e41042be80db0372041c21484fd0f36205c06581e8801f029c0dc8001207e011477880d12076010c0079043003a0ffc20f8ddd207a034c03487531f61007600780d12076029c000903f008a3bc400e8e99019a117c60e8759274e04a200ec0d1003a40f4a8d809c803b00740409042813b003c0228ef101a240ec02180a70372000481f81691f621d4c0348ddc810300040838caf26620edc016849f28fa11e445b86ff032e027200ec01d000240fc068903b0742029c0228ef11f02144c2a98789101636b41e3823c803b011477880d12076010c0538001207e02047c080f102fa144c00e8114810305a404081211e72410c2cc857b001e011477880d12076010c000903f014e124c0dc854500e6377402b92fd247205ec3a992f900d214b4a8d84e52661048682180810b3216742bd800f008a3bc4068903b0086000481f80a7092606e40398caf01de3d043b4817b09f240f4998802d076e02769f281768103003c000903f01a240ec1d080451de2010c0538493037201cc08384cf09ae115424f903d00ba05a491c87f12a360f2200ec6650aa5003e6ee809d008a3bc4068903b0086000481f80a7092604ac1ff80690e9e048c81e902f001e410c79c842b02420204823902b003a03b486a412b81a240ec000812b0822546c823849f07f617849d4412b81a20a5c022903b014e076c083812b207a127c9988029018e02040a1412b813a0a5c000903f092640bc2e1839d03165412040c001207e073c3fe80808247107c8214121820e0a7414c829f20724084824807925e9034605381b9008a3bc406881211e7204ac9cf87790f36056c14b809d0245056e05381211e7204ac0228ef101de000481f8493037201cc0b48768825713e41ef412182420ffc0688001207e029c24981b900e632bc6ee805701a604ac7c081cf02b6411c8218419030640f428783a725f205e40c692fd1f6215ec2a3923507da170c30f86df228a133a0c6c077020e0a5c06384a320920aac152965d2071060e20c903d02563e040ed8183000240fc0908ddd01a6015c1ff80d1014e124c0dc807325fa1d9c2bd880526361154267418381fa073c03b8045020e0a5c06384a320920a7c15582a5205640e4810937d063a522c199827f2a39056e20583de8257377406980451de2015c0688001207e029c24981b900e6144c2a9921f0f0202a43cb82970247079c1b682c526fa40aa090c0d102423e0403b8123039e3774000903f014e124c0dc80451de2041c02b803501a601a43a787550fe61fac094879d052e07a4063849f207a0e9c2c285470881048e05380451de23ce46ee803501a601a43a7800f07bd04860538001207e01147788513047903460228ef102f6060c9058e98819705ec0ad93ae814f410c82280cb014e4d5c82280d1020e0482053d04501a2011477881070256377401a80d300d21d443ad80a70942163c268845508ee0a2a053c0451de241146ee803501a601a43a787810eea000481f80cb207a124402e807300763a640538f3901de06d40918803031a074c0ec8f8120720d1c97840a7a08a00ec74c80cb207a01147788ddd006a034c034874f03ae06340d980a6831b01d4000903f09220e9c3f983e900ba01cc0838803052e031c257839c807701147788183007505a60698ddc8257041c09584a101a205a426b412b800240fc065903d09220e9c068903b02d204ac3a881db1f8237720b4d03b000240fc2bd858f208205667128ddc82572014000903f020e04bc82084a109a21154095843a825f20146aa812b8a1e062c2b740d181a20ffc000903f019640f41d3849100ba01cc0228ef1020e109421490411bba411c06d803500d2007427e874f0f0a1fcc3ba83e921aa25cc81c81b7243a4adc810800b03a6075c7c08f3901e205f49788c631daa048a068c3ff000240fc065903d0922017403980451de2041c81d80d1094210ac6ee904701a640bc94c801d21aa1d3c9bc8803052e031c0e981d71f023ce40be834081a3032c068411f85ea1d3a068d03b07fe40f4000903f2082115c0228ef10086124479a40cb83b6000481f81071bea40ec1d080cb2082036c22b80d107fe56bc6ee40d1820e032c09784ab020e032c8208df501a103ee7ae856e81a340ec0228ddd0286103c0eb818b0aed032e255858f253500060228ef1208603447de80011d32060c01d94bd00023a640688fbd008a3bc40c1803b063e40ec0219043033611546ee951b0765000607d846f208203447de80cb208a15f424680db08aa07cc00040cb823e40f40688fbd01f611bc82080db20860114778918502560ffc21189b51f0237742e6850f019615ec7b6856e8257074c095411f808a3bc40688fbd02d23e040d9806f02b2047c07d846f2082115418f903b00f6041c0b98297018e07640f5903882e7) (ReplayFast.packedGroup 6 0x541c39241bf8e5a14dc4c0868f232d06f639688f52af228fa0d9d53b12610686255936a833f1cbcac5419b859624d20cbce6b0a924ff20c6c53d27c9060eb7b92dc82ef292c1764173821e215a0b8c3c7170d05be16b868882d30f1c7fd415b8a0e2ce20acd07f1c11055e86a955482ab093c80341538e0e1a44190412f84de1302095cdfd07c1048e35286a71535048635b854d09ba1bc435294fb118e4fa44498bf123fe06dc06d882f091e0aac7408500823f07944928586822b52e45a989bc820f08ec00040f181e22a8458a8b1d21de43b452b913302120cd404a9265289207f459540f1823e03c435986cf1102222c3dc87cd103e20cc3f48123226e041c08a8a4715a22b648f684dd203e0484480820515ba0cb452391b702fa14f497b851b0d1a10e427d41158d661b3c44587e9213e420c117844525a20452091cabb16ca23e45324121abfe2ab208fc0f1012a1acc3678881103e20cc0908ad101a2047a090c6b30d9e222c3f488810f9a1ee404a909f210633e4084822f01962f2c59e411f95b22b74a0891a681e31acc19880f10a8202540fd81af0d9e0424440909f103e4582078c0f1020e1acc364811f0e5e0cc4367909f2106220411787cd088a045409081230a7a30c4104917725ee527c6b186211ace320494a8c950e4205f4a198d2282471b2435986cf11021f346ff8889109e21fc3e18833103e427c31a953f1b82048c08794e5151229fc46993bf1e864ddcb37823902a605ca091ca7b17622eec3418bb682431cbc1988cf10a7213a422595f90a661a349fa8630823f1b245688ad9288a291c3a486cb1cc2251c1df888915c23f5c4278add277e05f4b37410795ce513484f40fd821e2a22078c70901e22b641b5962d15c103c608380fd023e183c07895ab176258b45dd40f194fe03c4544411f820e0cc435986c90a7a1cd48bb8d630c424b84365887f0f8635dc383811506925744b234115968e043c52f4107866202540fd8809021203f684f860f15a2398456c40f18a9a3d92068c4df0f9d033630786d08197150419a80952c9a1172053d33315c9027631c8a588137023c14840818a7a4eaa034ce1904a6422a025d7431c31011e30192e0808b14ec18940438a7a14fc2e2403b8ac619ac15f8d92806b188400ecc2d194a096466b400fabd237a2000d043001e0ffc6ee801d000240fc20f841b208240ec06b8457074256ba007c035208200ec0078fbd020e4a948214035800240fc01a903b1bba103c9038e250e9e1d442bd87eb025e062c6aa8b8b208900ee01a903b1bba0074000903f093e12ac8209045081e481c7128b870e9e151c9ea4035a08600741d6803b232a58548fd800f1f7a0a1409b801d0956411420c90412092121c2e18f39008600d421e40438386377406b904900ae000481f8073008a3bc48109367054a1d4caa887672da62114402898f0aaa12e421f4035803a12ac8228f390386377406b90490186031402b800f1f7a000481f8073006a1d3c3a9878126d240e41c0877b06c206fc7c04035803a12ac8228f390386377406b80451de200d402b800f1f7a5b4c0219039055612e413f8d5d1d31010e06293628077010c820801d007606f482483ad1bba003c7de8001207e4654255904520860a1409b8f39038651941c182ab25560e0481c40438832007201dc01d008e411c6ee8413170d00760078fbd003a04dc821401d9e7240f4000903f008a3bc46ee8035007600740218584803b0114778801d1e7203bc000903f207a0e9c24883ff26ae012c82283c11e1a1dda025c00f22ce3ef201dc04b1bba007479c903d001e3ef427c9045208600ec1ff916726ad00ee0228ef1006a000481f903d074e124401d904101ae047c034403ba07a003c7de8001207e45e401d850f08ee4c6c74c923b100d012e0228ef11bba00d400e8f3901de000481f903d074e12440078fbd2076546c1bc9045009641048bc850f1e4a4c6a025c001207e481c2f2874e8077003c7de8593020e0faa00ec0451de23ce40778001207e40f4248800f1f7a041c22a801d208200ec81d951b06f2411425082b480871fe43fd91910eae026cb78403b9e7200748208455001e3ef482184252711007622a8001207e003c7de845b08ae3a6481d804b256626c40bd819f1f02007406b8ddc803b06ec0228ef101de40f40078fbd000240fc00e87770ef21e0c7d88157052e144c82281cd12f212bc824829f054a032c815401d8962011477880ef000240fc81e849100ba003c7de8073078241140e68ddd26ae00d4034817102aa1d3a007c107014e06e400790410076036c2be8e99008640ec0408455275e05ec0f4879b01e2003c82080432076020400e8001207e0eb40d04081a74e029c00790410afa036c000903f092606e403980451de20204965802724721d9c98c87970ef248fc0bd817d03da3e049ab800f00763a64021903b020e11ec02590410002029c2a28cad19620eb40668f39013a410c82493b10cc21964061902b22a24e3c13f82891c350336007803b1d32010c81d804b00ea03f497c9397006205bc182831d041e09a48104081808640ec00e80811e7203440788f7d20920a7c066902a81e3003c9ab8753001e410406d80451de25b4c6ee40d1801e00ec74c80432076012c03a80a7208215f406d81b90a8a00040228ef1020e)))) (q (q (ReplayFast.packedGroup 6 0xe9c220880710161de43b7807f24321402067c19708aa18d425d817f0c7e18f431c857b0a9a34d426783ff019e324c2c193091096127c24e88331a4234b434183a7245228ca067c57b099e0ffc0f081dd019e127c24e8d211a5a0e9c0399236819f133c1ff84d52932038c66a8c291892015c5128753019d05fe2a686b70e1215ec9a48bf12362229c4548747109e19b42c1817f04be30a20bfc17b1e2a3f1469e84af0aee074c63f817d02fe31746cb8c42832f0eac1d9854d0776065c88683bd0782228c9e48b2e877b52d45b94197a21a065c1d9935302f602d41dd81970c2a1b0c2dc83bd02a21a0c17f88350c6e20b42fa83dd1d110ef67f48b6a832f0eec1de81970d86008c25e959b0c6e24f20cbc3ab17c6008c5de84bd032d0f061d588330d062f8a1dec3bb0d520ecc0bd83050e1215ec29c844b077a3e0c34c869b0d264f7c7e291651bd50ef622585390d5216e400386c327021a746f584d714ba50c21ddc3b307560eec384857b17e616e41de83c10a72112ca7893810c6e1a3c34a869d1bd612c4acd43c1877615341e043bd87660eac1dd8bf302f615341de83c18782228c9e48b3087830eec419868317c90ef69a980b487570ecc1dd85c30c72598c14d88a31152008c3e6881f1066213c34183ab177e0c145db817b0e1215ec29c844b1f061a64349850b27be236407d94231f8a3ed425791e916b63f6c5b243b3877a0f041d983c91fd22eaa1e4c3050a9a1adc1e48aef239d0f2645587e928d62d821e0c0230a9a12f42bf884b0f72584456543bd975a0eee2a686f10e2e3d921d9c3ff0c72598c45187cd103e22a44278b9f0757153426e83e509da21dc2c043a5897618d4352942922a21d1c90443a3866a57ba1cfc2d72546539a1cec6c32d1d0e6635184bb2ce219d4a3841878596572a03fc07f03c2061a1c6c6a71452461c37c82c3045e1f54b82828c854b1bc443987c7054a52ba14dc4bd28710046008829a87075364a734379800e369a04dc33501350dae02d849686bb36d4ab4434f878e4eea164c0c305910d1e07c8d8e86830cd4a65432183a25422003c649000d0c7e1c69536862b25bc1cd43138d26520a17cc33327290bd6379904a85df1bc43a642dd8b7e0fc2164c0c522910b1e2dc91068433043c26f8151152a08647bf42c58e620afe2848b390b510ad61808509172107ae18081ea8557115426784bb21b50a7616f8f4680472c2c4378b99053a2d7c56482d700462e1415f82ab16860ad45388d6711e63dfc6b88151296a2e3215ac2b517360b14b0e8b92858b0ad42a2886f1dea2e62155cb85056a15144378b9915920b5c01182aa857f2e1415a854510de2e6456482d71736008c1a48b4305570aac4798a71057e3bd45c942bfac3a2e6a155c29d16be0cac15a886f173235c415594b528ee2e4a15acac917361ae415a8a71170a23e43db913527922194386960116850ad615a8b93053a2d7c4378b99057e0cdc180876c857f2e1415a8b930a7e0a745af820306662b245cd886511461ee44199231168657f4ac781a9171a053ca3c42b595923e145cd82b516864f2445187b90f9a523cae08109045e3b740658d70856b15ec14e8b5f10de2e6439986a9228a35c45be8f850046495214ec29d17262c2c5cd961d2d810a764378b9917362c2c1a1829d00463e1419691d9055702046b8429d96860a745c98b8717360b2c6fc429d96860eac58582ab053a2e6c19f8d9b0d8626ac5cb42ab973635c415a8a7105562e5c2dc899d171a05440e68b86856b35c45cd89e117260b2cb6088fd28ed0aae5cd833f13550a9616b8b712ac10a7631089e114e2008c56482d911e62e1214cc73d217d0a2e0a8886128150a2640f883301a10a1632390650cfa09c49b0423da4024e7211cc32d15e1086e181810683e7112ca788db72db107b68d980e31df907ae39994b283d31bcc37c87d50cf65bf4a05855704363dca0e6c3492cfd06fe26e8fec837b3c143728f1c832737dc3728e068177043c5dd403b8c72180cb0c401f8ac61cb4089801f037a142405d401f837a5c7c05d85630a0e007c5098ac70cfd007e0de8193003e00ec34a898128a2549201dc1bd0a6e064c00f85630e5a1c9401d83612ac604b4a924193837a5c7c0df84a3039a06fc0c981bd2e3e19fc6d085370ac63bdc05d872d0a0e511c6c78a1301d2247c313828e839b06fc0c981bd2e3e19fc6d0853729be1cb495e80ed25fd06fe2b1801f11621cb433587270d2a06fa0c9c1cd0d2a1a2c4c081930e5a3fda0f3cc2d039f348c2028d10839b158c3968725003e07340e881671ba9073639685630e4a007c95c93370a6e158c298866b037a5c7c251844b0e5a511a0ded4df0ac61cb40de8d930e4e1a544c081c7040e54ea0dec1bd003e073406f92ff266d0736a6f85630e5a14dc0e68319057e2e5438d84ad0b4a373c28495271ee9073600f866b0d2a1a4c0dfc981289e18b20dec01f29be06f4955897e837b03942b1872d0a6e364c3938695056614b425494df0ac6331418c928b1301007e2b1834f0e5a14dc0df801f039a14b422785370ac61cb41a781bf003e073429694df06621c1c3458725007619ac5c78a2d0c4e0b44b8f80e30521007e2b185d729be36ec0df8161037a0d64198872d069e073c18a8a3f027e007a0e7c5371c4245220e6c69509ce) (q (ReplayFast.packedGroup 6 0x58c13b88590256115c1639252820701ac274872b1832063c0c8808f012a0ed4081872b11760b7422883af02f213f491543b589d21cac60c88bb031e064419a8443005e00b42df8451076a44e40bc84eb0c4e1404828861b11e1140693984fd8dbe0512275d2792395110e03584e90e56306404780950207040c8e5844304da4aac229444381120254221958502c2113c91691568207063c0cc808f066a1aa413a827f0c5200c489e81030d3e1b4c36186d7049639d2274c1990d52452a273cea11dae174c764417182e228bc268c509013912feac9827720490626b538691279d05c6037807300da062450c8171142227ac9dc8835107620843ca892b27c223dc25f810923da280225fc189143205c40fd807300de28444f593b9106e2044036944908d22752233d64b08cd0aaea038dfe82e3282404e850b06021ccc354806b00de01cc03684b510761e543ea89211bfe25ec5ce856f0556276c90993e102e2451447142ab80d60c0439984b510761f546ff897b173a0cac419884b00de0aac4f7943f2cfd0aae2a383010e66027428584b510761f546ff897b0f2a20d4410806f00da4f8435484bf11aa451415589ae897f5954477914513a112d60378073277244a44ed418980de01b40c48a2f0d521ccc04e84b5097e2b8428589f913722eecadd95b10a7223a44e593e1238a595225fc4b5013a1ccc35484bf2b7656c429c84d111f6236c28588e3069e2352268c53b11bd12feadd8539097e279404e806f00da043c9f0878f104213c48f6850b02e305c44e344bf813a24bc489890f0a16245c1a7890a896b1ccc35484b513061bc425f896b120601bc0368f7b2b62232a25fc635296a259a25ac7330d5212d4ad8892100de01b46ff87d10fa620443c993e111d24f1c25f44b5977624846ff87d110224f1ca5a89c485b701cc03693351d3d062625a8a2f0d820624a5a88ff121e0b6c268890285b701bc039806d00e20b6c18787d1102211a2268c30118f512fea5a88da8313027436086a90e5e56c40c494b511b6237c180850b11c631ec46a84dd11961bd444d418980de01b42688189097e1e3a268c6a7013a1b04397810f0602142ca5a8c7b2a2a26cc4e2896b0c0247aa25fc821236a539c174868709da250225ac06f00da287c57084b511d22eec08793e1296e27e225ac6a90a05125e2b787a321cd124e379954889134a5c13880890ada4d3223fc277065e21645e58c9d29960b0c070808f05c21d140d983372d5111eeac28479866a14ec94b907b04d90d2e29c9198868b2b645688345159502e61a58ae0816f01e403d80b70172182a239c457046511c6074924488b74a3c14a4457805e110a226c6f90d9a1f0459695c12665110e2e08275084911065988bed17ca2fdcb1c8b56887f00c44ee9002887b01ec8f144258c5a528c318415582aa012a20cc24f20250fd60f882ac87e3315438343ed96422cdc5ed43eb9ca64e4204ec30101390f9e10e959087af0f5c9a043e5849203142db43df938236e414643b98d521b041dc43d789564d1c30a889687a74614998847e879702c494843c98de647e21e0c05b14750ef61258eaf24e257521d9c5b90bc2455431543938b2a47ec72641eba1723d64982409d813a07ac550409da2d207ac599873322d61bac34986970d2a1aa48af83310e6607ac04e8b1d07fe1a9c37583b3013a18e4399916b0c021bac3558392876718e431a8b0f18622c541f28b2a87271bc4759885112a90b16198839304fa55920f5c1eb013903d61fc83fb005e510a04ed359165e03d404e9359213a3fca15fcbd9166a53545e140f581ea4d6456940f5a6b22b6c04e935922d21ccc5518ae901ea2b842a691ed286e207c19b834910962abc2c0832b277903d6399820901ea0afc8b49359124e1ccc37586930d2e14dc3d094ab0ed60ac48fa91ae81eb082439985a90e0a4d2a04ec09d26b22b8c04e935922d20b1407a83ba858b0ecc35382c5013a1ccc37586ab26b21bc41de83c117762e842a680f514fa12ec31a805d23a62d248ff81db22310f0608783bd0de20ecc35382c5013a4d6407a80bb14f212ec31a9708877b04248b143b3813a1ccc9ac80f5076602ec29e8209057d0ece8b49359013a03d41dd857b07650eee549810f178502ee05d8a8a87670b1439986eb0d261a549ac91690a9a4bccb2242c5813a4d645d99359013a2b6c08780f515010a6e9388db90725027604e81eb8e6645ac9ac823b000239741258247003200ac887409d83d62a841d980f5162a043c528809d0536295204ec1eb01ea2a8458a810f14a213749ac809d02120824a7c811d058a14dc92d855514a50ece5509359162e043c07a8a5883d745a45528a5b01eb0ccc0f581fb01e90a6e2a68639053649ec25d83e487572a840878a56874f25fc62b434ba4b22d42126c2cb14c907862f093412b850776159954c82ff48849119732819f2874708407f85ae59e41a19597049a585a02ec54d0de2065c496819708aa18d425d817f0c7e18f42bd8709019e15bc78a850f00fe07840ee805d0aa215dc67f81d303ae0d2463f844d18d9017625384ab1a4e345c039805d107d01fe384857b019e15bc287819708aa3c543398635097605fc31f863d0d6e15342c18c8d1096213442492e50f1a203c4169135094e12ac9e391cf2792349c68b834b00ba) (ReplayFast.packedGroup 6 0x5e69e1879510a650ec2a2971c823300440b8806f00da05e44674099802205c408c81ad119e0264102895f00ba264204cc1ad02e20464378898b278e18d44088098838f4f6c6ff41ad80de01c408c819127861e2c921940b226a1e44408807300da11a44e882051fea24ca0c8c01111dd046651786a9002205c4037806d0232233c4cc87310a6e4f944af8179920e37fc3e9879302bb4f844c64119945e046419681031431046608c897a828f4f845dd411980de01c4a0587cd1e4d0416008817100de01c4465940b119d040e29b93aa81330f6c4834011945e05c44f0801080bf0d0c03780730a324984b8d40118d5201cc03680710132040c008824300be3a9c5c181192876570cb7a8321020a567208cc09900da01cc02f810304863be4767405f8486004408180990d5201b402f80c5018658f425484a506ce04640a3817928be30ac314869f0d860c6c513824b06be139a02fc2430022040c04c86a900be27ec08c815d0d8224a4a1d83212a9d057619a89fb02ba01b4038901d1d4606b4a909279032106b6038806d13f605e473b8ea922aa3a9427c81e8832344e401680f724ee5124229415d85660a4208cc2430022570c1b1806d013201c475582432b863aa4008810304f23a8a02fc2430022040c04c806d0c4e570c02f86c306c6289c4da824b028e139c0bc811880bf090c00881030c4e570c354805f27d6051ca2f8c2b2869051e12195c30022040c04c806f00da3a3474782791d09017e12180110c4e570c04c833500de01b402f854116f605747468e8f035a3a143858109028d057619a89f72b0a026403581c702ba2024018804d090904661af831a80bf090cae180110206026403691552aba114c01682db02f25bd418d81e906be312473d8ec91d8213dc02f81191331017e0398191109215fc11189d7142a118402f435f83d201b413c8ecd09f239fa18dc06d1d7e3af473c84f913f228142a489f285b7090cae1801102060264037806d1d1a3a3c13c83631d0909e638581e91446151c50a424382060264037806d00e2090c0e981d917063a0c3138e1f0add090e081801101324eb48c186a9170644e4a2f8d5f00561a7c2b8806d00e6031425784ab0b720b6c513401181320044037806d00e2057ca174011813201bc0368071285e090c8f08011063a5a5ca9040119e9a090c00882792a420b1e15989bc8023058c04c8243066a1aa48a282c71d3649bc875804f00210b1e035816309820b1c2a0846b08e24bfa163c06b00aa53da121c10301321aa41af82430d8258f4aa78277076a0c6c4fd4243858e026422182432d2e4bfa221c09902060d7c1dacbcb137a188caec435f813201b4039807104ee3a9a16dd39b048a3a7a163c10301322f2c15cc4571f35040e0228102828f260c155892e8207040c04c814702c2059419a806b00e601b4038844b1dfa25a4a7b8ea7057229ac076827509820a5485c9248828f112c5c14103866a1aa4081872b2b0d040e29d8099066a01bc03680710886286408181ab1d062dec74284fd170601bc03684bb089e4c247454119934a288a081c1471f8a02cc0588165013201ac16396c708a214ec19a86a903f20464136845b04ea56148ab810305250b1e19a80990a7601ac039806d00e214ac7538275190e04640fc41e99322281419f8970828f02640b086a90a76452c0358147003207a434c852b17be18ac9168a270efa01b403982c705b507a603580990a76051c00d8161066a04640f4835f0c5a18ac138844f03f10d7e19a806d00e216e4513835f05260a44ab98ea51d5652942e98e9686bf16e451386a90a76452c19a807300da09c431481f90a5a3b4c2558ec30b8e3b44163c6e11d6d07a6039806d00e248b40f48ea70c4a587a0f4c44f0c4e455c148414782ca058419a82c7028e00c422d82752b0a5bdc9169354828f05941638161005e56a4a1241038d86319a04cc3350d5202643959587020601bc039897b141224846ff87d3107202969dc89e48147501413b82e1064a0d7c0d940a19bfe24ba04cc0950132028405180a500de01cc03883b5028e040c11189991396281c5a88635281607a43e9867327ad088e037807300da01c40c8880d08d2088c4c541479446051c4eb4103866a040c044808f143201ac0378071280a229413b869b05c222ec8878f8b064a4ab44b98f710afa3e321dac103012a14ec1da84e9012a01bc0388045088613ac2808f8b1f320a0c13f82b72e224a5a280c06f00e212ec4eb896728161f544558e65138d13ae04a84eb097613f64eb833f12cd13ae19a86a900de01cc0388fa71f1609fc31395871f223ebc32f8f970dc23eb2274c8bb1b565bea221c06f00e2262c4af86351f1e241a1dac103011e02544e58635008a288c378899900de01c45a8940b0faa22ac1da885d0a8a4f244a743b580de01c413a8c770df1040e274872b02060ed40b081650112023c163862b0c6209d4005826c8447259c4e491c1281506460378071248606444c98a15281625d20c8d243237a01bc03980710a32146c9f78982831f0b1c27d414780de01cc0368a15140a11a49e692828207040c274872b1832063c0c8808f0d520ed4295826d04461b5c36a9451028d0ed650c84e90e56267c51a806f12a62794b578a08820713a4395806b075e040c50c43af8112023c04a804502be))) (q (ReplayFast.packedGroup 6 0x2c9c35994cd0d96042444087cd006e032c5db95ab1509055e0ab925684870d5c3d980728447141c2eb407386ae01cc33e8298837f2f9c0df8be48417032c3e58cec838f0cb481441bf95ba062c0e381be83d32f8cb488bdc838f1cac285839d1c6a1804a9886a70d520b2c5db8a0b17c62c9c11d8edf0d7a2d341968707038e14fc8a28bdd174e12ec736823b0596082c6558cbb0c6e29b20e3c32d20522a1419b810f073d06fe0c581ad96d60646285809c82af2c6ca54413d827a094c12f906e827b568485640ef818204b2004c00922ea00963088022801354543498697013a1ccc8d58331001204dc1cd839505a20b3c0ea950d158a00948fa4009a2ea5104a8a86930d2e545c39991ab066203bc1cd839505a20b3c00488c123e900268d592c9235e492c52e800881df00447a98059288245d404e95170e660cc40fa813d1e0e385c077829b000206445798381217653141539393038228fc3bc84872472035c86e929f1f72055a0c8c09d1ea604f478380ef1c2e07d4a2091752a2a545c8d58497296a157c267819101ae43720c8c0111ea6545c3998331053606440008381147e42ec8388487054e0704913419186621ccca8b829b15e5062615b807913a63cc20bcc6c50d822fcc3498303020e05c64e0897d0c59057608782f723da2be484c8826828f1a5c9e741198d160d2c01b822f0d821b1435586971b824f3c08a88ad29c6524a08ac6a3260e113437a8aac820b043c0df410384ee11141d18542814b1284ae240a186ae1c9c076819e81332fdc00f8bec8103461cae994c710d2096c336407386ae0ccc39789ed04ee37b44de8089064a074ca9d407184ee16e409584bf2d5101be08480ca80db16e41fb406b8d4a1be2008c06b002201b4440860f225a498c4ae406b802201b44409339144e19f40368881002201ac896893280d701b444087c5002201ac038806f0d665cfc76a82550d9501be0368881002201bc04c86ca80df183c008403d888a00f2036c9e5014220cc0378073277201b450482050f9a0202036c07300de20cc9dc87cd0f1a01ac1b6806d1392243c6ff93e112ce011446d40a180e601bc41989e5277211543e680a5045e0282052c06b06da00442e28a09008a0202050c7b9124257044a9406b802201ac36780110d6602663588944810324846ff897a80d722043e6899f01021cbc198806b124237fc4bd835713da09dc81492bf0332054a040c881002221fc89a880f0f9a01ac039806d12a628d435980a112f609dc04c8081066e35340c48095143211a44e840818e1e420404040a180de01c4188409991de22043c6806f00da24849f089e4810318dc8528a2680bf1f2c93e401180be0264008817100de01cc03680811236241c45f8ae11226137c0f18de08103064402f809902e202044ef8bbb131a12d441893c2810301bc03693e127e61e3c4a491b511f1017e037807300be1e3c3c591b5237a029404c801111ca246c4ef810f29ce252202fc099002201bc036808100be239448d93e113bd0206008817100de01b4467815d120d017e00888ef00de01cc05289e510761f548de86f300be28bc354806f00da01c435293e111fe44ac481832d209a53cc487405f81320044037807300da017c50a88fb13de4ee441d87950359017e02f8081014202645dd8a0700de01cc03693b910761e549f08ae08103028404c817100de01cc03680811326040c9dc883b0f2a4f84483410382e22632040c0a1013237c408a810513b60454082806f00e601c435293b909be20ec8de828b0f2a040ca798080822b28bc398809900de01b44ef81150a7a272431a8f7b1235045604c8a2f0d524f944ba891b021e0aaa082c06f00e6147441c88a90aaa1384038828b1d0e59fc17f83370c6e26f44994081945e01bc0368081020a4f844874105945e02044e24103865a25c2050c0a11072040a050c0990022028447241038022231402f88e902e2233c04c8a2f0fa622a4082939d065a09dc31b80810229028603780730a3a238a02fc099002205c405088cf11f6239402f88c4814305c404c806f00e601b40508a15135a078c6f084e11409028604c806f00e602849e1878b237a146448d89df021e4aec4a440a1813205c4037807300da241c4c9851910761e540ae40998132028449780a1145e00440b8801f117e241c57093c303c61e4c3f393dd02f102860b8806f00da04640e380a1131a4f840879074814304640a38a2f02061cac0e380a10d5205c403780732786078c3c78793236a1f9cae088f906ea0dcc11782c3066e50ec4b5832d27ca0a54290851f0b1a3dda0a3c103003e071c08c806f00da07a43df8793028d07a600f88f91775040e0e38119013205c44d681e90206288a0f4d3c30f1e46d447c89ee838f02640e38171135a04640818a2327861e3c4f78821021e47b45024103814202644c1832d020628ba0e3c01f129e04640b8893912824f0c087878f104247b44a2411980222314008809911f6007c4748a2f0e56028446586a900e601b446f93e50a72236c47181190a162354b2a83c7096e119a08cc171145e0a140388a27077a08ec13b90268143064408c806f00da028400f8ae1038e2eea050c09900de01b44f780a10fa61e4c0d6d3e1125d028604c80a08233026408c8a2f00de01c49e1878b248637fc1868337125e) (q (ReplayFast.packedGroup 6 0x18b20a3c08d15a22c545b286ab0d9e427c44087cd028e05e45a34147a03e0ce41668a7a80831b143558147011a07fc5dd8b650d9e220443f88890f7220cc3e1884f04462c545de8bb129ce570402081f103d62edc2a3966f25060f242708d6b03921744b9f41f1828e1b040ff86ab04461b145de8ad50d9e22043dc8b152b8208bc2e2817b173e220c5dd86031dce07c45db422395a207fe0a3808d0d8a1aac38482230d9e221c4448747109e07fc9998ae115c62b6456586692b9637cc48283450c6e0b0c2a2854703b646dc23d804683ff051c35586c10d8a1b3c44087b91106088c56a82630c6a574c1558beb16562d4430188f91dce08dc48681fe8557051c11182630c6a1aac24981472b561aac36788810446098c31a95d305562f245a5890d14fd0aae0a395ab0d561b3c440822304c618d4ae9881f0e12595402382ab03e22bd44868a5685571b146c5890d231d07c6444884f1be61514443874711021ee4ae595c103e208da131c08d0d561b14367888b0fd221fc44087b9161e2eac5d489cd17462d8447c84a529ce1d2411b810d04c62e9c48692d11689098e1e485470f92119a11bc5c52ade295a111c14703d61b0456a86c50d561b3c44180f11fbe2f8c30181ff828e1b043558709008e0ffc28691591a9107ae34986952b7a1c649ef41478d82051c57241798d261a5c3f293ce828f1b0456a8bbf03d61b04598817906ae051a0f5c6c10d8a2fcc5ea8bed02ba2d5c54781eb175a1bd43848607125a507427f94972ce215148c3804703e30b0c117929683d71b045ab8b310d1615048cc964916e9067e1e8811985560f52075c64d10525304a4440a181864282046c11901d607c4046872f06b639448a681d30d161c92046c72f023203ac1ad83f5014202346d5803704fa42e47ac90b92a7e55cc1889598833b06acaa081ae82271cbca9d90a125dd03ae08c8333011a1cbc075811306b20674345869323421c6c8a6862b298636c45bf849d147e006c0448f3d233d0676089835706b203ac08c808d0592067422b94c503f628fc0638037033e3e6c04482f8833b0ccc2a0896503fe098a075c0eb02270464046872f033a044c1568965147e1934414872306261c9a0cec1fb023103ae08c81fb023206740478095022603ac046819f08ae088a0cec11906ae02340ce854103d6069415c8036844720a401841eb823202341ab819d0a825bd40cfc765006d0676199819d1a81044e19994c281d7046451f8a39011203aa050c1190666023439794db0406044c0508dbb0ace28fc0cf8d0f072d028608c81130bae080ca6d808d0e5e163c050827903d61c941648a7283d704642eb83330d163102089c2030a7e536c39780af01860d6c1fa88670446044c3458236823311e42e2822f0e5e023408c81eb26221c241ff80470de61b243518b1f1b82113445692e1065107ae08c808d22ee141c2e290b91eb2370c7c3831103d511e6046870902320ffc234c0470de6450c23441198e5e0cc4a3a8479011a503c08c8b1f08d112fe0788f6a88f3023408c86c91afa11e225bc4a30fb511e62e2822f281e12bc7b54113947e0b440894119980a361a089c56914e5023608981192286023405fc5c5045e1a8c36784af11024c1c76e8aac811b046405f9143066215b42b5872f0a7211e4a6291a1147e1b3c44087b9096a08bc1468295011a28e46b644b5a4ae420c57a4479a2862ab437a846981e2537218dc31b147d044e29d8333017e15b42b5811304c71cbca6291a12a7628e439140b988721e1c0d581a900fa0424a4780b908d22b2a089c0bf0e5e07fc16882ad0e3e14ec00f95b10d1a18ac3c3923c817f02fc089826303fe02bca858333147e022422d847884c7044ca85872f147229cc3938695293a54ea089c44f04c63e2205fc72f023212dc392835b017e17141178113096912de39781130d2a4f7c2e28119045e12d658f8115822a12be4569083065318d4587411986560d5c19481192c4615b42b5872f147e57b481444a58222427a15fc2bf15d10eee1a182d70fd21f043a5837116e2570215fc3bb057d0f0619789fc837f1cac0df413da3921a1c73e400f827a003a029cfb300a5004600883c0892f004499341218022048223fc01125f911c600889a288d7004498c4467802216ca013c011004d111600893688887004477043db80224852054c01101510ed60088802873312bc38f855086cf159cadb40818c6a1a9c25d808086bf36d41ef4321a14a2fca18dd4a706810c4630c81910c350c3618e951c85b72fdc5478bed1cae2d5a15bcdfd0256486c85242ab8dca21c214dc6c11c4e15a42d386e51b350a2e5f3804707fe0a2c36082431b350a660768a6c851702f45f3424397fa186a0dfc6c12731055e5db8a85021e51ca023cbe7037e055c56e818b0486011a13cc0b10166278a121cb1b16d6090c37b940f0cfa2c9c5f1860325c2338c117844508fe1712121c27904862e9c31a8d591791090e5a68b6b176e2f2449f8243150909e6505872d065a09e4826853d0d221a2c2658dce84f32e9c31a8bfd164e2f8c3018e70808f055c56e8b6b17ba09e40238ba70c6a19f45938be30c060e644fa92e0808f09e4222867d164e08bc0238be284f3503c5a68bb72b562a141218ba70c6a58345934243ac922c9a0abcadd04862d343078157045e) (ReplayFast.packedGroup 6 0x2efc111822d184234a4622845f02e62262116c6a909762fb2111c6a91759083644c8def08c605ca105cc2d1a7234bc9fd8c4a8317030c05980c50d1a03b40c541ff8d1a4c0a0fcc68d0d161a44347844f1f4107c69708ae683db1aa418187030d1a5bdc96e8dc918b2093c00041cb81ca08320e4c68d2ded06ce31c8b3283172dfc315417984e25bdc148416f8a76025422383cd0905058677a854500fd051e084820a822b1f844ac4103abae454207ad23f04d102f693681db01730cfc36c40a18d4e0a9203dcb1500f6002c5df8ad1008202845b282cb0172062cb488bbd014e3b7c19b8b4713c23bec6c940b980f6002c5df80410142366c1ff8242814301ec00580bd177d01ee0058bbf0e561aa4568807b16ca02840c5850b073a2ef458a82cb1dbe2d1c196827727ca029c19b943b140640a4192851f228a040c85c895a814f1af492e91db238d02865dd84bd07fe02845d88b47014e1bcc5db820504ee19f4267863307522ef2053c3ff01422d1c0058bbf00f60cb45dd84bd00162efc5b2872b0d5250ac0208611059629d466d8707173e150453d40a19776062c25e800b177e1caca1580410dea01ec5b28611059629d466d8b9f125229ea03dc6c1060231ec05087330322245430086c117761aa4a15818b15a229d403d8b9f229a29ea050c6f5168d01ee3998191122a1804360830118f62eec353818b097a29d45a38bb1173e52d4a4d400b80f6002c050808d014e2eec5b28a7b177a182435782cb23b9029e04680a70d92002c03d83032b56295c5468a6518a2041c1de8a5e814f0284046800b00f646dc55d955315c501ee046800b0c8e16e403d818b0cfa18b47c38267087205bc30686d111021ee43e6883317a2523c11782e50b8a33c40ab80a726760c3c19b81511ae615149bf8a7a814f50f4525407b801601ec8a1867d017d028e35180f110a101ee1ff870919e211a203cc07900f618c2048c2df259d002e005808f865e05ec04686c904ee19f404592ff0526529430c860f060641e475d80010542085499e8e1681170cbc03a8089011e028c0b1815f0365002e19a914301ea022cb5b853b20da002c050808d00821b3c44087b90122114405c9065028e04541178293014e022404788bb2a760f64018949d136a08b47569598828f5adc394862d221e1a6404d949d28d102e6b5b853b0c4e09c413a87291cb20d840e881cb1b45024629d906d011a14c4b6381610d323754315863102f254ea045c00b014203d429d854522861b3c44088890f72203c42780910b02076c19a80b901161c4c07a853b25d6028407a853b001602348a186cf11021ee4444884f0a8a02442c081db028e099c0b794d1291d022e02080a1001602348a186cf11021ee40488147266e022c391817984ce05bc25a948f045e04244704147814203d48a186cf00162204048856b0ada14ec0a3808b2a7601eca7f96ec828f01e413880c681232b845a8955f2ba5022e05080f522861b3c444884f1102203c3dc8545001614ec2c081db066a02e4317400b811a028407a8041089633c4b208b1f0d9e222442781470a8a15ac045800b0c5618bc34c869b0d1a01e44358091079e135c6bc400b8ad615b432780c7001601dc733408b88961b2404581ed1af20efc25884c90afe35f45dd8d75179d051e225853b008241b49ef90f9158e13943278dd52a761bfc04581ed1af2285c264924881eb1a8ca0781c90c0203d4448889329ba46f441286b3163e2c5459380d1119103d604680f516ca2c040bc94f481eb0724300833501ea051c440912d0d9e2a845968b152a56232400381090a8205ae04a81f8828f0724300808d028e1f8c441912d165a2c5459382891191051e0b581468393503c0468f6b0da2220444587e9028e05e40b5c16b164e18d41448b0e82f32dac144955882d71f343dc833502d633e41448adc82d712bc11790632925051e3dc8b65162a2b4431a8cf9173d03d632780f5018a561413894b91d36516c22e40f58c9e02841bf958504e211741198765009a05aa053c335051a122414a40a1811a01040508335296203d4396853f22962ff436480a70c2e371a07ac08d17fa1b246be80a78a7e1cb400f81fd1b9e3d84062864f04e252e2050c08d0d922ff49748dc1163e007c36486a30d96220c0508add1dce029c56540a1803e2c7c16b92e102ae08bc37985c501e21b32020c68b0d822b54020801f0e5a028407a8147011a05e40f588ad155622444289243110244cc54e8ab715522b5c506416f95762a844688aac828f1b040508ae481eb028407a86c115c903d602080a1003e1b1436086ab014f2b5405380f10d962b744418fde8143010407a80a1003e1aac0bc940f01e2552207ac0a100821cb4355868b02f207ac2e2822f29c22f42050c1f10d821b145f981470142062c8ac8d7d07c60724a1083d12202344ca3f80f5222641742e7816e8393028436081470d8a2fcc0c591591afa07c4020853d1db6599c345904d07c6540c0878f19027e434a050c6c11662051c020801f0e120ffc02386c10e5a1a4c34581ff0a7a53bc82685071ab645b405081c883ff0b5c379941d11e607ac54741f18d822f520b7cb3102de2f520a3c6c1028e2efa0f5c53f2295051e020872d0d561a2c0a386cf11021ee458a8ad12b8208bc021914b0b890726a9d80c704e2))))) (q (q (q (ReplayFast.packedGroup 6 0xc37d8395004e170c0669375090e0fcc9a586a92b7232146098cdd19ce338406d902e819b1c0c37d83950d1a1a2c0a58423228e0e646428c1319ce3384632934f19dd014e01c870300061bec0088395004e1a3434586a901d210ac7ee92f5029500460e4800300721c0437d80110a0e45dc2d495351dde075c0a284571f3635ba008c00306f6009c01c8011084210742f08423184a34346988d0300ae035c903875300a5004601380cd0362030c057800306f6170c01c83ff01d6004426a842b08aa30946868c911a3a37bc069902f188e124445d8d2a80230ffc38186fb085e441409c8011191e308465c8d0118be03ec63740118022301c6448c8b01ae018a008cd8d0022306c62d8c6b196a33f407dc2f309b5004606d848b01f60044659902f181503ee60a902f19f5004624580db054e0044221874f0ff611b41f4956d182d03ae1ff86a92b72109c6128c911a6232f46818d1d00ae035c153848b08860ed43fd874f1c9503867d08ef91a850336346868b019a17fc0018649147d033600183f3147d01b638086fb0a0e056c2d4400380060abc38192dd18b1014e6488d311a9606dc22240038006009c02986a906063724000824f1935014e354827d20ca1862001c02700a64df401c83ff05a64b7406491931f8a01b413e8dc90eca1aa40668003060633ba066c6a90606339a001c6a900063d7c2be95b918664c546444003891a2b845dd8003186637bc232820c8007015c0dc800308fe226461b82a11871000e0bd810f1b1e313c629800306d61d3a036c05305a6464c7e292dd26fa00e41ff81ed190630246518c9f186a15f46f7889915c22eec231846502e5014e159868b0d1a49e401c80270d5218648a383031b3100e601c81c924ed00e61c58c1303f60e041c583ff0e021a4438186fb0072326c1438765058a363c61e86c707e222640c08c78807308241c580270d5233acadc8423085633746708ce70916035c127902f12c20002013c02700720384168868d0d161c0c3548dc718b217ec6e04039819a1a34b7b80530072009c34586910e061bec354868f1b8237ec7f185fb147e47d462c9267138249ac0fa8631003200bc6eb80eb00da041404b91af03a63b94882843281d71aa4a228bbf176a114c075845d045a043c07d41059d2a4f7c9e540eb8e023be4a80917e819b014c01c802707fe1c04346868b0df6033406181ff0316353c0fc917f1df2044c07540cd9a461a34b7b868b0d2228fc06691f5020a170c2fd89c124d63324107815302ba341c151830704d632043d881d328a248d46a7935d18e905761bd8cf282a71aa45ab41058d522fcc12491571986174c6a840cd83620db434586fb0e1228e47f187251a0e09240e981d70445014e3468104807300e4013868d00a60334082d6f705a5033628387010d1a1c0c37d917f22ee082418a84c5288e00dc18f8565217209f4212405380a6183c0be8dc680a7014c1df800b16461b3c44087b90d1a1a2c348868f019a10c425891ad0a8a3be47d0849d020a2b64ad58a7f0b7a3a5418d81ed17a104160058b230d9e220440f91ed0212002c59186cf11161fa4444884f11021f34380868d0d161a44381868f096246b42c385451df215340ed8fa10a5e513459981af02ce0a1c2378b5920c600dc5bb405380162c8c3678881103e014c066800b16461b3c440881f0f9a1a44381868f0e92234c2788ad917ae2c745e48109021e29fc2de8a2127f249a45a540cd80162c8c367887f226a1a445d88bc1162a519c3888337279e2d1a01cc00b004e02c405780b301d2464c21883bf16461b3c440881f0072014c0668bb117822c3430486372bba2ef2066c74909e22b64084810f158629fa029cbbb234e2f3a01cc2d11b8d009e34696f7007249e4955888d018e009c029822f019a22043dc86a900161a446e3823917a25112029c00b01ca038416e83fd23263f1493c87010d161c0c14980530b8a120462c953c80a71c0c149827517961c040ce805304d9009e34696f7007249e495580c7232622341ff80e101ca1a34105815d136a08bc3b2827d0c5a41947488fc5020a32546168c4b1a7233246618d4f00ae289415080270e9d041607081530de22fe45fd81051131054e354944501ca49e434696f705861c0438186fb0d421a3c5ba823716ae054c19b915106e250743f093810f7240b4a6882ec846f1aa47748bf682bb1c0c1498dc70c4e057467b865d19cd082e38086a904161204a0e415d8d520c0a01cc68d2dee1c0434586910e061bec3548039232645fc8bb82090a0e373c446849f288e3bbc16e91f50a8a02940eb84252a7209fc13e89c1021206ac2e28bb52bc603ee354944516ae08b454a8be480731aa401c8dc101f62efc11b83dd0d522f5434696f70d22361c59883ed17ee15344cb882f05a247d4454871116ad00e607d836d07fe1a443548bd5177e2b946a3841b19e630b4688837b071600e468393cf192a06dc0ae9124846f1aa45f640fb81f6183c0bec00b0d2233cc1bd8d07279e474207dc36d07fe03ec3078cf306f60e2c6838c95036e351c20d8c2d1a66344207dc60f00161c0438186fb0d1e33cc1c58c951a8e107c09f8fa318c212ac07d856f0a5205f464041058d522f6c5758105178908b63548a8e844731d46408cc3250a0a9c855420b8e021204354820b288a) (q (ReplayFast.packedGroup 6 0x2b745f2808d17ce1ab436788810f7201b4ab7917a81972b745f2808d17ce183c5f2806d24c647c4b618881021208bc3e680cb0f4a574a06dc6370c720c8206bc1471c81034e25c802280db034c06d806d164d01f61a187b70f7244d43f094131d0d01b6036807d15ba035c050407d851601f2036c06d01a62db403e828b00da2bf455c82d714c6035c37888f316c9035e069807d01ae1cc45f240fb8f725cd206bc07d01ae03843d240eb84760ec206bc06d16d6034c0758b4f01a62b7c54380d724b21efc5e6882523da2ee2075c07d0af601b456e8a85164e2d3419c8bc90d7e03ac0f48be30d862ff45f39035289624f2075cb270672029c56e40cd80460b2ca2c407d97ba01b45b5807d150a2c9c0f18add019a1ee447c8bb6819b1f844258373066e0d0c5f38047287612f4a88407d950a033454f807d16510336066806d150a2db456f8be1059648345dc40e18006063206ec04118f501b603680d301b72b7c54380d716522ee4a6a8bcc81af043c5dc40d3964e03363078add05ae055a03ed5ab162501b604e850915ba0644011806d176e12f403e8bc9150a0d3c9ff959b032e0cdc31b89bd169901f65e4830117ce1b0463d8bb7150a24fc5a6406d95c22a0c5928bbb02162f1a031c435086e454c1f783d880a71bc48934035806a299455d8c2316c900e62e0802b04f60b7c04883f72a5d00d600580350072170c35980631102014a031c03515ce1ee4a2694e680a73f8436540398c1e00e400594cd006a513201cc6b30d96222c3f4803505962b9c571837106ea0cdc7ce91b6806b183c35986cb11161fa470040278f6e1ee489a87e1115e1c3a00ec4ad265500461d58b14800701b401385c3003a0044354803500a6000c6108c0b1826303c02d8039185a188403180cd077e308406e83dd091611b4217923502720504a8c8c03036a301a031cc2d182e10a4612400380061c0c7a38019052242e43b286a9042e097c1298cb9198618841ff8cc30b86018c65992070e9e1fcc2368cb50bc219846634063a602375c7ac8cb5196e0254953811b0ff601f462740538006007401380110d5233446088ca9042e00e466b862100c6014c666407d8eae5b4a031c5c3000601f40318cce80fb000c069406d803a004400186a900da087c141823300a201f46688c11195230ec66680392722103c66b8e530046333c069c42319a501f6036821f046601441418027003a0044354807d04be094c65c8c371966330c9c886211ca632d433085e10846352a03ec01100da0a0c10f823300a2009c00e86a91842302c5ff8c17007201f2066cc1b0cc21784617407d8cc24e446168c2f1ca6178460d406d803a00d601a807d00da302203ec259180100d60018c1101a63262013c01d00061aa430c8dc1019a30b200ec0030d52007430c8dc1049630b466b802700061c0c10e8f46803b01f401a801d002217a42f88d390cc2354203ec035003a004403e8c2d1842178c3308c2e80fb00d400e801100fa346469185e30cc2349203ec035003a004403e85e32782008c21887af004d01f601a85c3002201f406b80db1a2a11b43fa875b2722096462683e7194d036e330803481af000c10b8d3f1a161264817407d8f5e01f412c8c9e80fb198412c8ca6806b000c00885c3003a304466b85e9199e178c668803518763d8c3469329199a375c31540358006335c66880350e0601f414a40538852334a01ac0030d521ebc1f38ccd07d630ea00ec003003a30440088cd10826008c300865d19b217c421880030f5e014a00ec25f0022199c6104011806a004400e800304be014e12e8c98806b00740018c110022096c604401d806a014c215801c80a700440298ca081a7093c65440358022000c354803480db094c64b40538006309412c8cd2803b0044001801c804f09646524011804e000c38180d7002100e6001805280230044001803900a7095c12a8c108073000c654825f1815004601c80110842107c6a340118006014c0088cd700da000c38180d6819b335c036c2531985004601c86a90856186403694a70022000c38180cd01a6035e10e89c11e8d034e08e814501ce000c346868b0d221c0c354868f0bfe128c181953903ea194c5358577052222ec07040cd8eca529c00187010d1a1a2c38186fb0d523d247cd8d8f027617fc22d821f2a42128c07184d5288e25cc94e406d802200e42158c710eca04d400187030df61aa4181950d072d014e01c8c2d0856309201cc023251a033424f90b92329009e02880030e0642e411983d908ee116a008c6a9182600446798621085633aa008c00304be332a001c0270022000c3548d63185900460088003007203a424f84d30022000c8c28701278a09fc0d34039800600448c2870100a600e49e24053804e000c008918500461aa41e88e4d0a1a15ec6b18d2f1a72389468840118006008c354801100a6346420986211a45014e008800300461aa4204840b0c4234e2008c00300461c0438186fb0d524a3403683d108ee1154029801119e6351c286858f0b3e15ec09f8d4f192a1574630406d80da073a066c1e700db01b42598c1a80db100c2058c1680a7312c61f840b17fd00e66e2847c804f000c946401180061aa46b14003a64a009c001868d13823ab431640038022000c18880268023000c1688053007200440e4806d0e06) (ReplayFast.packedGroup 6 0x44408684dd0a762dd416c86f515aa28aca819449113a2eb4a0e814f125a462ca8994ad1f1e152c19d8213078a0f6a08cc10905ee2efa02fc05f2e0d038e518867d011627b45f9835d04362cc206fc08b179502ce42888691f1e099c8328bf30c0e061a056c53d031501d62ee85e702b9018686390c10a263e4a00ec6a72d59001639880610a1202748b48e35003a001403a80e302f9001600e80610a1238d400f8731000a387cae192050b1642e406f91bf02c2186c14095010c5d001603087652172007c360800522fa08e2002c0610a1245a471a80ad0ad21d9409680b3013a0012056c0b30a1238d400e84a300c245a404e86c10e62364c7ea85a9270e1c1422d92d91f3602b42669375000902b628480ad1c6903e66cf85131c5502ce284801d00c2165c2cd94a719e90076059850900c238d485c80df003a570a06fc73107ad02ce28480ab00c20144119801f0d82090a055c743085e008a030c50900c2037c07480e505a202cc05780ab03ba1b0439891691c6a250c73480f9073a046487e81ea823338d48b4802d22e604b400240f98e6239a407c930b263a067a07cc0230e6239a43a191a5292204b40a240df80c20774284809d05a5018692780df2b921b04147806101f2142463940f9803e15a41b340618a1202745fe80f9099a018207cd58d01bf046471a9169013a0834382828d0a7e14f492780e30536037c13685672b86244413440df823202748b4924f041a38d4071829b0a7a1c14146853f04d61b0406f808701f2069c70f8255025a03fc080862502b90956927820d0a7a14fc08c826b013a45a471a80e301be021c07c8004834f38d48b4809d04aa001207cc5a722d20a6c71a86c11bca45cc07c9347034d09568b4829b1c6a1b0439894010772069e0f58023034e0952136c0c7137659da071c53f0a7a1b042cd80e31b42162c6c995c325ea0012135d6911cb60f44461819fad22008c71a801f07661d0a08cc20d0a7a166408c850500461b043988721033d046610685990a0a14fc29e801f0e62396c08c420d8a1209aa08cc3d100461b0408c820d04f608fa106c02302324c2c36081f504da083437285e920ed09b6360826d0bc23a444c2426d8046186c39083d484d71cc4001924f003e1b0467a85690ace09b471a809d0e6209ac13dc32d245d09b64bc80c701c6270a135ce0f1ba509a689f95c283d7027421792db025a3764002406fa4ae4964117806e8007000c0f5426380060d2a12dc003229509560018d828487000c940423f8006145a11cc003072108de00195b0845b000cad142238006543a10fc00323c9085e001918c8423000cac3420f80064ed2106c0031fcd082e001837683ff000c8cc41f9800629820fac0031ca907b60018e3883d3000c2f641e7800608fa0ebc0031e1d073e0018d7e8393000c4f341c3800645320d6c0030ba9069e0019384833b000cb654197800645120c6c00327c9062e001952c8303000caab417d80064c820b4c00307110586001870682bb000c34f415b96a22cac9e48bee82af00d477c8a5716562c7458081e30ee5054e9e2849f2c5104e629c8046806700cc0118139028f00d49744139801605ec0a38b6513362c0455d8b7705ae047484f888110fe043408887b90f9a207c3e181391e362cf4b23889f1682447c15482110386054a09cc11d10fe44d409c888082a717cc46985550786125a0a3c17b0016051c48e8aa115ce0d0c8969093113e2d0443f888b0372126c89a87e92d2a036414f846b2c0e2b620a5c49b08d5051e0058335028e3c6c08e888111161ee43e687e917a20dc411782c3051a099c99d8af507762d620a3c00b023a220443f888b226a04e458a83bb178104e640f804528f6011c13b84df24820a245d78b0f202219dc4b1411da7da2cea065cbd700873d6c5a54033819600cc02185c5045e023408e90831665047637885c5045e1a8c9f68881095e2142051cb2b1512308c5dd40438066032c0468f2927da220437880a28067010c065808d004600cc599912f11021ee408e81fb1782512472882890212011c92c816716b10476011808d17de44bc444884f1102207c3dc86130d6600dc5d7822f2dce538c9e881db16b20424ac791f3178100ce021803307a21b2401184cf0c4214347264033800605ec1b686c90a8202540fd8d630c4200cc50d91c32a4227047f840339c2e3aec7e980331f6e26da021c0430237000cb53404380061cd419880cb011a008c38395a30a7a010c023822f02361ab408e8a7b27ee29da08ec0030e6a0cc43838043045e032c3649571162a358c970411b95222f040b48bae8197008c5688003011a2b9c30992631102207c19880cb15c21cd43838ff70a7a011c9208aca8197184c93188891ad22b62047c45b006101b686982571c19011e036804716d501b65db811b0196008c1e38455011e0f44180806d023611540658023099e12e4861406d811e0ad4036411b811e01b41858ba6822721c401140cb808e06b4047404795ba032c5ee8047290e2c9c03f804681972c9c023808f02c201b2023c04707fe2f9c047806d01962f745db84bd0c2224a45d384cf07a20f1c827410b8c0a008a082c2d706861eea065c28b011f2c9c5f2912d11161fa40658b6b011e4b445a6408f80da2c9c0658b6b17ca023c5f383bb15b9032e0658b4d164e))) (q (ReplayFast.packedGroup 6 0x1c52021c0470192023c005811b1df2010c047811b008e03248a1800b0b721384065860f16a2374436540cb8692032a064d143011e16e43518af5161e2c7431a86cf09c20bd46e88a5702362caa047c00b011e032422b80d71e36066c8a180470b7218b43158267087245542fc86010d9622043e6883328ae04442aa818b1639044644587e916b22ddc9688b3281b716e413896f70c960b0206bc5b913824884325862c8197011c0be8ef901960474270816a811f032400580330d92036c0e18737066a02540b2800726a61ed410080d70222512472882d301ee023a06dc0471e3600d457a8b3314ae577c58e40c9a6a600cc2dc80c907ee3d1406d80b48193002c78d80c9033718dc5a08b770c1e5254288418b96d244ac5a5417d9f8e2cca064c00b03161a541b18f1b0d46032401a868115ea2ccc5878635033503262dc862b089e1144316817d04e2002c9a9803307fe1b240bd853b04221cdc2bd82011aa6246406380c901123cecaa38303216242d485e8eb1091e08aa0c5c5b90c56113c31689c102fa09c4ac2800b06c63c6c9a980330bee17fc8a386010842450c365888b0fd2062c29b819f0402169c29282172ad60b8a0cfd25d0d01062e0be86c90e6e0844b49827d0b89061e35194931fbd060e5738abb25622ab20bec281066a17120b7c32d09f609dc0eb416b9112213c43f9135110220cc0238ef90a2a10e49d486372b7e2fbc6f98bae82cb16e403c80b1018209c496a41639e06008a037d26311021f343dc96c300de57da097d3ed1112213c4408833103e330208fc28d03060a4a08cc4f32c110446057827881a3034477e809304650436240901708f900e6196827700723d1a071c15f02c6025419a952108b604ba06dc16f04ea590401840d7898e14f42248ef281a309d460f40b3846e011a04fc52d008d02665978ae316e60eec5fa4081866e4f3c78d4073878e008a035c1f11665007e04080990a7e01ac5ba820300e62d5c00f8bf716620d2457283332462228c9e4806b01322dd4088801f228102665728a8f00e62d5c00f8bbf021e026402384df22822a5204cc08100d62dd4198822c810302040238bed003e2fdc5ea854d00e62d5c57286a700d62dd45988441039a1c4416d814f115207ec728884f177e11645d6408197aa2fb40398b57003e2fdc04f805d151d01ce5728ad517aa01ac5ba801f17ee1bc459882d700e60204056811b023102060238277003e2fdc35b8bed010218dc317843927b216c4322408189c24d2417f88a3029e20cc45988a480e7007c10280da80d72b9400f8bf702fa007c5fb8bd50d6e01ac8a091cf114622ac3dc87e906e20b0c0398859045e57045984073803e01ac1b68bf716ae2d7416c8bd522821adc82d91cf0586228c45587b90f9a40d492b96d7151e08bc133963e803f02045d6801f17da01cc5728b75177e12ec0598099151d02ce05980e316ad02ce039801f01022eb4a0e8bbf15ca2dd404f80470de650a43a38ad517da0cd425d804126e2042406880b3029e0e1444e40d18dfa48241c64099916a2f5200fc08101322a3c572801f008e2efc08786f3283a5944598409981c61c240c38b568103020439681c30102007c023872d151e04340708b568103020404f8a8f15ca2efc087820517aa0bdc5ab40818102038c023807317da2b945479533177e043c5ea887929d90206023807315ca2d5c0408a8f2a6606145df408196ae011c0398ae516ea035c11792570f6e1efc8de882501a22efa039c081146201ca040c72f0e122d5c0408bed0132046c0238a8f021b0434572408195ca2d5c16c86f50102027c1318119951e50744798bbe81032b945ab872f008e0204547810d977e010410c408196ae1bd456a8ae50e5e070c5d68041010218dca64937281b7036c51881a700d62dd439a809f151e0824056810d0a0e3bbc1a982cf2b1104365df942102e62b92035c06b17ed027e572853b14622f540b28bf7033e2d5c04f818b0dfe50744b4864d0c9e04640b5409f82ca067c5ab811116ea027c19e86f501322f545728ad502f62efc17b91871126574c084822f109e1f8406b811f175a0e14086418b866a084204fcae502ca067c5ab811116ea02645ea8ad50a76062c0ef81db06e61f8440f8bbf234e027c1df84b108c23a6c5d641df8a7604445ba8ae502ca067c5ab81df06e61f8419a923083bf05940cf8b5717aa044404c8ae516ea04640f281df02f604345df418b8dea062c37c92af24861f040ed83350db10596088806b16e90446088816503f651245728b5702322f520b2c16703f63942088cae515aa2eb4a0e81110a761bd444886f924861f040f58bf70dea07ec08d8bed066614ec518808126e218dc31c810917e622747e78a212b0a0594ada41eb8dea07ec08d8bed06661cbc020808120aa1b62088c11116ad069e102941c81b72b545fb8bed04ee507406d82ef17a9067e0718bf6830f061c08d8b74830f2fdc1b6818715ca1cb45ba853f02f6540c0e1918b1759062e3538890830f2dd419c8b30822328c4022c1670a7609dc02292bf2d4a0c5c4f4406b80d62b54088817d86862cc2088c6f124ba1fa4b5d8205175901ae1b68b57160a01ac1b68b0524b901ae37a87df0fd244d4b5e8bf30b720444225941d00d504465ea86b70e1e18dc315406b80d62efa086cae505ee) (q (ReplayFast.packedGroup 6 0x5ae0b1927a82d358ac26740af815e05a40f2910a82d307340b381691c6d02be057816f02d605f471440af815e38cc0c18e3c83cb445c0bc8e48839b38b412b825d04be415c8099267212903e60e681f101f208240b381e51b49082688185131f3d03e60b7816b01f107c60f8816f02d638c20f8ce4702ce44220e6c1cd10be05d40f840af82ea05dc8804061815e0182049c0931c1a024c10490d28447032c342421b865e58d406f8277179645ec1d7832484331ae416b8343020a09449b642138492091c06092cc8423252c910409f936a027a106c54d17a5082e52e9289231108260b790cc80db00040368af32b5a024a057cd9d02f202ba102c2dd1b99080eaaf8ba903ff034c80a406380161b9c361806283cf384c8628179219d076606091e6834f1d1c4258470822b046408a811f0d3247ba0c5c1190b724ea4318863704ce44ea0a5c1d9029505b609c81fe82a7069c088c06102ea3672078d2d903ce08941208b80816f3d1c10e91ca816b461404b847c815f43447ca85132195025e0a984ce8127024c0b6817d1c21024e0c58e16810f09dcaea82df05c226f450184a9065a0c9405b8087015e044404b80930879025e04b801b2af902be13b95d505c226f450184a9065a0c9405a8c0d22ae0464807408784ee5754170832d064a280c0578087181a03c44ee42018272046423e41f3a16205e485941f19f5a448c289911c83d735ec790816d1e25079671f85131c8d07868618e1102f243320efc1630ce1032606480f1023d069e0d390d683af134400541cd9c9e390c6d441a7a1b6144c7cb419fad362d4c26b419b8c0e2cba0c5c17721b9061e24e957c822b04e408c812a81a3193408a80d12b29008e20b802283071004011417d880e008a0bcc405004505de204802282eb103c011406580ca008a033c067004505be209802282db102c011416b881a008a0b4c4030045059e208802282c712f4011415b87c6008a0abc50f0af1052e2878574828f143c0ba412f8a1e44e2023c52f008d04ae2988046823f14cc023411d8a6a011a08cc44b008d04562278046822305b402340f188a2011a071c561008d035e2b2804681a315ac02340cb82ce011a064c4e5008d02fe29d8046817b14dc023407780ee038a05dc61503c102d69a9812a814b01dc05240a380f62f0201dc32f0075026e111953e81330cc413b88592b2645ec05a8dbf27c5023608791de80e302ec570406f94ae08ec546406b885a25b401140638726008a029c1bf07a10116985959880874c140b1403b85c20c9a01bc32d0539007e4ec80628017002c00f403591f21ee408a4033863a5032006c0d9053e052a005c00b008a2fa401a80430d46183cb01888111161ee43e687e90066060c0068037008e00eca4a885080770114021805316aa524c59e82cb0075014e01a853b0c1e0cd40219257017a08bc5b99559211a00ec2a282c3252d00de00580430c1e580c43f91351106011435181871dce2ebc5d596bd16c1003619a8541012a121400687650466014402680d12db500ce01a811b0016010c3079603110e1d1c0228033006e08bc0358071011a01bc5aa805316a10236570946d15c501c60228035168a01bc5654033806600d400580430c1e580c4438747016e0cd404a80f1001a500c0388233079a3422006c5c12b0a09d40bc800c80e302540e18541006208cc49d8169071e03dca244045801609dc01a817b00861b246e08619016e0114b0188870f5601c48bd808d2a42026c239408d845e09dc16182cf050e0984132963b06f6341483c40718d92010c6e096031116186401a832f06be0c0c04c8f2d03662c0487489a71d2500d60058035008601c45e98b1d0c120244a664071828e010c58f803500e202b42e2822f2106004490b407180862c7c01a86c91e52028c3788b0d28ce18dc19b89bd1b8212fc05f403580e22a84573808d006901c638480c90b8a08bc0218ae315421d94038836505862ab497f82772b4a012488d910e8193010c00580c915c62a84573820506ca2ab2064c047148e2a8401a800b15a202b4573812f15c1024682f8a7e811f570492b817680e3182411d927f2671014ea368b4480874d4c0058043065a0f8413b863700a608140478d7728aa3be4038884728c1023e2dc93530016010c1f0864b00a613ec2248205065a00cc01e8a3d0eca1a7434b82df13ba242411c87b510b6055a029c04307c2192c2dc832d04ee023c901914300164d4c85c9625008a024401a8b3300a62c3a048d3530b7242e4b12827707c213ecac9832d016a4bfc7a3804904420244534816f0a46082c2ef8af2816b0cb41688a3f13d205b4192408f806e047a021c00b0066023c02180ad023a222442780c910fe44d40ad857f0962221c3a388811066183c07880b5008e515c21c93a92db218dc6ab8b5917ae1a0c54840b5a6a607cc05a40c9801600cc0478043015a0474443874726a63be405a860f01e207ca021c00b011e0cc401b8043045a0324307822f00d60cc4116822f0196153459592e115c1032e1178b1d25c22b62064d1430192032c44f860f0d96222442780d7069237cc58740d79be62d12065c60f126e57aa064cbaf2cae2fba021c00b17d2010c30794951db1010e8a180470b72032402180cb0aaa183c3658d57110218dc419811881971a8c5a58a7f23ee) (ReplayFast.packedGroup 6 0x1a5c1a3820f01cf406412c90a681bb0cbc065832481ab3f941a1836f03c6429c520832f019602fc192827f0355034602b813f21e9033e02b813f010a43d205dd14f043d02b6ac1906b04ba379a04ecae11542002c284809b11ba019435286f10d7202a404e88ad23fe484495740a980122aea04ec00b0e6214f473487610b49026e550800906862aea042c00929022a9a033c00916ca0d0c54d40658046290a02dc615048d015e00580570a164362023c047023e129c2a840578016002402b800100b602740548e11015a43348c284ab095a435c86f95c305522d4c85a809b2c0a019c0328257210a4edc86e82870eb24c0475c8d45010902b604e83dd25860782054c09d258642e48ca8112813743640e081b71e9e04dc7e840578016002404e90d91c22499c84280d500ae087428492211382488c06080c5052e0af485a8e1f0aee437c86d96e30936071404d80a90596196ca9087d9069a2afc5b39370813b402404e908504b2384204ed0091c22097406790dd0002186c2f482af0422078204dc009099e2fbc012809b16ca2da455f89a916c601cc31a91a702e6208c40f81a68137002c0128163013a1b9469d8d37013502760b1802519d2339404dc2cb1cda2eba04cc02f13ba09ccaea407d80e612ec7dd91d5137d01860048b692bf62a72011cbb10046028c0048b65177641cc58a403f80160024196872b0d8209dc26c8b808047028c5688bb1162a00240058b6500fe155405e854505ae0d0c35b87310a12169403e85a9096257040ed951f26da08643f1823b049e1f1c3ff8bbd28125a4427c80228027009431a81fe8013002c180800b00120c440059115002600fc04c8061013602b4a26809d0176058c804800b0a9a436c88a92c321724d040f040bb83ae02cc08340ad8016445404c8061013603440b180ad017503460059517007e402492881bc815b002c083809b05da1efc412911529ae13c4276807309ba517409c8ba28137002c88a809900c2004c01f822f17d2026c05680d102c613440058be9020e04f45a8955f290a04e4a2e40d18016545c88a803f037a45cc79780cf03c217a400040ad820e1a9c0518b4714f649643e096bb173e02b45dd805d1761026e0838099002600fc0eb944d013a026c0878bbb00ba2d1a04dc00b007e075c04e8013289a026488a80611512058c2a6833106fa436c19b8fbf21e615da04cc00b222a004c01f81070132075ca26809d01a2043c04d8a8881a32eec04dc1631c0a566a04cc00b0136026405d800b01a2134459540d18016041c88a873305ae0e0ca67807301a203745d440d1801602f4a2e40998132212c3dc881f020e539c17492e316290266005911502c608bc19580130e6615fc2c381db07360e541aa8099146e0b4415b4099801615249a995bb027216e404c409b8016034488a81630136041c17687bf104a213c073857f1762153405140e780161ccc8f694d709e201cc5d180dd82720632068c00b007e041c2688bbb16562f3c1758a88817713445dd409b807e041c0eb809b016703f45dd409b802600fca26803f0136027604881068137002c88a8163007e041c2a6857f10961ee4ae0801080c3002c04e809b0b3e039c01f916709ae133c52e849f093a517423a8139028e018204dc00b09a2002c009873314ba0cc45624013801602cc04d80130322058a04dc00b2356001404e842b1cc6517423a93f10135004e0058107002646ac01f807b021e3c148b98191062202ec79781128137002c360833117120d6c06e80050e660a6416492d311d9004e06e803f14be002c068807b0166001401f86f502d6004c31a8a7702da026c0ad8a8c81a300fc53f4013801602cc8d5860102c6002c36081070d4e004a059c00b007e02cc0028a888167002c083800501ba2d445dd810f2e621efc41284ed09ba002c0028bce810703440b4403f83f605bc0b581d7099e075c005816b06661ccc1cd80b3007e3844032806700ae0a1c75c8fd1072a0ac40bd81530226430c8c2811b1a8a435ca5095f301060e8400090df0eb20aa424a87eb076a04a421d81b121b612ac9c6415382de05ac1e8403f82de05ac1e8800b06661ccc1cd80b3050e05ac1ca82b102f6027408d803f0266168a08dc009001500fe0899185294257cc000803f21724d0201fc05b1a8a00fc03381751f9a43047a590c9218e12540da82a90afa11aa01fcdb31c1635846c48d91007e06d490740b3801605ac0b7811b099e0ccc399839b05a20d041ca82b1016609fc0b081990346050c0ea9375280246740a98ac50d8206840894153a34a5432059c00b02d605bc1998733072a05f4a2e819507a2002c1998733073602cc0b5816f0236133c1688341072a0ac4089800902a657ccb05417d835e06940a1830d0745054e089817d283e054a0bed3452c66044a059c00b0e6602ca083c00b0322002c2688ae10602041c1e8817d1582133c861417dac1e041e005830b020d05be185800a820f041c0b5c1910015041e005810702d6001404d416b95b22b9c0568ae102c605bc1be96012b35041e0838ad915c62b9c0b580ad15c1041e005800506020374570816d15a2058c0838a4917a64a4c5574107801600141808ae102da0cc40ad835f020e2a720adc1630a8e1aec0ad9577132d05ae2a6816a82df2b64523805d1559004ea63801324a9)))) (q (q (ReplayFast.packedGroup 6 0x402a08ac0a5035e047c120823300ae05dca91819c821702940d7811f0bc2433c08581f902ee015a085c0a5035e178c1c340a583ae042c8708fc503b20774098969d03ae3f140ec96311e2a029409c81148217042c5e981d717d615345fa410b8216438c1028e5d03ae07941c34205840a0084125820b01ea1a4c316420b8dfe092c1ef94a5016d08161f281ed0482127cb4e41ed87fa42e4b72410b83da042c87285c70b92433c2db80008217042c0eb897d040a22f20f6c10b03ae03141208249210e000432f85cb21ca081486741dd83b2509a0ced0c502ea384a0bbc1771c2505b60ee8130824f05b487a4085810a2ac4093416d9c4605dc878413f82d2043c0b640d582c629ba032c6a50d4e019204ec1632b4d007e02b80d5003e04ec09f8063030639a410a85a722e652449a080aa80c7007c02b80d5027e09b4031809d1c8a07b4055819d2b4e17a4073419d9c8a07b4055821f03ba099430085e10bd2090c0ca819c83db4b0c80c8259049e429c833894b24d5027604e814703e243d20ced3b30415027606a8057003e09b4031817d03da02ac30d85db033a17a42f0827122e637946c7827507a609cc13c809d014509e60398baf17522c3c56592bb14ed09ce139816884eb38b420c905684e701cc0a8427184da065c1978161017e309c31541ed80ae007c06a826d00c605f479783d112964e8c0f682e3032e45ca136c01f00ae02640d0802522410656196804d21721d946c7843f032a058200fc01f03563912105c057203603f480c40098012082a036c00900d9067e004819e80a700245c0400b80a6002a022c0450015072e00481ca800b001400541dd83ba002a135c0092b010206004808084d3254400541038206002a0dfc1bf0015099600494ba84c70e74005424d8012093212fc009251109766cd800a84af002c00482848327064c005425580125a5a121c00926c2002a120c009255508e6494800a846f00248084235801249e2119c0092b5908b60048ab4807b002401e422b80121212114c0091bc5089e004957a844b0024aac422180122d4a10fd30b001508760048ffc843300246c0421591ba002a107c00929a5082600491b683ff002452641fba06e002a0f8c0091e3507ae0048b3e83cb00244d341e193c2002a0ebd16900150056004801483ab0024b4d41cda732002a0e2d67300150706ae1800a837b0d4400541bb8012239a0dbd1ab001506d671a800a83673bd400541b18dde002a0d7c6ed001506b600488948357142c00541a78a12002a0d1c6e700150686370800a83231cac00541838e62002a0bec6db001505be361800a82db0024533416b80122bea0b4c00916c9059e00489a082a70024559415180122d820a5c00914c9051e0048362827b00245b7413180120b4a097c00906c104a60048abc824f002455f412580122dca08fc6150015046e0048b02820f002458040fd8dca002a07bc6e9001503d6375800a81e300245bb40bb80122de2056c6df00150266371800a80b70024576404f80122cf200fc0d5017603c402d804f24a2015c09f801e809f02b47f782572035007e02b800b001210d421b83ad009e38d493c94bb003e5b64004813b022e5a5c7288031013204bc08c40f380124d6a02dc0f10176016c8548257206103c605d805b01e6002c0048db924d61b0c01582272732142c37f80f1086d03ce85480f300161b0c4e0805727321b8c21a8e91214903ce11a8db504ba03ca05dc0bb0016015c37290670016185402b86db049639743af81ac81e73fbc6dc8ffe817702ec0058615019f3cfc55040bb849e016c2fe800b0012185405d8b7304762c0205dc00b0c0219bc31b861505da1ee43f0925d066e387c05d8bf51dd226f45aa40bb847606ca02dc2530176016c12f825920363fbc11482251cba18b202dc00b0176097c12c901b00b63fba05dc0d50016015c12f80cf1e9241ac36d86e11f36073c11080bb2b3d033e005805701e6033c21b40f38016015c3728f4920cd039ea98800a81ab002c06a850b1e39035600580d5037a3c8206ac0e701e6035477f800925564c72079c60103d5035606a80e79e16059c6bd40d59efa197c79140cf8dba1b8c9cc405f82a2017a04ec00b013a2eec46e8066813b00245b28b1506860df45d84067804629ea030c023149d00ce0048abb0066011e1a18aa0806700cc005805721ea1b94285802521ed00ce019945100121c24b4d836316a607544dd9401233900ce04e8067008e01840198009029e0cdc3848363019659fc5674033801207443848033029e0cdc2bd837d06c62d4c1b4830501960a5c15d854902965a2478f8f6920d241f4093821501ea1dda030c337013a0df40048a4516d2018463e89be808f0cdc04e804706fa00242bd87092d3656cc1b18305066e034452281e306e63de479987e7019e213c8b84047801205ec19b8067013a15ec384836316a60c14023854902963da47d5837d1d95011e004870906c60cbc2bd80bf061250b434e8046819f06ec06a40678012033c384805706c60c1409d813f02620cdc084809d06fa019c7b38e451fca06d406a8fa901ee07440658d8f2d2e039a06ac12501e60bc2068c00916d1019e8eb8a9b00ce1ae427140cf8012042404e8057027e04c409d80cf01a2019c7228f6723ae035454b82f320ce270406e95d50d3a) (q (ReplayFast.packedGroup 6 0x26f49ec827704aa1a6c776409980a23e92000d1c30001025e58c800081270504000409183420002041c17d000101e607e800080d302640004007800201e404180fd023e001c03483d1015617a471790590122094c84b40918002020c08f806907a203f400380ab0bd2024203cc001010603f408f800700d20f4405585e900f2024c0ba80911c05024e0008083023e01a403c80fd000e0f4405585e9214e02468ae8265048225fc06d40698002020c0498091012e03f429e800703421694002811f02de051c03484a7047e07c4093409781260244003808303b606b410c80670002047c07e816f012e029405585e9013902964a592210139025e5708b511512061409c811900d1024604b81ad043a08641968090812f000404181a101c1024e00080830342070a03cc2cb04e5001e041811f000e12dc0b7893c800f020c08f800725a607dc2dc807902ca130a004c4310011023605f825a810700040a0816f03461bfc0c1808d035a087410c808301234bfc13b954312f1020e041808d036a051c0b781a3030606b40298dde810700040b781a3030602340d6813b036a07fc042805301062332046c16f0346014c000813b02de068c37f94c3026a07bcb17807582de16e496f406d8976054a02fc6510956070202cc14b045e08c452b88eb0d720b5c1a1807f00b201bc546936d21fe46a4320864303721f143e387cd0fc60dc416180d910b23dccb6b8a5e80b3052c52b824d2c2618dc85283e104ce3b5452f405780ca29dc0a586f1002500360829679103a4734afa81b900b20032025c005152100ae0d38042804300840028aa115ce576cb604021800a0084039802b11f21ee43f0802d046e4972016c7b90fc200140c1853d031a07c492e402b800a0084039818316662c3c29e82cb00be063457a4021821e137c0c1885709de39bc31a8b0f01c22bd200bd405279e09dc3b281d12589002600080ab01fa02ba000c0210356005c30d8001004206ac00b808d0012069c0364017801205bc00b934300020084099816f002e03dc37e9451026e1bfc0d481ab034e024404b8863025a030c0164017804200040d381ab28a200ac431812d0186297402b804b002e46148ca83b702220472025c02103560004015812d046a002496190768057008400481ab034e000407f810127461d9410b8017046641da00bc0210356044a004c00100125004a8682bb005604040dd824500ea06da004c021034e06ac00080a502de00242ee85e9002e55140608a5d0422044a00bc18102ba03042ac4009814a05bc0108001026e04cc0d381ab28a203dc37e86ff0352005c431812d0012030c049802da30a4ec407c812a802f000401080a502de03dc37f81b7035600ac00b802d01fe040441581e9274607c402540a58426000204bd185005a03fc08093a32682047410b80f8812300040108133266200b4004408d87f20fec01680c30259020e087802280e3133c09c81910232020a034c47d03920432000c02103560002029c6ff138202dc157926700a50006038800100d20234267805701a62ea2046c54100420cd404a8161278a02b403689c1014901c60008069012e02340b1802500ae08cc1e58070811b058c02b84cf004202b40e140719c2e2bcc844825924064032030c4bb153100060348091012e0004030807100ce0234a6a8bd701a203ac5e9408d95c22b9c52380a920e62b62038c61b036d018603080ef154100460f1808c8003025c0488069021202ec000861b036e004411d8bd300e20afc2a680e5025241cc52440e580fe04fa05dc069049208640a1409783560082048c021035601a405d8069012e064403380ef021e024400880b3289a052c2a696c0812f05bc03480f7023e025c072806701df03bc085c0f5165653545e740f5806a03340834035a9aa00d406840ef94fe535452b40e5823e02ea04bc06902de03dc08f809701772b84058ca47019a02a204bc069012e015c0b180b2812f01a4084825f028501a60d38020809707cc704402181ea008402580c3048204b43b29076809701a401080f50216075c04b804b046a0794096802d07fa02c4000900502aa07aa058c021009608d43b2812c8097025c034802101ea042c0eb907701620ff4025876501de1952025c00102b2012c0f5409780d20084a2880f5065a0c8c34e869701fe04b40a68235039e41da034c02128a2075c11081d52802051c0c4919c804303d40eb802101e60e1a010c0970042075c08581e50292078407a925120ed008608a810b004201a41fe8097036210840a4821522e502c685c907680d3008403484ab2be1008601080f5070d008607a810b022a00841969635046a090405887f72baa1a5c05d40b1848208d40eb80b101ca03a404b81831c2a54d2010c1d7216e00840f540f582ee27040ce81af02de03d41f391ca835f091c4be9584833b08d412092b482ef27041ae816f01ea1bfc052cc59016d01a608a81d700d202940f2823504aa42dc0bb89bd03d505de0348115014a075c6dc81e5048207b40104115812e060c0d880f502de186a034c069021705bc05dc0f50306025a034c1d700d202ec165908680d301a40858247057a5612085c24900d3075c000823b1665012e00080690096174cabf40a5823e06ba04bc0a502de06bc07a811f0dfa042c08a95c700ae025c0f383870f5e) (ReplayFast.packedGroup 6 0x9f493395d514d20c9416a841500a2053ca8982e701da0ca43db86790401003e08382cb003602b40b7800b002e06ac0e68053001d005e85c92c3004a426c85790ad032658540bc90a2802b0024353801b001608bc3788019002a1be48c387e90f82570492e805a802b006400880090036002c117863517a2005c3db80150d720b5ca0a913502a204f4027971b0315005e00c801700120ca408382cd15e9006600081f0802f00040f8800b045e0024047801500361bc435387c10df21ee43f087b7226a00040a380170e1e18dc32b865b212209f485240178d72497408340158f6e44d400d90810012002c11780150e1e1ae457b888f023500563db91350036420437880090d4e1f0437c87b90fc2196c1b881248023002400d800b045e000412e816f0d56004429f80bd002a07c404787b7226a473c84080ae802b004412e8697002e002a008c1830012006c005822f000200540c6825d0d5605bc34a81a7028e07c4008401584ba060c0b781c321723d6401540118306023c3db9135239e42042a28bd3012e3d542aa809e8013002c000800915c2004419b808504ba1a5c0b790b92baa02640154011801200645704009803600240548047005d00262bd80090036004401984cf035622b4a1586f10002531c014863701550046a15801b0de215ec00488ad10a21f840368e010021002600d8001002a051c042802f0012058c0d590fa8013006c0008015010a002ca538033004e08d493380e900ea0022013c01b00020054042802f028e009c0d58028805f02a4165942b0de2454432b9613154100a60008080804f00940149090802b002c85c857b00360004196801502c600cc0cf82331c3a0bf49e7401580160cb485c94a70002009c03d801500ee001c0174027804e00e4017c00103ca02aa013c00b0eca363c0d5832d000e0514a28950d1c3900568d18015009a012402881a5000e024c0214015802a00c44ff81170e8200ec0ea822113a5002e02e805f003600bc005800903361ae416b802705ce49741288e7280bb017c00d802f00161bc4a1582cb004a45440d582630cae584c02e405f80be05bc12e822d003600bc0058107027a1ae4068837d0a9a198c8ff405f805e006c0838801024900be005805f005e181c092402f80be05a40178337000205bc12e81f1020e04f401a821b0295017e00d8343001600940d5805f04c6066a02fc01b068601760c1800b003602b45958b15163a0484331959a805f026c00d401984ba05bc004801a8017017400081f100ba0cdc005825d0d2e05bc0d38183000208a4070955b2baa0ef4137802f003226146c281308033069c0e9801901c612842558c0d25b601aa00cc25d02de069c0c18001018e055c10380bd2a6a4f9c00c402f842a06cc111815f016d00664c28247003200bc1ec804280bb002c12e869302de01740b8905280bb09740b7800101e6579c6e5400b80ba017c16b86a700361ae400580010de201840508b0710a222443e388a3248601c48ff8eb305f618dc052809d0e7e19dc1338f17009d018602f805d0016006c11582252abe01fc2a691f680bf002c02f822b1159017e030942b15c2006c02e86b9001600047598e3b0c6e02fc12d809d00d2017a030c00b00020cdc10d808480bb006c056812300161bc411583292d5a041a008c06115c1002e005801b16562a245dd8ae111f21ee43f08e010279002e033800b00ca006c008805d14ae025602c941480bb006c032800b02960046378810f002203442a694d500ba24b402d803d02d50046087801125762c72005c02900150206042805f828e43ea014c2cb0151002e032801b0de239b4014800100361bc40a988ad00164542014c001007a02140a39091046a072c1048fd8803700045738001005203c4000805f04d61bd4379801b0596028c5f78b59241a0cb413b80ab152200ec06e80bf0196075411083190192368c21f405f80be028a03dd0b90002512404a8d1f1f360f04079845a80bf01ec000802900be2fd4003801b17de03c4165932f282e483419b81f1292a2a447a694491f3608aa03dc0010052006c1178bef01e20b2c9068a91045652545148071866e086c0f8405f8052006c0008bef008a08bc07882cb014e483419b81f104362a42022c23b0c0e235c3d48261059603c2014c1e104ba006c00080a3152223e43dc87e10d2e03c4040925c80370004599400bad8a2b32004cae3135602a2000c1bf000a002c03886f3036a006c0048029000a01ec1c18045016a000453f815b06f22a32000c0010369011600280252856064410181c3016500a6002813d01a205a40ad82570249006e0548025000a2b8416580b115b2151c00088ad03bd0026a1580710de606d40028041004a02ec26783d106520114004805f047e07d48ca82df05c200a400d90b9018616ec4c28637058621b205dcb2b020e03340008a56806b043c01a40b5821e042a038c0bb018204e400280b500e2002205dc191018204e40c680ba818706440bf40bb808202ec11f81c9018204e40028fe30232039c961810d04662612060c0050017133c060800b001103066c3821e81770314061812f038902de2508156815f15545e940ad815a18e43848637165e041c55081f115ea497416c88a0815b18e431b83e1165d02aeac2832d04ee26f40798f46814b13d4068409d90b2))) (q (ReplayFast.packedGroup 5 0xe0058125002e041c16b800d0012047c00880d10032041c35c870901c2000c0f8804f0296577c0c54011803205a409e81c3001f052c08780f4801b1bc40b48151020e0b5c0048225023e23cc13983d101a6052c0f084cf03f5002e00c800d0386002c00482250c02004400281b3042a003c07840118032002c00681c302a2170c083823b027a12ec112801b0356059c19a801706be058483380bf044e40cc6e98de904b242e48c38187009e22940cc8054801b003400b800b02d2052c00880f1000a00d409e40118016005c00681690296043c35e823b073e23e419b91b50b861a9c3848b0703e20044112400d820e002e00f8017001615ec00e802314ae016400640238c721ad419a81b303fa14fc2a2870d00fe228c3dc87cd017209a457a401d8016001400f80231521002e00c801f002e170c005806f14ae0b5c00e8a91049a029c76f8337038e297a00ec6392e8d002e00b800b003218e438486f1001218047e489ab003a07c40cb83288017005c0058b2b17de000430082cb1dbe00945a8400b8032028c00b80090106008c11c8027161e0b2c00583a4804f006411c80090c021a9c04686f3004a0b2c7368edf1689009606f808b045e4bfcae082c30f79008e00b8b33008a029c1178070803f00640bd8023002e043c0128027003e00a435e823b11f20e7c3dc833706721f840e3895916a100a6011810f16560b2c0f1895923fa1f8457a87b905da08bc01f4027801218040bd85c3002e1bc438486391f9226ac00e8f01065202ac0f28038804b00640048601002e001400f86f10c723f244d5801d1e020384194401f82f6005c5998045014e08bc19b81f1010e2f2a00cc0910011005e00c8017002a2b8a00bc01915c6001c5688009012201e400b801f0b5e39a405e88ad2c1e579200fc01700322b8c00480a90596001c03c8ae102c6336c01990a7003e291c573816d021202242d18144802f002405482cb012212c400b8ae1099e336c0e18a46802f001457380a9059600645718009012201e43008aa1068616e400b820f028e423a00cc0a90c0e0064570800515ce3f24550401b8c36002200cc0090c0201e404180910b86033c55080a90596248ca15857b16122b9c0739033197e09041d381031f8622b411c8208802f02a40708e05115a08f200ac11f00110046b1d82c70071003e258924c80171bcc0464009802a002c0008765001209dc05581e525fe00dc02495d5262e063a004c0151c0a0044004800b045e006c0079415027a0024005822f0036003ca0a95c10f6e44d49a480d0801f0054005832d2172529c0088009045e006c3788001015a2cac007823501e6) (q (ReplayFast.packedGroup 4 0x50ac00b800500262fd2002c007000a2faa003c0010012047c005800d000e00040d5800b00222cba003c00300020054003400d8006005c0518bf5000a2fac59782cb241a2a340068003165e00145f58017059648345468041001e08e45d5401380021bc45f58b2f00fe0d0c2a2925d037a1fa4b5d8baa800f005c005820d00fd00060008007001b1bcc00c4007801a007c00d80070002005c00186a70026000c084801728922ebc58781e1003201fc2a48ba8801b007c00e8001002e000c3538013004200345d74021801a078400c8ba902c6475a00fc25700350076000801700061a9c05186f1002600345cf401980320232008c01904c5003e00c83a48003019c0078003002e0004008801d00e618d40b9401d961e08dc07d88f88023043c00284cf00c600440b18ba8802301f4a31400180ce0f4453b807300ae2a440258001099e03540fd400f8036003c001801714ae025412b8a90801f000c033801b000e4d4c00781e30006005c00888f9005a02d2008c01926a6002400380791656059429e80211cd216a406b84c2801f0064001801700ce043c004807927423b8c3f087b9291e065401e40038016049400180f1000a04f4004811f02c6003c267827307a207ea007c00301e2001409e800b024a002408f8169002e003c006c0190385) (ReplayFast.packedGroup 0 0x6000400a800b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39728 : (runProg 6 (evenMask 217) (s39728,get4 s39728 0) p39728).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 18] [60] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6439 := (m.poolC false [18, 46] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6537 := (m.poolC false [27, 33] [57] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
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
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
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
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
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
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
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
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h44 h46 h50 h56 h64 h68 h76 h84 h86 h90 h91 h106 h107 h114 h117 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u22 := (R u86 Z1076 86)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u117 (R u86 Z2807 86) 117) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s39728 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3656,(R Z7518 u44 44),(R u1 Z4 1)⟩,⟨Z799,(R Z4615 u107 107),Z799,Z799⟩,⟨Z1819,(R Z5958 u68 68),Z1819,Z1819⟩,⟨Z2666,(R Z6834 u68 68),Z2666,Z2666⟩⟩,⟨⟨(R Z268 u22 22),Z3859,(R Z7689 u28 28),(R Z268 u22 22)⟩,⟨(R u86 Z1107 86),(R Z5024 u107 107),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R Z1974 u118 118),Z6286,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z2944 57),Z6919,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4258 u90 90),Z7801,(R u65 Z428 65)⟩,⟨(R u76 Z1439 76),(R (R (R Z5437 u50 50) u91 91) u114 114),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2212 u44 44),Z6582,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3205 126),Z7126,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z657,Z4418,Z657,Z657⟩,⟨Z1640,(R (R Z5663 u106 106) u107 107),Z1640,Z1640⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6746 u68 68),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3441,(R Z7322 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3710,(R Z7568 u28 28),(R u65 Z26 65)⟩,⟨(R u65 Z845 65),Z4670,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1850,(R Z6010 u68 68),Z1850,Z1850⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z6851 u68 68),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z307 7),Z3881,(R Z7714 u44 44),(R u7 Z307 7)⟩,⟨(R u7 Z1141 7),(R (R (R (R Z5321 u50 50) u90 90) u91 91) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2012 71),(R Z6386 u44 44),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2965,Z6968,Z2965,Z2965⟩⟩,⟨⟨Z512,(R (R (R Z4291 u50 50) u90 90) u114 114),(R Z7844 u44 44),Z512⟩,⟨(R Z1495 u125 125),(R (R Z5479 u91 91) u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2325,Z6641,Z2325,Z2325⟩,⟨(R Z3258 u125 125),Z7165,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z695,(R (R Z4448 u50 50) u114 114),Z695,Z695⟩,⟨(R u1 Z1666 1),(R Z5712 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2499,(R Z6772 u68 68),Z2499,Z2499⟩,⟨Z3500,Z7375,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3753,(R Z7592 u28 28),(R u1 Z43 1)⟩,⟨Z956,(R (R Z4937 u90 90) u91 91),Z956,Z956⟩,⟨(R Z1897 u53 53),Z6075,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2842,(R (R Z6870 u44 44) u68 68),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z330 71),(R Z4060 u90 90),(R Z7742 u28 28),(R u71 Z330 71)⟩,⟨Z1177,(R Z5352 u90 90),Z1177,Z1177⟩,⟨Z2057,Z6439,Z2057,Z2057⟩,⟨(R u121 Z3045 121),Z7013,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z4331 u91 91) u106 106),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1558,Z5519,Z1558,Z1558⟩,⟨(R u126 Z2394 126),(R Z6689 u44 44),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3326,(R Z7223 u44 44),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z722 7),Z4506,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1713,(R (R (R Z5778 u50 50) u106 106) u114 114),Z1713,Z1713⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6790 u68 68),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3570,Z7418,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3823,(R Z7614 u44 44),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u20 Z992 20) u28 28),Z4978,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1936,Z6162,Z1936,Z1936⟩,⟨(R u56 Z2888 56),(R Z6891 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4086 u107 107),(R (R Z7763 u28 28) u44 44),(R u71 Z363 71)⟩,⟨(R u121 Z1280 121),(R (R (R Z5397 u50 50) u90 90) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2095 57),(R Z6542 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3115,Z7073,Z3115,Z3115⟩⟩,⟨⟨Z629,Z4372,Z629,Z629⟩,⟨(R Z1600 u91 91),(R (R Z5602 u50 50) u114 114),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2429,(R (R Z6721 u28 28) u68 68),Z2429,Z2429⟩,⟨Z3378,(R Z7274 u44 44),Z3378,Z3378⟩⟩,⟨⟨Z773,(R Z4562 u106 106),Z773,Z773⟩,⟨Z1771,Z5821,Z1771,Z1771⟩,⟨Z2645,(R Z6810 u68 68),Z2645,Z2645⟩,⟨Z3615,Z7469,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3666,(R Z7526 u28 28),(R u1 Z13 1)⟩,⟨(R u76 Z803 76),(R (R Z4627 u50 50) u114 114),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1825,(R Z5974 u68 68),Z1825,Z1825⟩,⟨(R u20 Z2675 20),(R (R Z6839 u28 28) u68 68),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u86 Z287 86),Z3863,(R Z7695 u28 28),(R u86 Z287 86)⟩,⟨(R u86 Z1116 86),(R (R Z5036 u50 50) u114 114),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u7 Z1981 7),Z6318,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2948 57),Z6926,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z440,(R Z4266 u90 90),Z7809,Z440⟩,⟨(R Z1469 u30 30),(R Z5446 u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u76 Z2287 76),Z6602,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3211,Z7145,Z3211,Z3211⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4423,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1646,(R Z5678 u107 107),Z1646,Z1646⟩,⟨Z2481,(R (R Z6754 u28 28) u68 68),Z2481,Z2481⟩,⟨Z3449,Z7329,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3716,Z7575,(R u65 Z30 65)⟩,⟨(R u65 Z853 65),(R (R Z4676 u50 50) u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1858,(R Z6017 u68 68),Z1858,Z1858⟩,⟨(R u117 Z2764 117),(R Z6856 u68 68),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z317 7),Z3885,Z7725,(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),(R (R Z5331 u90 90) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),Z6406,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6979,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4306 u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1499 u125 125),(R Z5486 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2336,Z6654,Z2336,Z2336⟩,⟨(R Z3263 u125 125),Z7175,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z701,Z4465,Z701,Z701⟩,⟨(R u1 Z1674 1),(R (R Z5732 u50 50) u114 114),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2503,(R Z6777 u68 68),Z2503,Z2503⟩,⟨Z3509,(R Z7388 u44 44),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3758,(R Z7596 u28 28),(R u65 Z67 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4947 u90 90),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u117 Z1903 117),Z6089,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2863 117),(R Z6876 u68 68),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z334,Z4066,(R Z7747 u28 28),Z334⟩,⟨(R u56 Z1191 56),(R (R (R Z5357 u50 50) u90 90) u114 114),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2069,Z6486,Z2069,Z2069⟩,⟨Z3071,Z7019,Z3071,Z3071⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R Z4339 u91 91),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1566,(R Z5546 u106 106),Z1566,Z1566⟩,⟨Z2404,(R Z6695 u44 44),Z2404,Z2404⟩,⟨Z3337,(R Z7248 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z736 71),Z4523,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1734,(R (R (R Z5790 u50 50) u107 107) u114 114),Z1734,Z1734⟩,⟨Z2620,(R (R Z6796 u28 28) u68 68),Z2620,Z2620⟩,⟨Z3579,Z7427,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3827,Z7624,(R Z163 u12 12)⟩,⟨(R Z1044 u22 22),Z4990,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z1948 u46 46),Z6202,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R u56 Z2899 56) u64 64),Z6895,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),Z4095,(R Z7768 u28 28),(R u71 Z370 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5411 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6551 u28 28),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3119,Z7084,Z3119,Z3119⟩⟩,⟨⟨Z637,(R Z4382 u106 106),Z637,Z637⟩,⟨(R Z1604 u91 91),(R (R (R Z5619 u50 50) u107 107) u114 114),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2437,(R Z6728 u68 68),Z2437,Z2437⟩,⟨Z3385,Z7284,Z3385,Z3385⟩⟩,⟨⟨(R Z780 u12 12),(R Z4582 u106 106),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1788,Z5831,Z1788,Z1788⟩,⟨Z2649,(R (R Z6814 u44 44) u68 68),Z2649,Z2649⟩,⟨Z3619,Z7490,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3675,Z7537,(R u1 Z18 1)⟩,⟨(R u1 Z814 1),Z4643,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1834,(R Z5986 u68 68),Z1834,Z1834⟩,⟨(R u56 (R u20 Z2685 20) 56),(R (R Z6843 u28 28) u68 68),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨Z291,Z3873,Z7703,Z291⟩,⟨(R (R u86 Z1126 86) u118 118),(R (R Z5046 u50 50) u114 114),(R (R u86 Z1126 86) u118 118),(R (R u86 Z1126 86) u118 118)⟩,⟨(R u7 Z1990 7),(R Z6334 u44 44),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2953 121),Z6933,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z460,(R (R Z4274 u90 90) u106 106),Z7815,Z460⟩,⟨Z1473,(R Z5462 u91 91),Z1473,Z1473⟩,⟨Z2308,Z6622,Z2308,Z2308⟩,⟨(R Z3234 u64 64),Z7150,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z683,(R Z4435 u107 107),Z683,Z683⟩,⟨Z1653,Z5685,Z1653,Z1653⟩,⟨Z2486,(R Z6759 u68 68),Z2486,Z2486⟩,⟨Z3455,Z7348,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,Z7583,(R u65 Z34 65)⟩,⟨(R u20 Z866 20),(R (R Z4688 u50 50) u114 114),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R Z1867 u68 68),Z6030,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6860 u68 68),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R Z3915 u91 91),(R Z7733 u28 28),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),(R Z5339 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2030,(R Z6411 u28 28),Z2030,Z2030⟩,⟨(R u57 Z3021 57),(R Z6992 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4314 u91 91),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u126 (R u86 Z1541 86) 126),(R (R (R Z5497 u50 50) u91 91) u114 114),(R u126 (R u86 Z1541 86) 126),(R u126 (R u86 Z1541 86) 126)⟩,⟨(R Z2345 u125 125),(R Z6674 u44 44),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u126 Z3302 126),Z7195,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z705,(R Z4474 u106 106),Z705,Z705⟩,⟨(R u65 Z1694 65),(R (R (R (R Z5755 u50 50) u106 106) u107 107) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,(R Z6782 u68 68),Z2507,Z2507⟩,⟨Z3521,Z7398,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,Z7602,(R u65 Z71 65)⟩,⟨(R u20 Z974 20),(R (R Z4957 u91 91) u107 107),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u117 Z1914 117),Z6119,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2868,(R Z6882 u68 68),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z338 7),Z4072,(R Z7751 u28 28),(R u7 Z338 7)⟩,⟨(R u86 Z1222 86),(R (R (R (R Z5376 u50 50) u90 90) u106 106) u114 114),(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨Z2078,Z6514,Z2078,Z2078⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z7025,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z609,(R (R (R Z4346 u50 50) u91 91) u114 114),Z609,Z609⟩,⟨Z1579,(R (R Z5566 u50 50) u114 114),Z1579,Z1579⟩,⟨Z2409,Z6710,Z2409,Z2409⟩,⟨Z3352,(R Z7254 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4531 u50 50) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1759 u106 106) u114 114),(R Z5797 u107 107),(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨Z2629,(R Z6801 u68 68),Z2629,Z2629⟩,⟨Z3594,(R Z7448 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3831,(R Z7629 u44 44),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R Z4996 u50 50) u114 114),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1957,(R Z6218 u44 44),Z1957,Z1957⟩,⟨(R (R u56 Z2904 56) u64 64),Z6899,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4102,(R Z7778 u44 44),(R u1 Z392 1)⟩,⟨Z1355,(R (R Z5421 u91 91) u106 106),Z1355,Z1355⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z6559 u28 28),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7097 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z646,(R Z4387 u107 107),Z646,Z646⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5637,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2449 u107 107),(R Z6735 u68 68),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3413,Z7295,Z3413,Z3413⟩⟩,⟨⟨Z787,(R Z4590 u107 107),Z787,Z787⟩,⟨Z1794,Z5846,Z1794,Z1794⟩,⟨Z2658,(R Z6818 u68 68),Z2658,Z2658⟩,⟨Z3635,(R Z7497 u44 44),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3692,(R Z7557 u44 44),(R u65 Z22 65)⟩,⟨(R u1 Z827 1),(R (R Z4651 u50 50) u114 114),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1845,(R Z6001 u68 68),Z1845,Z1845⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R Z6847 u28 28) u68 68),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z302 7),Z3877,Z7709,(R u7 Z302 7)⟩,⟨(R u7 Z1132 7),(R (R Z5316 u90 90) u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),Z6358,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2961 121),(R Z6961 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4282 u90 90),(R Z7827 u44 44),(R u76 Z477 76)⟩,⟨Z1481,(R (R Z5472 u91 91) u106 106),Z1481,Z1481⟩,⟨(R Z2319 u46 46),Z6634,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3254,Z7156,Z3254,Z3254⟩⟩,⟨⟨Z687,Z4443,Z687,Z687⟩,⟨Z1657,(R (R Z5696 u50 50) u114 114),Z1657,Z1657⟩,⟨Z2491,(R Z6764 u68 68),Z2491,Z2491⟩,⟨Z3470,Z7365,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,(R Z7588 u28 28),(R u1 Z39 1)⟩,⟨(R u20 Z922 20),Z4702,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1871,Z6054,Z1871,Z1871⟩,⟨(R u56 Z2830 56),(R (R Z6865 u44 44) u68 68),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 Z326 71),(R Z3939 u107 107),(R Z7738 u28 28),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),(R Z5344 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u56 Z2042 56),Z6430,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u57 Z3031 57),(R Z6996 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4319 u91 91),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1554,Z5510,Z1554,Z1554⟩,⟨(R u126 Z2382 126),Z6682,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3317,(R Z7217 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z714 7),Z4487,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1701 65),(R Z5766 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6786 u68 68),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3564,Z7411,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3787,(R Z7608 u44 44),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z982 20),(R Z4961 u91 91),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1927,Z6138,Z1927,Z1927⟩,⟨(R u56 Z2881 56),Z6887,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u7 Z342 7),Z4078,(R (R Z7759 u28 28) u44 44),(R u7 Z342 7)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z5384 u50 50) u90 90) u107 107) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2082 u120 120),Z6530,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3105,Z7045,Z3105,Z3105⟩⟩,⟨⟨Z623,(R Z4362 u91 91),Z623,Z623⟩,⟨Z1588,(R (R Z5576 u50 50) u114 114),Z1588,Z1588⟩,⟨Z2423,(R Z6716 u68 68),Z2423,Z2423⟩,⟨Z3372,Z7267,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4554 u106 106) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5810 u107 107),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2640,(R Z6806 u68 68),Z2640,Z2640⟩,⟨Z3610,Z7459,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3839,(R Z7650 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u117 Z1064 117),Z5007,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1965,(R Z6254 u28 28),Z1965,Z1965⟩,⟨(R u57 Z2940 57),Z6908,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4118,(R Z7791 u44 44),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),(R Z5429 u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2207,(R Z6567 u28 28),Z2207,Z2207⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7105,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z651,Z4394,Z651,Z651⟩,⟨Z1635,Z5646,Z1635,Z1635⟩,⟨(R Z2453 u107 107),(R Z6741 u68 68),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3425,Z7302,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z795 76),(R Z4595 u107 107),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1815 u107 107),(R Z5875 u68 68),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2662,(R Z6830 u68 68),Z2662,Z2662⟩,⟨Z3647,Z7513,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,Z7520,(R u1 Z5 1)⟩,⟨Z800,(R Z4618 u107 107),Z800,Z800⟩,⟨Z1821,(R Z5962 u68 68),Z1821,Z1821⟩,⟨(R u56 Z2671 56),(R (R Z6835 u44 44) u68 68),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z269,Z3860,(R Z7690 u28 28),Z269⟩,⟨(R u86 Z1108 86),Z5029,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R Z1975 u118 118),Z6294,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2945 57),Z6920,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4259 u90 90),Z7803,(R u65 Z430 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5438 u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2213 u44 44),(R Z6586 u44 44),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u126 Z3206 126),(R Z7130 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z663,Z4419,Z663,Z663⟩,⟨Z1642,(R Z5664 u106 106),Z1642,Z1642⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6748 u68 68),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3443,Z7323,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3712,Z7569,(R u65 Z27 65)⟩,⟨(R u65 Z847 65),Z4671,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1852,(R (R Z6013 u44 44) u68 68),Z1852,Z1852⟩,⟨(R u117 Z2757 117),(R (R Z6852 u44 44) u68 68),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z308 7),Z3882,Z7716,(R u7 Z308 7)⟩,⟨(R u7 Z1143 7),(R (R Z5322 u90 90) u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2013 71),Z6390,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6973,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4292 u50 50) u90 90) u114 114),Z7846,(R Z514 u12 12)⟩,⟨(R Z1496 u125 125),(R (R Z5480 u91 91) u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2330,Z6646,Z2330,Z2330⟩,⟨(R Z3259 u125 125),Z7166,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z696,Z4450,Z696,Z696⟩,⟨(R u1 Z1668 1),(R (R (R Z5719 u50 50) u107 107) u114 114),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2500,(R Z6773 u68 68),Z2500,Z2500⟩,⟨Z3501,Z7378,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3754,(R (R Z7593 u28 28) u44 44),(R u1 Z44 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z4942 u90 90) u106 106),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1899,Z6081,Z1899,Z1899⟩,⟨Z2843,(R Z6872 u68 68),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z331 71),(R Z4062 u91 91),(R Z7743 u28 28),(R u71 Z331 71)⟩,⟨Z1182,(R (R Z5353 u90 90) u106 106),Z1182,Z1182⟩,⟨Z2058,Z6442,Z2058,Z2058⟩,⟨(R u121 Z3046 121),Z7016,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R (R Z4334 u91 91) u107 107),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1560,(R (R Z5526 u50 50) u114 114),Z1560,Z1560⟩,⟨(R Z2396 u106 106),(R Z6690 u44 44),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3328,Z7224,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z723 7),Z4510,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1714,(R Z5782 u106 106),Z1714,Z1714⟩,⟨Z2613,(R Z6791 u68 68),Z2613,Z2613⟩,⟨Z3572,(R Z7419 u44 44),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3824,Z7615,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u20 Z995 20) u28 28),Z4983,(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨Z1937,Z6183,Z1937,Z1937⟩,⟨(R u56 Z2890 56),Z6892,(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4087 u107 107),(R (R Z7764 u28 28) u44 44),(R u71 Z364 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z5403 u50 50) u90 90) u114 114),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u57 Z2099 57),(R Z6543 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3116,(R Z7078 u44 44),Z3116,Z3116⟩⟩,⟨⟨Z631,Z4374,Z631,Z631⟩,⟨(R Z1601 u91 91),Z5607,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2430,(R Z6724 u68 68),Z2430,Z2430⟩,⟨Z3380,Z7275,Z3380,Z3380⟩⟩,⟨⟨Z774,(R (R (R Z4566 u50 50) u106 106) u114 114),Z774,Z774⟩,⟨Z1773,(R (R Z5823 u50 50) u114 114),Z1773,Z1773⟩,⟨Z2646,(R Z6811 u68 68),Z2646,Z2646⟩,⟨Z3616,Z7471,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3670,(R (R Z7527 u28 28) u44 44),(R u1 Z14 1)⟩,⟨Z804,(R (R Z4628 u50 50) u114 114),Z804,Z804⟩,⟨Z1828,(R Z5978 u68 68),Z1828,Z1828⟩,⟨(R u20 Z2676 20),(R (R Z6840 u28 28) u68 68),(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨Z288,Z3864,(R Z7696 u28 28),Z288⟩,⟨(R u86 Z1119 86),Z5037,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u7 Z1984 7),Z6322,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2949 121),Z6927,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z447,(R Z4267 u90 90),Z7810,Z447⟩,⟨(R Z1470 u30 30),(R (R (R Z5448 u50 50) u91 91) u114 114),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u76 Z2288 76),Z6610,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3231,Z7147,Z3231,Z3231⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4427,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1649,(R Z5679 u107 107),Z1649,Z1649⟩,⟨Z2482,(R Z6756 u68 68),Z2482,Z2482⟩,⟨Z3451,Z7338,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3718,(R Z7578 u28 28),(R u65 Z31 65)⟩,⟨(R u65 Z854 65),(R (R Z4685 u50 50) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1861,(R Z6018 u68 68),Z1861,Z1861⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z6857 u68 68),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),Z3886,(R Z7727 u44 44),(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),(R Z5332 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2021 71),Z6407,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3018,Z6981,Z3018,Z3018⟩⟩,⟨⟨Z519,(R Z4307 u90 90),Z519,Z519⟩,⟨(R u126 Z1530 126),(R (R (R Z5488 u50 50) u91 91) u114 114),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2339,(R Z6658 u44 44),Z2339,Z2339⟩,⟨(R u126 Z3291 126),Z7179,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z702,Z4466,Z702,Z702⟩,⟨(R u1 Z1675 1),(R (R Z5738 u50 50) u114 114),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2504,(R Z6779 u68 68),Z2504,Z2504⟩,⟨Z3512,Z7389,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,Z7598,(R u65 Z68 65)⟩,⟨(R Z969 u91 91),(R Z4952 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1905 117),Z6094,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2864 117),(R (R Z6878 u44 44) u68 68),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z335 7),Z4067,(R Z7748 u28 28),(R u7 Z335 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R (R Z5367 u50 50) u90 90) u114 114),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2071,(R Z6494 u28 28),Z2071,Z2071⟩,⟨(R (R Z3092 u44 44) u64 64),Z7020,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R Z4340 u91 91),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨Z1569,(R (R (R Z5553 u50 50) u107 107) u114 114),Z1569,Z1569⟩,⟨Z2406,(R Z6698 u44 44),Z2406,Z2406⟩,⟨Z3339,(R Z7249 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z739 71),Z4527,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1735 u50 50),(R Z5791 u107 107),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2623,(R Z6797 u68 68),Z2623,Z2623⟩,⟨Z3589,Z7437,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z194,Z3828,Z7625,Z194⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z4993 u107 107),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z1951,Z6206,Z1951,Z1951⟩,⟨(R (R u56 Z2900 56) u64 64),Z6896,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R Z386 u68 68),(R (R Z4097 u50 50) u114 114),Z7769,(R Z386 u68 68)⟩,⟨(R Z1312 u28 28),(R Z5417 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R Z6554 u28 28) u44 44),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3120,Z7090,Z3120,Z3120⟩⟩,⟨⟨Z638,(R Z4383 u106 106),Z638,Z638⟩,⟨(R Z1605 u91 91),(R (R Z5626 u50 50) u114 114),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2441,(R Z6731 u68 68),Z2441,Z2441⟩,⟨Z3386,Z7285,Z3386,Z3386⟩⟩,⟨⟨Z782,(R Z4583 u106 106),Z782,Z782⟩,⟨Z1790,(R (R Z5838 u50 50) u114 114),Z1790,Z1790⟩,⟨Z2651,(R Z6815 u68 68),Z2651,Z2651⟩,⟨Z3620,(R Z7491 u28 28),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3689,Z7541,(R u65 Z19 65)⟩,⟨(R u1 Z817 1),Z4646,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1837,(R (R Z5990 u28 28) u68 68),Z1837,Z1837⟩,⟨(R u20 Z2686 20),(R (R (R Z6844 u28 28) u44 44) u68 68),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u86 Z292 86),Z3874,Z7705,(R u86 Z292 86)⟩,⟨(R (R u86 Z1127 86) u118 118),Z5050,(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨(R u7 Z1992 7),Z6337,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),Z6937,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4275 u90 90) u106 106),Z7817,(R Z461 u12 12)⟩,⟨Z1475,(R (R Z5465 u91 91) u106 106),Z1475,Z1475⟩,⟨Z2310,Z6623,Z2310,Z2310⟩,⟨Z3245,Z7153,Z3245,Z3245⟩⟩,⟨⟨Z684,Z4439,Z684,Z684⟩,⟨Z1654,(R (R Z5687 u50 50) u114 114),Z1654,Z1654⟩,⟨Z2487,(R (R Z6760 u44 44) u68 68),Z2487,Z2487⟩,⟨Z3456,(R Z7354 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,(R Z7584 u44 44),(R u1 Z36 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z4690 u50 50) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R Z1868 u68 68),Z6042,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6861 u68 68),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z3919,(R Z7734 u28 28),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),(R Z5341 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u56 Z2036 56),Z6418,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u57 Z3022 57),(R Z6993 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4315 u91 91),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u126 Z1542 126),(R (R (R Z5498 u50 50) u91 91) u114 114),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2346 u125 125),(R Z6675 u44 44),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u126 Z3303 126),Z7197,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4475 u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1695 65),(R (R Z5756 u106 106) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2521 57),(R (R Z6783 u28 28) u68 68),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3522,Z7400,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3764,Z7603,(R Z87 u68 68)⟩,⟨(R u20 Z976 20),(R Z4958 u91 91),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1919,Z6122,Z1919,Z1919⟩,⟨Z2869,Z6884,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z339 7),Z4074,(R Z7752 u28 28),(R u7 Z339 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5377 u90 90) u106 106),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2079 u120 120),(R Z6518 u44 44),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3102,Z7026,Z3102,Z3102⟩⟩,⟨⟨Z615,(R (R (R Z4347 u50 50) u91 91) u114 114),Z615,Z615⟩,⟨Z1581,Z5571,Z1581,Z1581⟩,⟨Z2411,(R Z6713 u68 68),Z2411,Z2411⟩,⟨Z3353,(R Z7255 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z746 71),Z4546,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1760 u106 106),(R (R (R Z5802 u50 50) u107 107) u114 114),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2632,(R (R Z6802 u44 44) u68 68),Z2632,Z2632⟩,⟨Z3595,(R Z7451 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3833,Z7630,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u86 Z1054 86),Z5000,(R u86 Z1054 86),(R u86 Z1054 86)⟩,⟨Z1959,(R Z6219 u44 44),Z1959,Z1959⟩,⟨(R u57 Z2936 57),Z6900,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4104,Z7780,(R u1 Z398 1)⟩,⟨Z1358,(R Z5424 u91 91),Z1358,Z1358⟩,⟨Z2200,(R Z6562 u28 28),Z2200,Z2200⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7100,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z647,Z4390,Z647,Z647⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5638 u50 50) u114 114),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2450 u107 107),(R Z6737 u68 68),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3415,Z7298,Z3415,Z3415⟩⟩,⟨⟨Z788,(R Z4591 u107 107),Z788,Z788⟩,⟨Z1797,(R (R Z5855 u50 50) u114 114),Z1797,Z1797⟩,⟨Z2659,(R (R Z6819 u28 28) u68 68),Z2659,Z2659⟩,⟨Z3642,Z7498,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3696,Z7559,(R u65 Z23 65)⟩,⟨(R u1 Z828 1),Z4654,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1846,(R Z6002 u68 68),Z1846,Z1846⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z6848 u68 68),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z304 7),Z3878,Z7710,(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5317 u90 90) u91 91) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),(R Z6362 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),Z6963,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4283 u90 90),(R Z7828 u44 44),(R (R Z491 u90 90) u106 106)⟩,⟨Z1485,(R (R Z5473 u91 91) u107 107),Z1485,Z1485⟩,⟨(R Z2320 u46 46),Z6635,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3255,Z7158,Z3255,Z3255⟩⟩,⟨⟨Z689,(R (R Z4445 u50 50) u114 114),Z689,Z689⟩,⟨Z1658,(R (R Z5697 u50 50) u114 114),Z1658,Z1658⟩,⟨Z2495,(R Z6766 u68 68),Z2495,Z2495⟩,⟨Z3471,Z7367,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3741,(R Z7589 u28 28),(R u1 Z40 1)⟩,⟨(R u20 Z926 20),Z4706,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1893,Z6058,Z1893,Z1893⟩,⟨(R u56 Z2832 56),(R Z6866 u68 68),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 Z327 71),Z3967,(R Z7739 u28 28),(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5346 u50 50) u90 90) u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u56 Z2044 56),Z6431,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z3032 57),(R Z6999 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4322 u91 91),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1555,Z5514,Z1555,Z1555⟩,⟨(R u126 Z2384 126),Z6683,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3319,Z7218,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4490 u50 50) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),(R (R (R Z5768 u50 50) u106 106) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),(R Z6787 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3566,Z7412,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3789,Z7609,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z983 20),(R Z4965 u91 91),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1928,Z6142,Z1928,Z1928⟩,⟨(R u56 Z2882 56),Z6888,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u7 Z343 7),Z4079,(R Z7760 u28 28),(R u7 Z343 7)⟩,⟨(R u57 Z1248 57),(R (R Z5385 u90 90) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,(R Z6537 u28 28),Z2083,Z2083⟩,⟨Z3106,Z7055,Z3106,Z3106⟩⟩,⟨⟨Z625,(R Z4366 u91 91),Z625,Z625⟩,⟨Z1589,Z5580,Z1589,Z1589⟩,⟨Z2425,(R Z6718 u68 68),Z2425,Z2425⟩,⟨Z3373,(R Z7268 u44 44),Z3373,Z3373⟩⟩,⟨⟨Z758,(R (R Z4555 u106 106) u107 107),Z758,Z758⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z5816 u107 107),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2642,(R Z6807 u68 68),Z2642,Z2642⟩,⟨Z3611,Z7460,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3840,Z7668,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1067 117),(R (R (R Z5015 u50 50) u106 106) u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1968,(R Z6255 u28 28),Z1968,Z1968⟩,⟨(R u57 Z2941 57),Z6914,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4119,(R Z7792 u44 44),(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),(R Z5432 u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2208,Z6570,Z2208,Z2208⟩,⟨(R u126 Z3200 126),Z7106,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z652,(R (R Z4399 u50 50) u114 114),Z652,Z652⟩,⟨Z1637,Z5652,Z1637,Z1637⟩,⟨Z2454,(R Z6743 u68 68),Z2454,Z2454⟩,⟨Z3427,Z7313,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z796 76),(R (R (R Z4598 u50 50) u107 107) u114 114),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1816 u107 107),Z5879,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2663,(R Z6831 u68 68),Z2663,Z2663⟩,⟨Z3651,Z7514,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3663,(R Z7522 u28 28),(R u1 Z7 1)⟩,⟨(R u76 Z801 76),(R Z4619 u107 107),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1822,(R Z5963 u68 68),Z1822,Z1822⟩,⟨(R u56 Z2672 56),(R Z6836 u68 68),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R Z270 u22 22),Z3861,(R Z7692 u28 28),(R Z270 u22 22)⟩,⟨(R u86 Z1113 86),(R (R Z5030 u50 50) u114 114),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R Z1976 u118 118),(R Z6310 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z2946 57),Z6923,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4260 u90 90),Z7806,(R u65 Z431 65)⟩,⟨Z1447,(R Z5441 u91 91),Z1447,Z1447⟩,⟨Z2285,(R Z6587 u44 44),Z2285,Z2285⟩,⟨(R u126 Z3209 126),(R Z7132 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4420,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1643,(R (R (R Z5666 u50 50) u106 106) u114 114),Z1643,Z1643⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6749 u68 68),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3445,Z7325,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3713,Z7572,(R u65 Z28 65)⟩,⟨(R u65 Z849 65),(R (R Z4674 u50 50) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1855,(R (R Z6014 u44 44) u68 68),Z1855,Z1855⟩,⟨(R u117 Z2758 117),(R Z6853 u68 68),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z309 7),Z3883,Z7717,(R u7 Z309 7)⟩,⟨(R u7 Z1145 7),(R (R Z5326 u90 90) u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2016 71),Z6394,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6975,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4294 u90 90),(R Z7850 u44 44),(R Z515 u12 12)⟩,⟨(R Z1497 u125 125),(R Z5481 u91 91),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2332,Z6650,Z2332,Z2332⟩,⟨(R Z3260 u125 125),(R Z7167 u44 44),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z699,Z4452,Z699,Z699⟩,⟨(R u1 Z1669 1),(R Z5723 u107 107),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2501,(R Z6774 u68 68),Z2501,Z2501⟩,⟨Z3503,(R Z7379 u44 44),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R Z7594 u28 28),(R u1 Z45 1)⟩,⟨(R Z966 u84 84),(R (R Z4943 u90 90) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u117 Z1900 117),Z6082,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2851 u53 53),(R (R Z6874 u44 44) u68 68),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4063 u91 91),(R (R Z7744 u28 28) u44 44),(R u71 Z332 71)⟩,⟨(R u20 Z1187 20),(R (R Z5354 u90 90) u107 107),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2061,Z6443,Z2061,Z2061⟩,⟨(R u121 Z3055 121),Z7017,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R (R Z4335 u91 91) u107 107),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1563,(R (R Z5536 u50 50) u114 114),Z1563,Z1563⟩,⟨Z2401,(R Z6691 u44 44),Z2401,Z2401⟩,⟨Z3333,Z7225,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z725 7),(R Z4515 u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1717,(R Z5788 u106 106),Z1717,Z1717⟩,⟨Z2616,(R Z6793 u68 68),Z2616,Z2616⟩,⟨Z3574,Z7420,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3825,Z7616,(R u20 Z157 20)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R Z4985 u50 50) u114 114),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1940,(R Z6194 u28 28),Z1940,Z1940⟩,⟨(R u56 Z2894 56),Z6893,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u71 Z368 71),Z4091,(R (R Z7765 u28 28) u44 44),(R u71 Z368 71)⟩,⟨Z1296,(R (R (R Z5406 u50 50) u90 90) u114 114),Z1296,Z1296⟩,⟨(R u121 Z2126 121),(R Z6549 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3117,Z7079,Z3117,Z3117⟩⟩,⟨⟨Z632,Z4378,Z632,Z632⟩,⟨(R Z1602 u91 91),(R (R (R Z5611 u50 50) u106 106) u114 114),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2431,(R Z6725 u68 68),Z2431,Z2431⟩,⟨Z3382,Z7276,Z3382,Z3382⟩⟩,⟨⟨Z778,(R (R (R Z4567 u50 50) u106 106) u114 114),Z778,Z778⟩,⟨Z1779,(R (R Z5826 u50 50) u114 114),Z1779,Z1779⟩,⟨Z2647,(R Z6812 u68 68),Z2647,Z2647⟩,⟨Z3617,(R Z7479 u44 44),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3671,(R Z7529 u28 28),(R u1 Z15 1)⟩,⟨Z808,Z4630,Z808,Z808⟩,⟨Z1830,(R Z5979 u68 68),Z1830,Z1830⟩,⟨(R u56 Z2683 56),(R (R Z6841 u28 28) u68 68),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u86 Z289 86),Z3866,Z7698,(R u86 Z289 86)⟩,⟨(R (R u86 Z1124 86) u118 118),(R (R Z5042 u50 50) u114 114),(R (R u86 Z1124 86) u118 118),(R (R u86 Z1124 86) u118 118)⟩,⟨(R u7 Z1986 7),Z6329,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2951 121),Z6929,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z450,(R Z4270 u90 90),(R Z7812 u44 44),Z450⟩,⟨(R Z1471 u30 30),(R Z5453 u91 91),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z6614 u44 44),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R Z3232 u64 64),(R Z7148 u44 44),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z679,(R Z4431 u106 106),Z679,Z679⟩,⟨Z1650,(R (R Z5681 u50 50) u114 114),Z1650,Z1650⟩,⟨Z2484,(R Z6757 u68 68),Z2484,Z2484⟩,⟨Z3452,Z7340,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,Z7579,(R u65 Z32 65)⟩,⟨Z859,(R (R Z4686 u50 50) u114 114),Z859,Z859⟩,⟨Z1865,(R Z6022 u68 68),Z1865,Z1865⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z6858 u68 68),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z3899,(R Z7728 u44 44),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5334 u50 50) u90 90) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2022 71),(R Z6409 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3019 57),Z6984,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4310 u90 90),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u126 (R u86 Z1535 86) 126),(R Z5493 u91 91),(R u126 (R u86 Z1535 86) 126),(R u126 (R u86 Z1535 86) 126)⟩,⟨(R Z2342 u125 125),Z6661,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u126 Z3293 126),Z7185,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z703,Z4467,Z703,Z703⟩,⟨(R u65 Z1689 65),(R (R Z5741 u50 50) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2505,(R Z6780 u68 68),Z2505,Z2505⟩,⟨Z3517,Z7390,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3760,Z7599,(R u65 Z69 65)⟩,⟨(R u20 Z971 20),(R Z4953 u91 91),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u117 Z1909 117),Z6098,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2865 117),(R (R Z6879 u44 44) u68 68),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u7 Z336 7),Z4068,(R Z7749 u28 28),(R u7 Z336 7)⟩,⟨(R u56 Z1202 56),(R Z5372 u90 90),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2074,Z6502,Z2074,Z2074⟩,⟨(R (R Z3093 u28 28) u64 64),Z7021,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R Z4342 u91 91),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1577,(R (R Z5560 u50 50) u114 114),Z1577,Z1577⟩,⟨Z2407,(R Z6699 u44 44),Z2407,Z2407⟩,⟨Z3341,(R Z7250 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4529 u50 50) u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1739,(R Z5794 u107 107),Z1739,Z1739⟩,⟨Z2625,(R Z6799 u68 68),Z2625,Z2625⟩,⟨Z3591,(R Z7445 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3829,(R Z7627 u44 44),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1049 u53 53),Z4994,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1952,Z6213,Z1952,Z1952⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z6897 u44 44),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨Z387,(R (R Z4098 u50 50) u114 114),Z7773,Z387⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5418 u91 91),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z6555 u28 28) u44 44),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3121,Z7095,Z3121,Z3121⟩⟩,⟨⟨Z641,(R Z4384 u106 106),Z641,Z641⟩,⟨Z1606,Z5630,Z1606,Z1606⟩,⟨Z2443,(R Z6733 u68 68),Z2443,Z2443⟩,⟨Z3388,(R Z7287 u44 44),Z3388,Z3388⟩⟩,⟨⟨(R Z783 u12 12),(R Z4586 u106 106),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1791,(R (R Z5841 u50 50) u114 114),Z1791,Z1791⟩,⟨Z2655,(R Z6816 u68 68),Z2655,Z2655⟩,⟨Z3632,Z7494,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3690,Z7547,(R u65 Z20 65)⟩,⟨(R u1 Z823 1),Z4647,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1839 u44 44),(R Z5994 u68 68),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2700,(R (R Z6845 u28 28) u68 68),Z2700,Z2700⟩⟩,⟨⟨(R u86 Z293 86),Z3875,Z7707,(R u86 Z293 86)⟩,⟨(R (R u86 Z1128 86) u118 118),(R (R Z5313 u90 90) u91 91),(R (R u86 Z1128 86) u118 118),(R (R u86 Z1128 86) u118 118)⟩,⟨(R u7 Z1993 7),Z6342,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2956 121),Z6939,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4278 u90 90) u107 107),(R Z7823 u44 44),(R Z462 u12 12)⟩,⟨Z1476,(R (R (R (R Z5467 u50 50) u91 91) u106 106) u114 114),Z1476,Z1476⟩,⟨(R Z2316 u46 46),Z6626,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3246,(R Z7154 u44 44),Z3246,Z3246⟩⟩,⟨⟨Z685,Z4440,Z685,Z685⟩,⟨Z1655,Z5691,Z1655,Z1655⟩,⟨Z2488,(R Z6761 u68 68),Z2488,Z2488⟩,⟨Z3458,(R Z7355 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3737,Z7585,(R u1 Z37 1)⟩,⟨Z917,(R (R Z4691 u50 50) u114 114),Z917,Z917⟩,⟨(R Z1869 u68 68),Z6046,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6863 u68 68),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 Z324 71),Z3931,(R Z7736 u28 28),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),(R (R Z5342 u90 90) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u56 Z2038 56),Z6422,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u57 Z3029 57),(R Z6994 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4316 u91 91),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u126 (R u86 Z1546 86) 126),(R Z5502 u91 91),(R u126 (R u86 Z1546 86) 126),(R u126 (R u86 Z1546 86) 126)⟩,⟨(R Z2347 u125 125),Z6677,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u126 Z3306 126),Z7199,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4478 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1698 65),(R (R Z5759 u106 106) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2522 57),(R Z6784 u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3524,Z7404,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z88,Z3767,Z7605,Z88⟩,⟨(R u20 Z977 20),(R Z4959 u91 91),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1924,(R Z6130 u28 28),Z1924,Z1924⟩,⟨(R Z2876 u120 120),Z6885,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u7 Z340 7),Z4075,(R Z7753 u28 28),(R u7 Z340 7)⟩,⟨Z1235,(R (R Z5380 u90 90) u106 106),Z1235,Z1235⟩,⟨(R Z2080 u120 120),Z6521,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3103,(R Z7031 u44 44),Z3103,Z3103⟩⟩,⟨⟨Z620,(R Z4350 u91 91),Z620,Z620⟩,⟨Z1582,(R (R Z5572 u50 50) u114 114),Z1582,Z1582⟩,⟨Z2413,(R Z6714 u68 68),Z2413,Z2413⟩,⟨Z3355,(R Z7261 u44 44),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z748 71),Z4547,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1761 u114 114),(R (R (R Z5805 u50 50) u107 107) u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2635,(R Z6803 u68 68),Z2635,Z2635⟩,⟨Z3596,Z7454,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3835,Z7636,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5005,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1961,Z6226,Z1961,Z1961⟩,⟨(R u57 Z2938 57),Z6901,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4114,(R Z7787 u44 44),(R u65 Z415 65)⟩,⟨Z1361,(R (R (R Z5425 u50 50) u91 91) u114 114),Z1361,Z1361⟩,⟨Z2202,(R Z6563 u28 28),Z2202,Z2202⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7102,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z649,Z4391,Z649,Z649⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5641 u50 50) u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2451,(R (R Z6738 u28 28) u68 68),Z2451,Z2451⟩,⟨Z3422,Z7300,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z790 76),(R Z4592 u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1813 u107 107),(R (R Z5856 u50 50) u114 114),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2660,(R Z6823 u68 68),Z2660,Z2660⟩,⟨Z3644,Z7499,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3707,(R Z7561 u44 44),(R u65 Z24 65)⟩,⟨(R u65 Z840 65),Z4666,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1847,(R Z6003 u68 68),Z1847,Z1847⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z6849 u68 68),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R u7 Z305 7),Z3879,Z7712,(R u7 Z305 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5318 u90 90) u91 91) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2007 71),Z6374,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2963 121),Z6964,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z493,(R (R (R Z4289 u50 50) u90 90) u114 114),Z7835,Z493⟩,⟨Z1487,(R (R (R (R Z5475 u50 50) u91 91) u107 107) u114 114),Z1487,Z1487⟩,⟨Z2321,(R Z6638 u44 44),Z2321,Z2321⟩,⟨Z3256,(R Z7163 u44 44),Z3256,Z3256⟩⟩,⟨⟨Z692,(R (R Z4446 u50 50) u114 114),Z692,Z692⟩,⟨Z1659,Z5700,Z1659,Z1659⟩,⟨Z2497,(R (R Z6769 u28 28) u68 68),Z2497,Z2497⟩,⟨Z3472,Z7370,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3750,(R Z7590 u28 28),(R u1 Z41 1)⟩,⟨Z928,Z4708,Z928,Z928⟩,⟨(R Z1894 u53 53),(R Z6062 u28 28),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u56 Z2833 56),(R Z6867 u68 68),(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4058 u90 90),(R Z7740 u28 28),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),(R Z5347 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u56 Z2047 56),(R Z6434 u44 44),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u57 Z3033 57),Z7002,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4326 u91 91),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1556,(R (R Z5515 u50 50) u114 114),Z1556,Z1556⟩,⟨(R u126 Z2388 126),Z6685,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3321,Z7220,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4492 u50 50) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),(R (R (R Z5774 u50 50) u106 106) u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),(R Z6788 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3568,(R Z7413 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3820,Z7610,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z986 20),Z4966,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1930,Z6149,Z1930,Z1930⟩,⟨(R u56 Z2884 56),Z6889,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4082 u106 106),(R Z7761 u28 28),(R u7 Z344 7)⟩,⟨(R u57 Z1250 57),(R (R (R Z5391 u50 50) u90 90) u114 114),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2086 57),(R Z6538 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3107,Z7059,Z3107,Z3107⟩⟩,⟨⟨Z626,(R Z4367 u91 91),Z626,Z626⟩,⟨Z1594,Z5586,Z1594,Z1594⟩,⟨Z2426,(R Z6719 u68 68),Z2426,Z2426⟩,⟨Z3375,Z7270,Z3375,Z3375⟩⟩,⟨⟨Z762,(R Z4558 u106 106),Z762,Z762⟩,⟨Z1765,(R (R Z5817 u50 50) u114 114),Z1765,Z1765⟩,⟨Z2643,(R (R Z6808 u28 28) u68 68),Z2643,Z2643⟩,⟨Z3613,Z7461,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z247,Z3854,Z7679,Z247⟩,⟨(R u86 Z1103 86),(R Z5016 u106 106),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R Z1971 u118 118),Z6266,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z2942 57),Z6915,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4254 u90 90) u91 91),Z7798,(R u65 Z424 65)⟩,⟨(R Z1365 u28 28),(R Z5435 u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2209,Z6574,Z2209,Z2209⟩,⟨(R u126 Z3202 126),Z7121,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z653,Z4402,Z653,Z653⟩,⟨Z1638,(R (R Z5657 u50 50) u114 114),Z1638,Z1638⟩,⟨Z2463,(R (R Z6744 u44 44) u68 68),Z2463,Z2463⟩,⟨Z3428,Z7315,Z3428,Z3428⟩⟩,⟨⟨(R u76 Z797 76),(R Z4602 u107 107),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1817 u107 107),(R Z5915 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2664,(R Z6832 u68 68),Z2664,Z2664⟩,⟨Z3653,Z7515,Z3653,Z3653⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3665,(R Z7524 u28 28),(R u1 Z12 1)⟩,⟨(R u76 Z802 76),Z4623,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1824,(R Z5970 u68 68),Z1824,Z1824⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z6837 u68 68),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩⟩,⟨⟨(R u86 Z285 86),Z3862,(R (R Z7693 u28 28) u44 44),(R u86 Z285 86)⟩,⟨(R u86 Z1114 86),Z5034,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1977,(R Z6311 u28 28),Z1977,Z1977⟩,⟨(R u57 Z2947 57),Z6925,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z436,(R Z4263 u90 90),(R Z7808 u44 44),Z436⟩,⟨Z1461,(R (R Z5445 u91 91) u107 107),Z1461,Z1461⟩,⟨(R u76 Z2286 76),Z6594,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7135 u28 28),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4422,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1644,(R (R (R Z5674 u50 50) u107 107) u114 114),Z1644,Z1644⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6751 u68 68),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3446,Z7326,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3715,(R Z7574 u44 44),(R u65 Z29 65)⟩,⟨(R u65 Z851 65),(R (R Z4675 u50 50) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1856,(R (R Z6015 u44 44) u68 68),Z1856,Z1856⟩,⟨(R u117 Z2761 117),(R Z6854 u68 68),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z316 7),Z3884,(R Z7723 u44 44),(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),(R Z5327 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),Z6398,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6976,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4296 u90 90),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1498 u125 125),(R (R (R Z5482 u50 50) u91 91) u114 114),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2334,Z6653,Z2334,Z2334⟩,⟨(R Z3261 u125 125),Z7173,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z700,Z4462,Z700,Z700⟩,⟨(R u1 Z1672 1),(R (R Z5726 u50 50) u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2502,(R (R Z6775 u44 44) u68 68),Z2502,Z2502⟩,⟨Z3505,Z7383,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3757,(R Z7595 u28 28),(R u65 Z66 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R Z4946 u50 50) u90 90) u114 114),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1902,(R Z6086 u44 44),Z1902,Z1902⟩,⟨(R u117 Z2862 117),(R Z6875 u68 68),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4064 u91 91),(R Z7745 u28 28),(R u71 Z333 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z5355 u90 90),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2067,Z6446,Z2067,Z2067⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z7018 u44 44),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4338 u91 91),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1564,(R (R (R Z5545 u50 50) u106 106) u114 114),Z1564,Z1564⟩,⟨Z2402,(R Z6694 u44 44),Z2402,Z2402⟩,⟨Z3335,(R Z7244 u44 44),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z733 71),(R Z4519 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1723,(R Z5789 u107 107),Z1723,Z1723⟩,⟨Z2619,(R Z6795 u68 68),Z2619,Z2619⟩,⟨Z3575,Z7421,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3826,(R Z7623 u44 44),(R u20 Z160 20)⟩,⟨Z1023,Z4986,Z1023,Z1023⟩,⟨(R Z1946 u46 46),(R Z6195 u28 28),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u56 Z2897 56),Z6894,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u71 Z369 71),Z4094,(R Z7766 u28 28),(R u71 Z369 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5407 u50 50) u90 90) u114 114),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 Z2128 121),(R Z6550 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3118,Z7082,Z3118,Z3118⟩⟩,⟨⟨Z635,Z4379,Z635,Z635⟩,⟨Z1603,(R Z5616 u106 106),Z1603,Z1603⟩,⟨Z2435,(R (R Z6727 u44 44) u68 68),Z2435,Z2435⟩,⟨Z3384,(R Z7283 u44 44),Z3384,Z3384⟩⟩,⟨⟨(R Z779 u12 12),(R Z4570 u106 106),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1787,(R (R Z5827 u50 50) u114 114),Z1787,Z1787⟩,⟨Z2648,(R Z6813 u68 68),Z2648,Z2648⟩,⟨Z3618,(R Z7484 u44 44),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3672,(R Z7530 u28 28),(R u1 Z16 1)⟩,⟨Z811,Z4642,Z811,Z811⟩,⟨Z1831,(R Z5982 u68 68),Z1831,Z1831⟩,⟨(R u56 (R u20 Z2684 20) 56),(R (R Z6842 u28 28) u68 68),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨(R u86 Z290 86),Z3868,(R Z7701 u44 44),(R u86 Z290 86)⟩,⟨(R (R u86 Z1125 86) u118 118),(R (R Z5045 u50 50) u114 114),(R (R u86 Z1125 86) u118 118),(R (R u86 Z1125 86) u118 118)⟩,⟨(R u7 Z1987 7),Z6330,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2952 121),Z6931,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z459,(R Z4271 u90 90),(R Z7813 u44 44),Z459⟩,⟨(R Z1472 u30 30),(R (R (R Z5458 u50 50) u91 91) u114 114),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2295,(R Z6615 u44 44),Z2295,Z2295⟩,⟨(R Z3233 u64 64),Z7149,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z680,(R Z4434 u107 107),Z680,Z680⟩,⟨Z1652,Z5682,Z1652,Z1652⟩,⟨Z2485,(R Z6758 u68 68),Z2485,Z2485⟩,⟨Z3454,Z7346,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3722,Z7581,(R u65 Z33 65)⟩,⟨Z864,(R (R Z4687 u50 50) u114 114),Z864,Z864⟩,⟨(R Z1866 u68 68),(R Z6026 u68 68),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z6859 u44 44) u68 68),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R Z3911 u90 90),Z7732,(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),(R Z5335 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2023 71),(R Z6410 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3020 57),Z6985,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4311 u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u126 Z1536 126),(R (R (R Z5494 u50 50) u91 91) u114 114),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2344 u125 125),Z6666,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u126 Z3294 126),Z7193,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z704,Z4471,Z704,Z704⟩,⟨(R u65 Z1692 65),(R (R Z5742 u50 50) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2506,(R Z6781 u68 68),Z2506,Z2506⟩,⟨Z3519,Z7391,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3762,(R Z7601 u44 44),(R u65 Z70 65)⟩,⟨(R u20 Z973 20),(R (R Z4956 u91 91) u106 106),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u117 Z1911 117),Z6118,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2866 117),(R Z6881 u68 68),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u7 Z337 7),Z4071,(R (R Z7750 u28 28) u44 44),(R u7 Z337 7)⟩,⟨(R u86 Z1210 86),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨(R Z2077 u120 120),Z6506,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7024,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z599,(R Z4343 u91 91),Z599,Z599⟩,⟨Z1578,Z5564,Z1578,Z1578⟩,⟨Z2408,Z6702,Z2408,Z2408⟩,⟨Z3351,(R Z7252 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4530 u50 50) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1751,(R (R (R Z5796 u50 50) u107 107) u114 114),Z1751,Z1751⟩,⟨Z2626,(R Z6800 u68 68),Z2626,Z2626⟩,⟨Z3593,(R Z7446 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3830,(R Z7628 u44 44),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u86 Z1051 86),Z4995,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1954,Z6214,Z1954,Z1954⟩,⟨(R (R u56 Z2903 56) u64 64),Z6898,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4099 u50 50) u114 114),Z7777,(R u1 Z389 1)⟩,⟨Z1353,(R Z5420 u91 91),Z1353,Z1353⟩,⟨(R Z2161 u46 46),(R Z6558 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3123,Z7096,Z3123,Z3123⟩⟩,⟨⟨Z644,(R Z4386 u107 107),Z644,Z644⟩,⟨Z1614,(R (R Z5632 u50 50) u114 114),Z1614,Z1614⟩,⟨(R Z2448 u107 107),(R Z6734 u68 68),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3390,Z7294,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z785 76),(R Z4587 u106 106),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1792,(R (R Z5842 u50 50) u114 114),Z1792,Z1792⟩,⟨Z2656,(R Z6817 u68 68),Z2656,Z2656⟩,⟨Z3633,Z7496,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R Z7548 u44 44),(R u65 Z21 65)⟩,⟨(R u1 Z825 1),(R (R Z4650 u50 50) u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1843 u44 44),(R Z5998 u68 68),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R (R Z2713 u114 114) u120 120),(R (R Z6846 u28 28) u68 68),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨Z295,Z3876,(R Z7708 u44 44),Z295⟩,⟨Z1129,(R (R Z5314 u90 90) u91 91),Z1129,Z1129⟩,⟨(R u7 Z1995 7),Z6350,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2957 121),Z6959,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4279 u90 90) u107 107),Z7825,(R u76 Z467 76)⟩,⟨Z1479,(R (R Z5468 u91 91) u106 106),Z1479,Z1479⟩,⟨(R Z2318 u46 46),Z6633,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3247,Z7155,Z3247,Z3247⟩⟩,⟨⟨Z686,Z4442,Z686,Z686⟩,⟨Z1656,(R (R Z5693 u50 50) u114 114),Z1656,Z1656⟩,⟨Z2489,(R Z6762 u68 68),Z2489,Z2489⟩,⟨Z3469,(R Z7357 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3738,Z7586,(R u1 Z38 1)⟩,⟨(R u20 Z919 20),(R (R Z4692 u50 50) u114 114),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R Z1870 u68 68),Z6050,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2825,(R Z6864 u68 68),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z325 71),(R Z3935 u106 106),(R (R Z7737 u28 28) u44 44),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),(R (R Z5343 u90 90) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2041,Z6426,Z2041,Z2041⟩,⟨(R u57 Z3030 57),(R Z6995 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4318 u91 91),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1553,(R Z5508 u91 91),Z1553,Z1553⟩,⟨(R u126 Z2377 126),Z6681,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R Z3315 u120 120),Z7200,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u7 Z713 7),Z4486,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1700 65),(R (R (R Z5762 u50 50) u106 106) u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2530 u50 50) u53 53),(R Z6785 u68 68),(R (R Z2530 u50 50) u53 53),(R (R Z2530 u50 50) u53 53)⟩,⟨Z3563,Z7409,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3784,Z7607,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z980 20),(R (R (R Z4960 u50 50) u91 91) u114 114),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1925,(R Z6131 u28 28),Z1925,Z1925⟩,⟨(R u56 Z2879 56),Z6886,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u7 Z341 7),Z4076,(R Z7754 u28 28),(R u7 Z341 7)⟩,⟨(R u57 Z1239 57),(R (R Z5382 u90 90) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2081 u120 120),Z6526,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3104,Z7035,Z3104,Z3104⟩⟩,⟨⟨Z621,(R Z4352 u91 91),Z621,Z621⟩,⟨Z1583,(R (R Z5575 u50 50) u114 114),Z1583,Z1583⟩,⟨Z2415,(R Z6715 u68 68),Z2415,Z2415⟩,⟨Z3359,Z7262,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z749 71),Z4551,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R (R Z5806 u50 50) u107 107) u114 114),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2638,(R Z6804 u68 68),Z2638,Z2638⟩,⟨Z3609,(R Z7457 u44 44),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3837,(R Z7647 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z5006 u50 50) u114 114),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1963,Z6245,Z1963,Z1963⟩,⟨(R u57 Z2939 57),Z6905,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4115,Z7789,(R u65 Z418 65)⟩,⟨(R Z1362 u28 28),(R Z5426 u91 91),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2204,(R Z6566 u28 28),Z2204,Z2204⟩,⟨(R u62 Z3181 62),Z7104,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z650,Z4392,Z650,Z650⟩,⟨Z1633,(R (R Z5642 u50 50) u114 114),Z1633,Z1633⟩,⟨(R Z2452 u107 107),(R Z6740 u68 68),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3424,Z7301,Z3424,Z3424⟩⟩,⟨⟨(R u76 Z791 76),(R Z4594 u107 107),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1814,(R (R Z5862 u50 50) u114 114),Z1814,Z1814⟩,⟨Z2661,(R (R Z6829 u28 28) u68 68),Z2661,Z2661⟩,⟨Z3645,(R Z7512 u28 28),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,Z7564,(R u65 Z25 65)⟩,⟨(R u65 Z843 65),Z4667,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1849,(R Z6006 u68 68),Z1849,Z1849⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6850 u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z306 7),Z3880,Z7713,(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),(R (R Z5319 u90 90) u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2010 71),Z6382,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6965,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z509,(R (R (R Z4290 u50 50) u90 90) u114 114),(R Z7843 u44 44),Z509⟩,⟨Z1490,(R (R Z5476 u91 91) u107 107),Z1490,Z1490⟩,⟨Z2323,(R Z6639 u44 44),Z2323,Z2323⟩,⟨Z3257,Z7164,Z3257,Z3257⟩⟩,⟨⟨Z693,(R (R Z4447 u50 50) u114 114),Z693,Z693⟩,⟨(R u1 Z1663 1),(R (R (R Z5711 u50 50) u106 106) u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2498,(R Z6771 u68 68),Z2498,Z2498⟩,⟨Z3475,Z7372,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3752,(R Z7591 u28 28),(R u1 Z42 1)⟩,⟨Z943,Z4730,Z943,Z943⟩,⟨(R Z1895 u53 53),Z6074,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u56 Z2834 56),(R Z6869 u68 68),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4059 u90 90),(R Z7741 u28 28),(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),(R Z5351 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2052,(R Z6435 u44 44),Z2052,Z2052⟩,⟨(R u57 Z3034 57),Z7006,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4330 u91 91) u106 106),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1557,Z5516,Z1557,Z1557⟩,⟨(R u126 Z2390 126),Z6686,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3323,Z7222,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z720 7),Z4494,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,(R (R (R Z5777 u50 50) u106 106) u114 114),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6789 u44 44) u68 68),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3569,Z7416,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3821,Z7613,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z989 20),(R (R Z4973 u50 50) u114 114),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1931,Z6150,Z1931,Z1931⟩,⟨(R u56 Z2885 56),Z6890,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4083 u106 106),(R Z7762 u28 28),(R u71 Z362 71)⟩,⟨(R u121 Z1279 121),(R Z5395 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2089 57),(R Z6539 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3114,Z7069,Z3114,Z3114⟩⟩,⟨⟨Z628,Z4371,Z628,Z628⟩,⟨Z1595,(R (R Z5592 u50 50) u114 114),Z1595,Z1595⟩,⟨Z2427,(R Z6720 u68 68),Z2427,Z2427⟩,⟨Z3376,Z7273,Z3376,Z3376⟩⟩,⟨⟨Z768,(R Z4559 u106 106),Z768,Z768⟩,⟨Z1770,Z5818,Z1770,Z1770⟩,⟨Z2644,(R Z6809 u68 68),Z2644,Z2644⟩,⟨Z3614,Z7466,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z262,Z3858,(R Z7688 u28 28),Z262⟩,⟨(R u86 Z1105 86),(R (R (R Z5023 u50 50) u107 107) u114 114),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R Z1973 u118 118),Z6273,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2943 57),Z6916,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4255 u90 90) u91 91),(R Z7799 u44 44),(R u65 Z427 65)⟩,⟨(R Z1366 u28 28),(R Z5436 u91 91),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2210 u44 44),Z6581,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3203 126),Z7123,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z654,Z4414,Z654,Z654⟩,⟨Z1639,Z5661,Z1639,Z1639⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6745 u68 68),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3430,Z7320,Z3430,Z3430⟩⟩,⟨⟨Z798,(R Z4614 u107 107),Z798,Z798⟩,⟨Z1818,(R Z5954 u68 68),Z1818,Z1818⟩,⟨Z2665,(R Z6833 u68 68),Z2665,Z2665⟩,⟨Z3654,Z7517,Z3654,Z3654⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39728 ok39728)
