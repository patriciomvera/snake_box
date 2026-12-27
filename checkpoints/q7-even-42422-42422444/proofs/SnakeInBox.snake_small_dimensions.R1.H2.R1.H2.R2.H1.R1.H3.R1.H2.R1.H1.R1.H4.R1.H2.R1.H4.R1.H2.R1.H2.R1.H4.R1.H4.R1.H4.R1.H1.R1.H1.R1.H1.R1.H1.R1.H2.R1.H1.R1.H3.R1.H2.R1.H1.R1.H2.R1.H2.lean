import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s39543 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522869) (lf 8560036922513145774088) (lf 90117)) (node (lf 12819095707) (lf 136348770959444) (lf 972886381498515482) (lf 12819095707)) (node (lf 15235375299) (lf 112155823800372) (lf 15235375299) (lf 15235375299)) (node (lf 9003074083391570215076) (lf 1130507970007253012) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 79791760605864921497911300) (lf 3391845) (lf 6125012663782550487052) (lf 79791760605864921497911300)) (node (lf 56628003282983) (lf 8264979100320919928860) (lf 1044949473765949476) (lf 56628003282983)) (node (lf 128106595131529) (lf 900825484362317888) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676909) (lf 1130531060557086752) (lf 15906676909) (lf 15906676909))) (node (node (lf 139273) (lf 981870486713761803) (lf 936831195797438484) (lf 139273)) (node (lf 4228243495) (lf 1116994970222805032) (lf 127557845844072) (lf 4228243495)) (node (lf 14966972615) (lf 9150611993433217990732) (lf 14966972615) (lf 14966972615)) (node (lf 2023655) (lf 134704671473726) (lf 2023655) (lf 2023655))) (node (node (lf 972865490509791368) (lf 126452897726516) (lf 8191075027137100775446) (lf 972865490509791368)) (node (lf 1414164371814629402) (lf 7379562415175108132908) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6510338127) (lf 1130485978969063432) (lf 6510338127) (lf 6510338127)) (node (lf 3326217) (lf 7305541231908302716936) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335429) (lf 3522881) (lf 1044936277747367944) (lf 1335429)) (node (lf 10805829789) (lf 1117012562409111563) (lf 936839992695898144) (lf 10805829789)) (node (lf 125907840311429) (lf 123151745466420) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805324288199) (lf 1103486372377247766) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 42333143932933) (lf 3285391) (lf 828752500785184780) (lf 42333143932933)) (node (lf 7046766629) (lf 1116978477548601372) (lf 8191237165519779430438) (lf 7046766629)) (node (lf 120410416455883) (lf 8412697187890150195264) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040902830) (lf 1130534359360454692) (lf 16040902830) (lf 16040902830))) (node (node (lf 12013707411) (lf 9060384808) (lf 828753600833699860) (lf 12013707411)) (node (lf 368681) (lf 1035937872303685672) (lf 972888583474593862) (lf 368681)) (node (lf 6107603027) (lf 123152416637012) (lf 6107603027) (lf 6107603027)) (node (lf 2056411) (lf 114362497802310) (lf 2056411) (lf 2056411))) (node (node (lf 120409073885339) (lf 1026922978950807610) (lf 114361558548502) (lf 120409073885339)) (node (lf 12685107373) (lf 8412634126500250615852) (lf 12685107373) (lf 12685107373)) (node (lf 193520556818464) (lf 1130512367248523272) (lf 193520556818464) (lf 193520556818464)) (node (lf 3227927) (lf 8781316786604770230280) (lf 3227927) (lf 3227927)))) (node (node (node (lf 2483101701) (lf 3293515) (lf 999913475613114376) (lf 2483101701)) (node (lf 6644080675) (lf 1117019160754192486) (lf 7305793446681575456800) (lf 6644080675)) (node (lf 98530627489893313900199942) (lf 126450951569460) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755045) (lf 1130493676758532122) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7527046286980976582794) (lf 3187075) (lf 972870987395973132) (lf 7527046286980976582794)) (node (lf 6862972516324592599178) (lf 9150620974244193681436) (lf 1071957877793341482) (lf 6862972516324592599178)) (node (lf 114912724082829) (lf 1035937872303784008) (lf 114912724082829) (lf 114912724082829)) (node (lf 13651122103079349665842) (lf 1130534359494672422) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10537312403) (lf 94561490010123) (lf 936856484565254164) (lf 10537312403)) (node (lf 12550824083) (lf 125351037157416) (lf 1071984269159415912) (lf 12550824083)) (node (lf 15101272265) (lf 126450951569494) (lf 15101272265) (lf 15101272265)) (node (lf 1810621) (lf 1103509465611436106) (lf 1810621) (lf 1810621))) (node (node (lf 1279039888305586188) (lf 1008911876090232843) (lf 999913476552638486) (lf 1279039888305586188)) (node (lf 12953575583) (lf 981879283881033772) (lf 12953575583) (lf 12953575583)) (node (lf 8302034753247350751392) (lf 1130488178260787212) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3178785) (lf 7231817306008113594376) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221798021) (lf 3359067) (lf 7231790286609372577804) (lf 13221798021)) (node (lf 1351717) (lf 7084324429206577840156) (lf 1071975469308297248) (lf 1351717)) (node (lf 1477237857281687620) (lf 1116994970223018042) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 128108608659657) (lf 1130494776672829472) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1695889) (lf 105562176487435) (lf 936857583540027404) (lf 1695889)) (node (lf 103915460010125) (lf 112155286732840) (lf 999906881764573252) (lf 103915460010125)) (node (lf 8707854107422429315212) (lf 9150611991234194735176) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224480056518695862450) (lf 138002266783818) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416458903) (lf 1116987274916986924) (lf 1044953870738718740) (lf 12416458903)) (node (lf 855785096216887446) (lf 1117019159478976552) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 120410684874907) (lf 9150621013826612281444) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195139) (lf 138004682965102) (lf 3195139) (lf 3195139))) (node (node (lf 1302559) (lf 112159246417996) (lf 936839992293244954) (lf 1302559)) (node (lf 1153027620231119008) (lf 918839882200645684) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1876069) (lf 999876090942701580) (lf 1876069) (lf 1876069)) (node (lf 3244331) (lf 8560009900915381501960) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 286727) (lf 3473723) (lf 7305676339897124077576) (lf 286727)) (node (lf 14966841503) (lf 123151745466379) (lf 1044949473094860826) (lf 14966841503)) (node (lf 46734412128323) (lf 1026932871938015284) (lf 46734412128323) (lf 46734412128323)) (node (lf 61029942616103) (lf 1103509461987557396) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 900799099506311300) (lf 3539301) (lf 7305604284502109274124) (lf 900799099506311300)) (node (lf 10847144907794660253702) (lf 8043645193033766928412) (lf 882806693175001126) (lf 10847144907794660253702)) (node (lf 128107668906121) (lf 9150503900445091135552) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449960551) (lf 1130496975964553252) (lf 7449960551) (lf 7449960551))) (node (node (lf 14026940557) (lf 94560953106439) (lf 828747003763834900) (lf 14026940557)) (node (lf 12819226795) (lf 981890277923356712) (lf 1071984267011932264) (lf 12819226795)) (node (lf 123709085573325) (lf 123151745466452) (lf 123709085573325) (lf 123709085573325)) (node (lf 141303956300009) (lf 1130531062570352702) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 972878685320413320) (lf 136347495333899) (lf 972867689532129302) (lf 972878685320413320)) (node (lf 105016045559963) (lf 8265006130714777223212) (lf 105016045559963) (lf 105016045559963)) (node (lf 105784551419033653416149022) (lf 1103472077786349576) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260685) (lf 8190984947447971807240) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335431) (lf 3162439) (lf 7453367386077380771848) (lf 1335431)) (node (lf 10805813393) (lf 123154362876000) (lf 7305676353091263610912) (lf 10805813393)) (node (lf 1026930679425286276) (lf 1008926169741606964) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407143526567) (lf 1130512368188047382) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81000834017446539126980612) (lf 3457393) (lf 828753600296828940) (lf 81000834017446539126980612)) (node (lf 1400875) (lf 85769021210652) (lf 936859784308146214) (lf 1400875)) (node (lf 927853687049044106) (lf 8412724209487914467392) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407076245678) (lf 1130507971215212582) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14161207443) (lf 123154362794024) (lf 972868788909555732) (lf 14161207443)) (node (lf 532521) (lf 981896874993221672) (lf 999917877820375110) (lf 532521)) (node (lf 119860928987282) (lf 1117018059967332436) (lf 119860928987282) (lf 119860928987282)) (node (lf 2056429) (lf 138003206422598) (lf 2056429) (lf 2056429))) (node (node (lf 8043492070650799079562) (lf 1116994970222804999) (lf 1071957876451164182) (lf 8043492070650799079562)) (node (lf 12684992669) (lf 981879282807242796) (lf 12684992669) (lf 12684992669)) (node (lf 123710025179345) (lf 138002669043720) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162395) (lf 6124994647185017716744) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630618117) (lf 3457357) (lf 1044953869933412360) (lf 4630618117)) (node (lf 3422904355) (lf 774704900767809564) (lf 8560172043696106668064) (lf 3422904355)) (node (lf 127007486189767) (lf 864793388808405050) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047274537) (lf 1130507970409906202) (lf 7047274537) (lf 7047274537))) (node (node (lf 385041) (lf 3416479) (lf 891813890684928012) (lf 385041)) (node (lf 837765199679471754) (lf 900814488306286632) (lf 936859784576581674) (lf 837765199679471754)) (node (lf 130305886871693) (lf 1008916274136924232) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007251) (lf 1130512369530224682) (lf 2007251) (lf 2007251))) (node (node (lf 1252017190627065862) (lf 94567060373548) (lf 936857584076898324) (lf 1252017190627065862)) (node (lf 1387172460461588500) (lf 1026940568519524392) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1794139) (lf 1008926170412744794) (lf 1794139) (lf 1794139)) (node (lf 7986733119) (lf 16846094544) (lf 7986733119) (lf 7986733119))) (node (node (lf 86322065875085) (lf 1035933476740448320) (lf 1044953870872936470) (lf 86322065875085)) (node (lf 1581121) (lf 1008900881645305900) (lf 1581121) (lf 1581121)) (node (lf 9445746396616225063072) (lf 1130494775330652172) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3293473) (lf 8781343808202534502408) (lf 3293473) (lf 3293473)))) (node (node (node (lf 188423) (lf 3490139) (lf 972858892767887372) (lf 188423)) (node (lf 55528894341157) (lf 8412490002516081475612) (lf 972868789983297572) (lf 55528894341157)) (node (lf 119310502125765) (lf 8265123232001670463546) (lf 119310502125765) (lf 119310502125765)) (node (lf 136355080093924) (lf 1130507970812559392) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1302663) (lf 136348502523915) (lf 8191264172823892541452) (lf 1302663)) (node (lf 1062944631225090188) (lf 123151745187880) (lf 114362498351174) (lf 1062944631225090188)) (node (lf 6375989323) (lf 1008918473160163404) (lf 6375989323) (lf 6375989323)) (node (lf 958517) (lf 16443441336) (lf 958517) (lf 958517))) (node (node (lf 14564139159) (lf 109960223064116) (lf 7010456384819777716246) (lf 14564139159)) (node (lf 1107989974287171734) (lf 94563637559340) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 9224362949183415074970) (lf 137998105485324) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260675) (lf 1130534363252768862) (lf 3260675) (lf 3260675))) (node (node (lf 6375612447) (lf 1026932874287022156) (lf 936842191316533274) (lf 6375612447)) (node (lf 5033730115) (lf 1008911876090232884) (lf 5033730115) (lf 5033730115)) (node (lf 13134604253569890156580) (lf 1103464382010146836) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3457325) (lf 7010501413119470108680) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548875) (lf 3211583) (lf 8781415865796572561416) (lf 548875)) (node (lf 35736342732817) (lf 136347495612427) (lf 6272631663363885400096) (lf 35736342732817)) (node (lf 55531042086981) (lf 5772050484) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798918) (lf 1130488178931875862) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 352267) (lf 3457383) (lf 6125039685380314759180) (lf 352267)) (node (lf 1035923583015338118) (lf 8043681221830785957916) (lf 118759605190694) (lf 1035923583015338118)) (node (lf 1663051) (lf 105560230494272) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 1103489671851704356) (lf 7449927727) (lf 7449927727))) (node (node (lf 1204243) (lf 3489988619) (lf 828750302298767380) (lf 1204243)) (node (lf 16040583343) (lf 105560230330408) (lf 118761216000062) (lf 16040583343)) (node (lf 1008921229322191048) (lf 136347495612500) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 141303956185273) (lf 134704134651972) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 50031738707987) (lf 918836583665713163) (lf 936839992024809494) (lf 50031738707987)) (node (lf 105015911211163) (lf 9150449846254446313516) (lf 105015911211163) (lf 105015911211163)) (node (lf 1008928926708908190) (lf 1130496974085505032) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244303) (lf 828743704423596040) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597579) (lf 3293511) (lf 936857583271591944) (lf 1597579)) (node (lf 123705863938193) (lf 1117015862219309152) (lf 891813892027105312) (lf 123705863938193)) (node (lf 43435608825923) (lf 1117012562409111604) (lf 43435608825923) (lf 43435608825923)) (node (lf 9076870068535266394310) (lf 138002669158422) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 112711552868493) (lf 3252619) (lf 936839991353720844) (lf 112711552868493)) (node (lf 58827831861283) (lf 8486484144393913319452) (lf 999917875672891430) (lf 58827831861283)) (node (lf 1679437) (lf 9150611986836148224064) (lf 1679437) (lf 1679437)) (node (lf 958563) (lf 1130512369261789222) (lf 958563) (lf 958563))) (node (node (lf 1220629) (lf 126450682626059) (lf 855785094202769428) (lf 1220629)) (node (lf 1466419) (lf 5772050472) (lf 999913480042299466) (lf 1466419)) (node (lf 1531287650685190164) (lf 1008926169741606998) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 2105581) (lf 1130534361642156102) (lf 2105581) (lf 2105581))) (node (node (lf 1286173) (lf 900825487650652224) (lf 936856484699471894) (lf 1286173)) (node (lf 4362592315) (lf 981879282807259180) (lf 4362592315) (lf 4362592315)) (node (lf 123710025113761) (lf 1103503963624030216) (lf 123710025113761) (lf 123710025113761)) (node (lf 3293467) (lf 936831194992132104) (lf 3293467) (lf 3293467)))) (node (node (node (lf 10000343173) (lf 3424597) (lf 5534689831825006821388) (lf 10000343173)) (node (lf 12013838499) (lf 85767544438812) (lf 8560181050895361425440) (lf 12013838499)) (node (lf 1035937878814244998) (lf 9150449853951027707962) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8121032805) (lf 1130514567479771162) (lf 8121032805) (lf 8121032805))) (node (node (lf 385055) (lf 3539325) (lf 1044936278015803404) (lf 385055)) (node (lf 24741897609229) (lf 981879282806915112) (lf 891817192172601406) (lf 24741897609229)) (node (lf 121510062301325) (lf 1117002666804428872) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023635) (lf 1130525563669954602) (lf 2023635) (lf 2023635))) (node (node (lf 1237139) (lf 1008900880973791243) (lf 936859783100186644) (lf 1237139)) (node (lf 16577454265) (lf 1026943867054456872) (lf 16577454265) (lf 16577454265)) (node (lf 1558297154224275530) (lf 1035947768177016922) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 210014640521278) (lf 138004280246376) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 88521223348365) (lf 1116998268757737483) (lf 6051252716781923729434) (lf 88521223348365)) (node (lf 106115691389089) (lf 1035922479409578028) (lf 106115691389089) (lf 106115691389089)) (node (lf 7181492323) (lf 1103486371706159116) (lf 7181492323) (lf 7181492323)) (node (lf 3227943) (lf 828750301493461000) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1237127) (lf 3342687) (lf 5903633720499123699724) (lf 1237127)) (node (lf 94569074278532) (lf 900805692213329948) (lf 891813892295540772) (lf 94569074278532)) (node (lf 128107132035271) (lf 8412724206189379584058) (lf 128107132035271) (lf 128107132035271)) (node (lf 61030076801099) (lf 1130514567882424352) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1695903) (lf 85765396856843) (lf 1044949472155336716) (lf 1695903)) (node (lf 1433647) (lf 136347495333928) (lf 1071965575314260038) (lf 1433647)) (node (lf 7449862223) (lf 1117004865827668044) (lf 7449862223) (lf 7449862223)) (node (lf 991351) (lf 138004280049768) (lf 991351) (lf 991351))) (node (node (lf 12416360585) (lf 5637570571) (lf 6051252714582900473878) (lf 12416360585)) (node (lf 2039993) (lf 94565113954348) (lf 2039993) (lf 2039993)) (node (lf 14832853149) (lf 138001460928574) (lf 14832853149) (lf 14832853149)) (node (lf 3449251) (lf 5534653800828964536328) (lf 3449251) (lf 3449251))) (node (node (lf 4228112407) (lf 5772050443) (lf 909828290133966874) (lf 4228112407)) (node (lf 13356277955) (lf 918844280247222324) (lf 13356277955) (lf 13356277955)) (node (lf 125909316706469) (lf 1130491477332590612) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244337) (lf 6272640657369000624136) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 909828288926007304) (lf 77978150488493595035746308)) (node (lf 10625612834976808796176) (lf 1026940568519524363) (lf 936838893184253984) (lf 10625612834976808796176)) (node (lf 125907840311491) (lf 126450682986548) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608643239) (lf 1103473178237517846) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1400971) (lf 3441003) (lf 972865489837752332) (lf 1400971)) (node (lf 2751782921) (lf 918820093004709916) (lf 972881984257245222) (lf 2751782921)) (node (lf 99739700883462732043010058) (lf 1035933474257289280) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076833839) (lf 138002669273124) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5570224147) (lf 105562176487464) (lf 6125057704176870785044) (lf 5570224147)) (node (lf 385069) (lf 109956934729768) (lf 972888583340376132) (lf 385069)) (node (lf 1008921229322158224) (lf 119853881704532) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 9445854497302812360888) (lf 1130525565414785092) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85232590957989897410068490) (lf 981886979388424203) (lf 855785094336987158) (lf 85232590957989897410068490)) (node (lf 9224227824150619963546) (lf 8486403088396713525292) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610177917086) (lf 1130507969201946632) (lf 122610177917086) (lf 122610177917086)) (node (lf 3195157) (lf 936830095480487944) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7158066364012550996100) (lf 3162443) (lf 936859782294880264) (lf 7158066364012550996100)) (node (lf 1335331) (lf 1117018059967332363) (lf 1071957877122252832) (lf 1335331)) (node (lf 56630151028807) (lf 1117015860944044084) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870068535266164902) (lf 1103509462121775126) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552966797) (lf 3449251) (lf 828755799320117260) (lf 112711552966797)) (node (lf 90068884532267569981440010) (lf 1008892085552283676) (lf 891813892698193962) (lf 90068884532267569981440010)) (node (lf 182524098150412) (lf 918844280918343752) (lf 182524098150412) (lf 182524098150412)) (node (lf 974899) (lf 134704671277094) (lf 974899) (lf 974899))) (node (node (lf 46732801187861) (lf 136348502523944) (lf 999900282278887444) (lf 46732801187861)) (node (lf 1532083) (lf 126450682986536) (lf 130856380924014) (lf 1532083)) (node (lf 65426780905495) (lf 123152416637014) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007261) (lf 134704671572042) (lf 2007261) (lf 2007261))) (node (node (lf 18143888187405) (lf 105562176667712) (lf 972886381230080022) (lf 18143888187405)) (node (lf 11732417495893935505438) (lf 1116987273641639980) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 141302345441489) (lf 1130534357481406472) (lf 141302345441489) (lf 141302345441489)) (node (lf 3440925) (lf 5903651732698609958920) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074117765) (lf 3359063) (lf 6124985642184786214924) (lf 11074117765)) (node (lf 15235080355) (lf 1026906483658653724) (lf 1044949473497514016) (lf 15235080355)) (node (lf 57729259987013) (lf 8043699252721969889338) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121032745) (lf 1130525562596212762) (lf 8121032745) (lf 8121032745))) (node (node (lf 1187979) (lf 3441023) (lf 7305793435686459179020) (lf 1187979)) (node (lf 95119232770189) (lf 94565113888808) (lf 891820490707484740) (lf 95119232770189)) (node (lf 8707854109071898132676) (lf 8412724213885960978504) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056371) (lf 138001461477438) (lf 2056371) (lf 2056371))) (node (node (lf 10134659209) (lf 94565113888779) (lf 999913476418420756) (lf 10134659209)) (node (lf 12819259543) (lf 1035953265466703912) (lf 12819259543) (lf 12819259543)) (node (lf 12765570287405265141786) (lf 9150612004428334268512) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 17248821441) (lf 122060287156318) (lf 17248821441) (lf 17248821441))) (node (node (lf 8117414157133615939732) (lf 109960223178824) (lf 8560009910810986151962) (lf 8117414157133615939732)) (node (lf 869299194305118368) (lf 981886979388424244) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15369789635) (lf 1130514566540247052) (lf 15369789635) (lf 15369789635)) (node (lf 3457321) (lf 7453205256490795139080) (lf 3457321) (lf 3457321)))) (node (node (node (lf 40134925950981) (lf 3490145) (lf 7453160222693544607756) (lf 40134925950981)) (node (lf 1026915284114751620) (lf 85769020932124) (lf 1071957877390688292) (lf 1026915284114751620)) (node (lf 119311039013061) (lf 1026922976736215098) (lf 119311039013061) (lf 119311039013061)) (node (lf 1630363545429098538) (lf 138003206111264) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1140957193) (lf 918820090991050763) (lf 6051207677487115059220) (lf 1140957193)) (node (lf 909359) (lf 981886979388424232) (lf 122059750834270) (lf 909359)) (node (lf 16040730831) (lf 981896876067078220) (lf 16040730831) (lf 16040730831)) (node (lf 974935) (lf 1130512370872401982) (lf 974935) (lf 974935))) (node (node (lf 14563942537) (lf 123154362794036) (lf 7231844335302459260950) (lf 14563942537)) (node (lf 34638576115739) (lf 837764094328520748) (lf 34638576115739) (lf 34638576115739)) (node (lf 1826911) (lf 1130480481410842632) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 6124949611188743929864) (lf 3211529) (lf 3211529))) (node (node (lf 10805829783) (lf 9060565076) (lf 8781505947684724785178) (lf 10805829783)) (node (lf 13624729795) (lf 1008916274136809524) (lf 13624729795) (lf 13624729795)) (node (lf 130307497435301) (lf 1130496974890811412) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391797) (lf 7305658325498614562824) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 8781397851398063046664) (lf 155653)) (node (lf 14966579355) (lf 119855827861590) (lf 8191246166121964421146) (lf 14966579355)) (node (lf 8338874188302428700867) (lf 112155958018100) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074085041038983332) (lf 1103489670777962516) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9740205152082650513412) (lf 3424613) (lf 6272586616372495335436) (lf 9740205152082650513412)) (node (lf 10846892702916925472774) (lf 837755299711893532) (lf 999917875538673700) (lf 10846892702916925472774)) (node (lf 128107668971721) (lf 900825485704495168) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906480301) (lf 1130534359092019232) (lf 15906480301) (lf 15906480301))) (node (node (lf 270353) (lf 85769020735499) (lf 972859992816402452) (lf 270353)) (node (lf 7449468967) (lf 900825483422728232) (lf 130856380727406) (lf 7449468967)) (node (lf 16040714439) (lf 9150621000632472748108) (lf 16040714439) (lf 16040714439)) (node (lf 1693419988264583272) (lf 138003206357054) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 972878685320429716) (lf 126453166161972) (lf 8560009908611962896406) (lf 972878685320429716)) (node (lf 1414164371814563866) (lf 864785692092792876) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6376087639) (lf 1130488177992351752) (lf 6376087639) (lf 6376087639)) (node (lf 3178765) (lf 7453115184498247565320) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597573) (lf 3547567) (lf 1071957875511640072) (lf 1597573)) (node (lf 106113677910173) (lf 1117012563684425818) (lf 972868789714862112) (lf 106113677910173)) (node (lf 1026932878649893058) (lf 125351037157428) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 135805324288167) (lf 1130507970141470742) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 42334217805837) (lf 3375473) (lf 7010501415318493364236) (lf 42334217805837)) (node (lf 57727112224777) (lf 981870486714236956) (lf 8560172046994641551398) (lf 57727112224777)) (node (lf 120410282221763) (lf 8486484164185122619456) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407076245678) (lf 1130496976098770982) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14161191059) (lf 9060401192) (lf 7231871355800711905300) (lf 14161191059)) (node (lf 4362444817) (lf 109958276907048) (lf 118761216065606) (lf 4362444817)) (node (lf 6107619411) (lf 1117015860944044116) (lf 6107619411) (lf 6107619411)) (node (lf 2056379) (lf 134704134668358) (lf 2056379) (lf 2056379))) (node (node (lf 120409073901723) (lf 1035930178205564986) (lf 118759605059606) (lf 120409073901723)) (node (lf 12685107357) (lf 8486421102795223040044) (lf 12685107357) (lf 12685107357)) (node (lf 23623114784) (lf 1103492968507588616) (lf 23623114784) (lf 23623114784)) (node (lf 3277079) (lf 5682272789415183171592) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630585349) (lf 3342667) (lf 1044949471886901256) (lf 4630585349)) (node (lf 2886000675) (lf 136347495776263) (lf 936856485370560544) (lf 2886000675)) (node (lf 98531217785703672605851654) (lf 1117019159478976564) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498665) (lf 1130494776270176282) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7527046286980775231620) (lf 3219847) (lf 8191120057635816423436) (lf 7527046286980775231620)) (node (lf 783720904639398026) (lf 1116978477548781596) (lf 972885283060613162) (lf 783720904639398026)) (node (lf 121509793849541) (lf 109958277005384) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023669) (lf 138001058709546) (lf 2023669) (lf 2023669))) (node (node (lf 10537312389) (lf 837764097751072812) (lf 972885281584218132) (lf 10537312389)) (node (lf 1387172460461703204) (lf 126450683002920) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 16711950553) (lf 1117019159478976598) (lf 16711950553) (lf 16711950553)) (node (lf 9445858999802391134396) (lf 1130531063375659082) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 88521223397525) (lf 1026926277217255488) (lf 1044949472826425366) (lf 88521223397525)) (node (lf 12819325103) (lf 9150566939844758159404) (lf 12819325103) (lf 12819325103)) (node (lf 9445746397716005191840) (lf 1130491476795719692) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3211553) (lf 7453178234893030866952) (lf 3211553) (lf 3211553)))) (node (node (node (lf 7231862348606289805445) (lf 3391835) (lf 7305577262904345001996) (lf 7231862348606289805445)) (node (lf 29140078370853) (lf 774704903452196892) (lf 828753601907441700) (lf 29140078370853)) (node (lf 1477237857281687560) (lf 981886979388653626) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 136904835915977) (lf 1130496975696117792) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1302667) (lf 112159246352395) (lf 972886380558991372) (lf 1302667)) (node (lf 130303739076749) (lf 5637570600) (lf 1044942878038360132) (lf 130303739076749)) (node (lf 8707854109071898083468) (lf 1035937872572366920) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 991349) (lf 13960151157) (lf 991349) (lf 991349))) (node (node (lf 14563942551) (lf 102258474123275) (lf 8560289130689348747284) (lf 14563942551)) (node (lf 1107989974287270054) (lf 136347495776296) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 9224371956933029675210) (lf 1117018059967381604) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3219847) (lf 1103509466953613406) (lf 3219847) (lf 3219847))) (node (node (lf 2214846491) (lf 112155958018059) (lf 972868789312208922) (lf 2214846491)) (node (lf 1153027620096901280) (lf 105558753935412) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 57731139018789) (lf 1130525561656688652) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260715) (lf 6125057697579801018376) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 548871) (lf 3506491) (lf 7453250292487068925960) (lf 548871)) (node (lf 1318945) (lf 125353654517846) (lf 1071971070859132954) (lf 1318945)) (node (lf 46734412161093) (lf 1035940071326974004) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273252903) (lf 1130531059751780372) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1138699) (lf 3359079) (lf 7453178237092054122508) (lf 1138699)) (node (lf 10847144907794593103878) (lf 864776897476165660) (lf 891813892429758502) (lf 10847144907794593103878)) (node (lf 7969930299079227113608) (lf 105558888316992) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 909419) (lf 134702523777060) (lf 909419) (lf 909419))) (node (node (lf 10805715081) (lf 94567060045864) (lf 7305604288900155785236) (lf 10805715081)) (node (lf 16040452267) (lf 1008911876090232872) (lf 936857586895470654) (lf 16040452267)) (node (lf 123709085556937) (lf 125351037157460) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303956299993) (lf 1071961172771455038) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1269787) (lf 136348770959412) (lf 8191093041535610290198) (lf 1269787)) (node (lf 103916399583387) (lf 8412580083304722071596) (lf 103916399583387) (lf 103916399583387)) (node (lf 123710025195727) (lf 1130493675550572552) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326221) (lf 5534689829625983565832) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597575) (lf 3211591) (lf 936856483759947784) (lf 1597575)) (node (lf 12953329821) (lf 123152416636939) (lf 8560054950105794822176) (lf 12953329821)) (node (lf 1026932878448541828) (lf 1026940568519524404) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805726941383) (lf 1130514567211335702) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112709673787525) (lf 3482023) (lf 7231871351402665394188) (lf 112709673787525)) (node (lf 58827831877675) (lf 1116978477548617756) (lf 118761215803430) (lf 58827831877675)) (node (lf 981897982156300426) (lf 8486511185782886891584) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 909417) (lf 1103489671985922086) (lf 909417) (lf 909417))) (node (node (lf 12013756563) (lf 125353386082344) (lf 8191102047635353419796) (lf 12013756563)) (node (lf 335889) (lf 1026932871938015272) (lf 1044953874094161990) (lf 335889)) (node (lf 1531287650685304900) (lf 126450951569492) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2056413) (lf 999907976779907142) (lf 2056413) (lf 2056413))) (node (node (lf 8043618172539944263818) (lf 1116994971229945914) (lf 936853186164539414) (lf 8043618172539944263818)) (node (lf 864795044787617948) (lf 1008900880974118956) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 141302345490649) (lf 134704671031304) (lf 141302345490649) (lf 141302345490649)) (node (lf 3195163) (lf 828744803935240200) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630683653) (lf 3490125) (lf 1071975467697684488) (lf 4630683653)) (node (lf 6644129827) (lf 85765396955164) (lf 7453376406470775062560) (lf 6644129827)) (node (lf 127007486173379) (lf 8043645209526441345082) (lf 127007486173379) (lf 127007486173379)) (node (lf 66527500755017) (lf 1130511268944838682) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 647185) (lf 3441021) (lf 909828289194442764) (lf 647185)) (node (lf 1417261) (lf 918828887084204072) (lf 118761215836202) (lf 1417261)) (node (lf 121510062301381) (lf 1026930672914841672) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007219) (lf 1130514568553513002) (lf 2007219) (lf 2007219))) (node (node (lf 10256777031044682629126) (lf 94567060389932) (lf 972886381095862292) (lf 10256777031044682629126)) (node (lf 12416606375) (lf 1035947767908483112) (lf 12416606375) (lf 12416606375)) (node (lf 52232909905995) (lf 9150593986731289870426) (lf 52232909905995) (lf 52232909905995)) (node (lf 7449862207) (lf 122059750285406) (lf 7449862207) (lf 7449862207))) (node (node (lf 103914386186389) (lf 105562176831552) (lf 1071975468637208598) (lf 103914386186389)) (node (lf 4362592289) (lf 9150593961442522431532) (lf 4362592289) (lf 4362592289)) (node (lf 1859683) (lf 1130496974353940492) (lf 1859683) (lf 1859683)) (node (lf 3195173) (lf 6051252706886319079432) (lf 3195173) (lf 3195173)))) (node (node (node (lf 319495) (lf 3539291) (lf 8191020978444014092300) (lf 319495)) (node (lf 88255274378863047984037892) (lf 8486276978811053899804) (lf 828755800930730020) (lf 88255274378863047984037892)) (node (lf 128106595147973) (lf 8486484160886587736122) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108541542600) (lf 1130511269347491872) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1433735) (lf 85764591550475) (lf 8781559983183671934988) (lf 1433735)) (node (lf 1062952877763674252) (lf 125351036878888) (lf 118760544862278) (lf 1062952877763674252)) (node (lf 7449731147) (lf 1026932871938080844) (lf 7449731147) (lf 7449731147)) (node (lf 2040053) (lf 16846094520) (lf 2040053) (lf 2040053))) (node (node (lf 10805747849) (lf 109955995041803) (lf 7231817313704694988822) (lf 10805747849)) (node (lf 1107989973884518550) (lf 94563771777068) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 9224371956382669815962) (lf 137998776573974) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3285391) (lf 1103512766159634536) (lf 3285391) (lf 3285391))) (node (node (lf 2080595991) (lf 112157300195339) (lf 8781415875692177211418) (lf 2080595991)) (node (lf 5033746499) (lf 1026926274868150324) (lf 5033746499) (lf 5033746499)) (node (lf 13134604255219358924836) (lf 1130485979774369812) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3522861) (lf 7305649318299359805448) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 286739) (lf 3244351) (lf 855785093397463048) (lf 286739)) (node (lf 53328528777233) (lf 136348770959446) (lf 828752502127362080) (lf 53328528777233)) (node (lf 97926090784102505085681668) (lf 119852807913524) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798886) (lf 1103469879702585366) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 614411) (lf 3228009) (lf 828750301761896460) (lf 614411)) (node (lf 2751782949) (lf 9150485866255372320796) (lf 999900283486847014) (lf 2751782949)) (node (lf 58829979623499) (lf 1116998268757901376) (lf 58829979623499) (lf 58829979623499)) (node (lf 909391) (lf 1103490771363348516) (lf 909391) (lf 909391))) (node (node (lf 1543675923) (lf 9328558120) (lf 7305631310497920057364) (lf 1543675923)) (node (lf 1071961176664260774) (lf 1116998268757737512) (lf 1071975471321563198) (lf 1071961176664260774)) (node (lf 8265082710607389065360) (lf 1008926169741606996) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 141303956054201) (lf 138002669535300) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 85231410240267290920763402) (lf 102260219002891) (lf 972868789043773462) (lf 85231410240267290920763402)) (node (lf 102816351084699) (lf 7527172396562072010796) (lf 102816351084699) (lf 102816351084699)) (node (lf 123160269373598) (lf 134702523547656) (lf 123160269373598) (lf 123160269373598)) (node (lf 3260687) (lf 7231790284410349322248) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335443) (lf 3342663) (lf 972886380290555912) (lf 1335443)) (node (lf 123708011454621) (lf 1035953267949748324) (lf 114361558630432) (lf 123708011454621)) (node (lf 47833655337027) (lf 1026943867054456884) (lf 47833655337027) (lf 47833655337027)) (node (lf 9076870068535266394278) (lf 134704671146006) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 95118293049477) (lf 3375481) (lf 972868788372684812) (lf 95118293049477)) (node (lf 90067113590792198824411146) (lf 9150566931048665137180) (lf 1044953871946678310) (lf 90067113590792198824411146)) (node (lf 42336231399437) (lf 1035933474525855808) (lf 42336231399437) (lf 42336231399437)) (node (lf 958547) (lf 1130514568285077542) (lf 958547) (lf 958547))) (node (node (lf 29139004465171) (lf 126453166161960) (lf 882806691967041556) (lf 29139004465171)) (node (lf 3959857203) (lf 119852807913512) (lf 999917878088810570) (lf 3959857203)) (node (lf 52232641470535) (lf 1026940568519524438) (lf 52232641470535) (lf 52232641470535)) (node (lf 2105565) (lf 114362766237770) (lf 2105565) (lf 2105565))) (node (node (lf 18143888236565) (lf 918839882200645643) (lf 972885281718435862) (lf 18143888236565)) (node (lf 4362592303) (lf 1008900880974135340) (lf 4362592303) (lf 4362592303)) (node (lf 141302345490593) (lf 1130525561388253192) (lf 141302345490593) (lf 141302345490593)) (node (lf 3326235) (lf 972859992011096072) (lf 3326235) (lf 3326235)))) (node (node (node (lf 11074084997) (lf 3473749) (lf 5682263784414951669772) (lf 11074084997)) (node (lf 15235063971) (lf 85767678656540) (lf 936859783905493024) (lf 15235063971)) (node (lf 1035941177416278150) (lf 900822185827434554) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7047258185) (lf 114359545012250) (lf 7047258185) (lf 7047258185))) (node (node (lf 647199) (lf 3359103) (lf 1071957875780075532) (lf 647199)) (node (lf 3020201997) (lf 1008900880973791272) (lf 909831590682116158) (lf 3020201997)) (node (lf 130306155323533) (lf 8265123239698251857992) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023603) (lf 1103509463463952426) (lf 2023603) (lf 2023603))) (node (node (lf 1302679) (lf 1026915282100977708) (lf 8191264177221939052564) (lf 1302679)) (node (lf 12416508055) (lf 1035951066443415592) (lf 12416508055) (lf 12416508055)) (node (lf 1558297154224275482) (lf 9150621008329054142554) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 210014103650366) (lf 130855843307630) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 103914386137229) (lf 1116998270033264704) (lf 828750302701420570) (lf 103914386137229)) (node (lf 141300197744801) (lf 9150620983040286703660) (lf 141300197744801) (lf 141300197744801)) (node (lf 7181459523) (lf 1130507969470382092) (lf 7181459523) (lf 7181459523)) (node (lf 3260711) (lf 7010483398720960593928) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1368199) (lf 3375457) (lf 6124994649384040972300) (lf 1368199)) (node (lf 125355869642914) (lf 85767544537116) (lf 114361558663204) (lf 125355869642914)) (node (lf 114912455614601) (lf 8486511182484352008250) (lf 114912455614601) (lf 114912455614601)) (node (lf 61030076604459) (lf 114359947665440) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695919) (lf 837755296490422283) (lf 1071971069919608844) (lf 1695919)) (node (lf 385067) (lf 864793387331960872) (lf 114362766786634) (lf 385067)) (node (lf 14027448523) (lf 1008918473160179788) (lf 14027448523) (lf 14027448523)) (node (lf 8121147495) (lf 130854232694894) (lf 8121147495) (lf 8121147495))) (node (node (lf 14563844233) (lf 9060401204) (lf 6125039690877872898070) (lf 14563844233)) (node (lf 16711688377) (lf 1116987273641361452) (lf 16711688377) (lf 16711688377)) (node (lf 15101305037) (lf 138003608412254) (lf 15101305037) (lf 15101305037)) (node (lf 3482023) (lf 5682227753418909384712) (lf 3482023) (lf 3482023))) (node (node (lf 6375596055) (lf 125353386082388) (lf 114361558581274) (lf 6375596055)) (node (lf 13624713411) (lf 109956800512052) (lf 13624713411) (lf 13624713411)) (node (lf 130307766132933) (lf 1130493676355878932) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260721) (lf 828753600028393480) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 114361558433800) (lf 1106053)) (node (lf 10625756950164884652048) (lf 119853881704459) (lf 828753601639006240) (lf 10625756950164884652048)) (node (lf 125907840344261) (lf 7114227764) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805726957799) (lf 1130494776001740822) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1663115) (lf 3457387) (lf 8191075021639542636556) (lf 1663115)) (node (lf 7046766631) (lf 9150503880653881835548) (lf 8191210143922015158310) (lf 7046766631)) (node (lf 99740291179273090748661770) (lf 105560230510656) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960527) (lf 134704671260708) (lf 7449960527) (lf 7449960527))) (node (node (lf 3422773267) (lf 105562444922920) (lf 828752501322055700) (lf 3422773267)) (node (lf 4362461225) (lf 981894675969933352) (lf 118761216049220) (lf 4362461225)) (node (lf 1008921229187940496) (lf 1117012562409111636) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 9445854497302812229816) (lf 1103509465208782916) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 102815008792731) (lf 981886982677020730) (lf 882806692101259286) (lf 102815008792731)) (node (lf 9224218816401005428890) (lf 900814490588217388) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1843297) (lf 1103489669972656136) (lf 1843297) (lf 1843297)) (node (lf 3227925) (lf 972858892499451912) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1089541) (lf 3195211) (lf 972888579313844232) (lf 1089541)) (node (lf 2617548835) (lf 1117018061242564708) (lf 7305766425083811184672) (lf 2617548835)) (node (lf 56630687899719) (lf 1035953265466703924) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870067985174806694) (lf 1130531059885998102) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 6346382602072256233604) (lf 3473785) (lf 7010528436916257636364) (lf 6346382602072256233604)) (node (lf 102816082665643) (lf 9150593952646429409308) (lf 909828291207708714) (lf 102816082665643)) (node (lf 114912724082885) (lf 9150503904843137646664) (lf 114912724082885) (lf 114912724082885)) (node (lf 811091) (lf 1130525563401519142) (lf 811091) (lf 811091))) (node (node (lf 46732801122309) (lf 136347495235595) (lf 1071957876316946452) (lf 46732801122309)) (node (lf 1466531) (lf 136347495596072) (lf 1071978771064406110) (lf 1466531)) (node (lf 12618104422856248672326) (lf 1117015860944044118) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2007229) (lf 138003206455370) (lf 2007229) (lf 2007229))) (node (node (lf 1279039888305635348) (lf 105558888153099) (lf 8191246163922941165590) (lf 1279039888305635348)) (node (lf 12953575611) (lf 8265123224305089069100) (lf 12953575611) (lf 12953575611)) (node (lf 123709622460577) (lf 666609718516678668) (lf 123709622460577) (lf 123709622460577)) (node (lf 3473693) (lf 6051225685288554807304) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221601413) (lf 3408215) (lf 6272559594774731063308) (lf 13221601413)) (node (lf 12013887651) (lf 1035913683047612444) (lf 1071971071261786144) (lf 12013887651)) (node (lf 40136939708425) (lf 8265060181606887161914) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047028777) (lf 1130531060154433562) (lf 7047028777) (lf 7047028777))) (node (node (lf 1187975) (lf 3473791) (lf 936856484028383244) (lf 1187975)) (node (lf 130303739125925) (lf 1116987273641295912) (lf 909834889216999492) (lf 130303739125925)) (node (lf 8117504253868195217548) (lf 8486511190180933402696) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859795) (lf 134703329247300) (lf 1859795) (lf 1859795))) (node (node (lf 12416376981) (lf 94567328989228) (lf 1044949472692207636) (lf 12416376981)) (node (lf 12013854871) (lf 125351439925288) (lf 12013854871) (lf 12013854871)) (node (lf 121510733373595) (lf 1035951066711900256) (lf 121510733373595) (lf 121510733373595)) (node (lf 141303889002688) (lf 134705074339934) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 8117414157133615939724) (lf 1008916276754251848) (lf 7305649328194964455450) (lf 8117414157133615939724)) (node (lf 1153027620231151800) (lf 1008908577555300404) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15369789603) (lf 134704134193164) (lf 15369789603) (lf 15369789603)) (node (lf 3522857) (lf 936836692550352904) (lf 3522857) (lf 3522857)))) (node (node (node (lf 40134926016521) (lf 3514795) (lf 936831195260567564) (lf 40134926016521)) (node (lf 125355869642884) (lf 7084387479601361141788) (lf 936856485638996004) (lf 125355869642884)) (node (lf 128107132035269) (lf 1035930175990972474) (lf 128107132035269) (lf 128107132035269)) (node (lf 1630363545428901930) (lf 999887086058979360) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 2214731789) (lf 85770967351324) (lf 6124994653782087483412) (lf 2214731789)) (node (lf 3154468903) (lf 1008908577555300392) (lf 127557308973160) (lf 3154468903)) (node (lf 13893198023) (lf 9150566957436944203852) (lf 13893198023) (lf 13893198023)) (node (lf 7986798679) (lf 1130514569895690302) (lf 7986798679) (lf 7986798679))) (node (node (lf 14564139169) (lf 123154631229492) (lf 7305631311597431685142) (lf 14564139169)) (node (lf 34638576050203) (lf 8043618180232095678508) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034775) (lf 1103463281693196296) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227913) (lf 6272523563778688778248) (lf 3227913) (lf 3227913))) (node (node (lf 12819112095) (lf 7114227723) (lf 7305793443383040573466) (lf 12819112095)) (node (lf 14161600707) (lf 1026930672914726964) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041039229124) (lf 134702523645972) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3424565) (lf 7453232278088559411208) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 286725) (lf 3391803) (lf 828755799051681800) (lf 286725)) (node (lf 12819095703) (lf 119852807929867) (lf 936859783502839834) (lf 12819095703)) (node (lf 1613893) (lf 981896874993221684) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 138002669142036) (lf 1892455) (lf 1892455))) (node (node (lf 9740205152083120300038) (lf 3457381) (lf 828747003226963980) (lf 9740205152083120300038)) (node (lf 88859811084653856798556166) (lf 9150422815860589019164) (lf 828755801064947750) (lf 88859811084653856798556166)) (node (lf 119311039013001) (lf 9150485886046581620800) (lf 119311039013001) (lf 119311039013001)) (node (lf 130307430383788) (lf 1103473179177041956) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 9731940489) (lf 1116978477548142603) (lf 8191029990041315360788) (lf 9731940489)) (node (lf 7449600047) (lf 105558753935400) (lf 1044957171689521246) (lf 7449600047)) (node (lf 16040845519) (lf 1117004865827848268) (lf 16040845519) (lf 16040845519)) (node (lf 1693419988264583272) (lf 1130525565012131902) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 972878684649324680) (lf 7113965579) (lf 828752501456273430) (lf 972878684649324680)) (node (lf 1414162721943142426) (lf 864785692227010604) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6376087631) (lf 1103469878763061256) (lf 6376087631) (lf 6376087631)) (node (lf 3195149) (lf 936825697433911304) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1138823) (lf 3178821) (lf 7453340364479616499720) (lf 1138823)) (node (lf 123705863954589) (lf 1026943869403299936) (lf 8191102054232423186464) (lf 123705863954589)) (node (lf 918844288368394372) (lf 7114244148) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108608413863) (lf 1103489670912180246) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 80999653353768227677749252) (lf 3408241) (lf 936838891842076684) (lf 80999653353768227677749252)) (node (lf 7046766601) (lf 1008892084881113116) (lf 936857585284857894) (lf 7046766601)) (node (lf 120410416439491) (lf 981890278997311552) (lf 120410416439491) (lf 120410416439491)) (node (lf 16040706222) (lf 134702523793446) (lf 16040706222) (lf 16040706222))) (node (node (lf 10403111059) (lf 9328836648) (lf 7305658332095684329492) (lf 10403111059)) (node (lf 532525) (lf 1117002666804314152) (lf 999913479773864006) (lf 532525)) (node (lf 14698569923) (lf 1035953265466703956) (lf 14698569923) (lf 14698569923)) (node (lf 3113076) (lf 138002669551686) (lf 3113076) (lf 3113076))) (node (node (lf 120409073868947) (lf 102261695397899) (lf 999900282413105174) (lf 120409073868947)) (node (lf 12953559213) (lf 9150503889449974857772) (lf 12953559213) (lf 12953559213)) (node (lf 123710025212121) (lf 1130514566271811592) (lf 123710025212121) (lf 123710025212121)) (node (lf 3293463) (lf 5903633718300100444168) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1409392645) (lf 3375437) (lf 1071971069651173384) (lf 1409392645)) (node (lf 3422871587) (lf 136347495776267) (lf 972885282389524512) (lf 3422871587)) (node (lf 98531217821735768226848774) (lf 136347495776308) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8121032807) (lf 1130496975293464602) (lf 8121032807) (lf 8121032807))) (node (node (lf 139275) (lf 3375485) (lf 8781415867995595816972) (lf 139275)) (node (lf 837765199746654346) (lf 837764092583575592) (lf 936857585553293354) (lf 837765199746654346)) (node (lf 130305886871749) (lf 1117002666804412488) (lf 130305886871749) (lf 130305886871749)) (node (lf 2056437) (lf 1130507971483648042) (lf 2056437) (lf 2056437))) (node (node (lf 85771907383428) (lf 837764092583575563) (lf 8191237155624174780436) (lf 85771907383428)) (node (lf 1387172460461703188) (lf 7114244136) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 16711885001) (lf 136347495776342) (lf 16711885001) (lf 16711885001)) (node (lf 7986864223) (lf 1130534361910591562) (lf 7986864223) (lf 7986864223))) (node (node (lf 88521223397517) (lf 1026926277485690944) (lf 1071971070590697494) (lf 88521223397517)) (node (lf 12819325087) (lf 8412724198492798189612) (lf 12819325087) (lf 12819325087)) (node (lf 9445746397716005126304) (lf 1130493675819008012) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3244321) (lf 936833394015420424) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1105927) (lf 3440987) (lf 7453151215494289850380) (lf 1105927)) (node (lf 55528357437477) (lf 774704903586414620) (lf 7305658340891777351716) (lf 55528357437477)) (node (lf 1477237857281671176) (lf 1008908577555529786) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 136904835899593) (lf 134702523744288) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1433739) (lf 9060384779) (lf 8560181039900245147660) (lf 1433739)) (node (lf 846771849111306380) (lf 5771788328) (lf 1071964475802632260) (lf 846771849111306380)) (node (lf 1695823) (lf 9150620998433449492552) (lf 1695823) (lf 1695823)) (node (lf 958565) (lf 16443375800) (lf 958565) (lf 958565))) (node (node (lf 12416376969) (lf 105557411659787) (lf 5903651740395191353366) (lf 12416376969)) (node (lf 1107989974287270038) (lf 864785690750517292) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9224371956933029675162) (lf 1117019159479009382) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227907) (lf 1130531064717836382) (lf 3227907) (lf 3227907))) (node (node (lf 2214846487) (lf 981896874993221643) (lf 8191102050933888303130) (lf 2214846487)) (node (lf 1597507) (lf 105558888153140) (lf 1597507) (lf 1597507)) (node (lf 13134604255219359170628) (lf 1103509461450686476) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3309867) (lf 6272631650169745866760) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 155659) (lf 3522875) (lf 936842190108573704) (lf 155659)) (node (lf 35736342749213) (lf 7114244107) (lf 8781650062872800903194) (lf 35736342749213)) (node (lf 55530505183301) (lf 112157300195380) (lf 55530505183301) (lf 55530505183301)) (node (lf 56631493189671) (lf 1103512760522489876) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 106507) (lf 3408231) (lf 8191048000041778364428) (lf 106507)) (node (lf 15503515811) (lf 9150449837458353291292) (lf 909828290939273254) (lf 15503515811)) (node (lf 8560226109437932765320) (lf 981890277923520576) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449960527) (lf 138001058660388) (lf 7449960527) (lf 7449960527))) (node (node (lf 14026940553) (lf 94560953106443) (lf 936833394820726804) (lf 14026940553)) (node (lf 12819226791) (lf 1026926274868150312) (lf 972886383914434622) (lf 12819226791)) (node (lf 114912724066449) (lf 126450683002964) (lf 114912724066449) (lf 114912724066449)) (node (lf 136905775456473) (lf 1130534361105285182) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 50031738724379) (lf 864793387331960843) (lf 828753600967917590) (lf 50031738724379)) (node (lf 105015911276715) (lf 8486367059599694495788) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025195679) (lf 1103473177297993736) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162383) (lf 5903624711100845686792) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1204363) (lf 3227975) (lf 972885280778911752) (lf 1204363)) (node (lf 15100813469) (lf 1117015861950873696) (lf 8781415878990712094752) (lf 15100813469)) (node (lf 1026932878649892996) (lf 1035947767908483124) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 135805726941351) (lf 114359276576790) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 95118293082253) (lf 3359091) (lf 7305658327697637818380) (lf 95118293082253)) (node (lf 32438747488291) (lf 8265123215508996046876) (lf 999913477626380326) (lf 32438747488291)) (node (lf 981896882577490058) (lf 1008911876761583680) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 24696963176) (lf 1130511269750145062) (lf 24696963176) (lf 24696963176))) (node (node (lf 14161240211) (lf 125353654517800) (lf 8560036929110215540756) (lf 14161240211)) (node (lf 532497) (lf 1035940071326973992) (lf 1071975471858434118) (lf 532497)) (node (lf 1531287650685304852) (lf 1117019159478976596) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2056381) (lf 1130525565549002822) (lf 2056381) (lf 2056381))) (node (node (lf 8043618171440365453450) (lf 1116994970222805003) (lf 972881983183503382) (lf 8043618171440365453450)) (node (lf 1564735) (lf 94565114216492) (lf 1564735) (lf 1564735)) (node (lf 123710025179297) (lf 138003205914632) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244315) (lf 7231799291609604079624) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630814725) (lf 3375445) (lf 8781650052977196253192) (lf 4630814725)) (node (lf 11208532131) (lf 837755296490520604) (lf 936857584882204704) (lf 11208532131)) (node (lf 927851487757353094) (lf 8265006138411358617658) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 66527500754985) (lf 1103490770692259866) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 253963) (lf 3473789) (lf 114361558466572) (lf 253963)) (node (lf 3020251173) (lf 94563637493800) (lf 1071975469979385898) (lf 3020251173)) (node (lf 130306155323589) (lf 1035937872303800392) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056439) (lf 138002669322282) (lf 2056439) (lf 2056439))) (node (node (lf 1252047977422446598) (lf 94563771711499) (lf 8191246162823429537812) (lf 1252047977422446598)) (node (lf 12819308711) (lf 119853881704488) (lf 12819308711) (lf 12819308711)) (node (lf 52232909840411) (lf 1026940568922259546) (lf 52232909840411) (lf 52232909840411)) (node (lf 210014640652382) (lf 138003609157726) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 103914386186381) (lf 105560230330379) (lf 8560289131788860375062) (lf 103914386186381)) (node (lf 175926223028256) (lf 8486529189186280128556) (lf 175926223028256) (lf 175926223028256)) (node (lf 6913040483) (lf 134702523580428) (lf 6913040483) (lf 6913040483)) (node (lf 3162407) (lf 6125039683181291503624) (lf 3162407) (lf 3162407)))) (node (node (node (lf 581639) (lf 3277151) (lf 8559955859918876213260) (lf 581639)) (node (lf 125905692565667) (lf 774704904928591900) (lf 7010528450110397169700) (lf 125905692565667)) (node (lf 110514274869385) (lf 981886980462428218) (lf 110514274869385) (lf 110514274869385)) (node (lf 136355080093896) (lf 891800695001890848) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1695879) (lf 774704900767711243) (lf 118761215590412) (lf 1695879)) (node (lf 8707709974640019669132) (lf 126450682724392) (lf 999907981276201030) (lf 8707709974640019669132)) (node (lf 6375989319) (lf 1035940071327039564) (lf 6375989319) (lf 6375989319)) (node (lf 2007269) (lf 138003608961118) (lf 2007269) (lf 2007269))) (node (node (lf 12416458901) (lf 112155286732811) (lf 7305604289999667413014) (lf 12416458901)) (node (lf 1581241) (lf 981879282806980652) (lf 1581241) (lf 1581241)) (node (lf 15101305051) (lf 137999716098084) (lf 15101305051) (lf 15101305051)) (node (lf 3293443) (lf 1130534363923857512) (lf 3293443) (lf 3293443))) (node (node (lf 4228112411) (lf 1117004867103031372) (lf 882806692369694746) (lf 4228112411)) (node (lf 5570650179) (lf 105560230330420) (lf 5570650179) (lf 5570650179)) (node (lf 128108474425541) (lf 1130488178797658132) (lf 128108474425541) (lf 128108474425541)) (node (lf 3178801) (lf 7453223270889304653832) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548883) (lf 3277119) (lf 882806691161735176) (lf 548883)) (node (lf 53330676293661) (lf 1008926169741606919) (lf 7010501426313609642016) (lf 53330676293661)) (node (lf 97926681079912863791333380) (lf 123151745450036) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407277777123) (lf 1130491477466808342) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1155211) (lf 3359083) (lf 7305631306099873546252) (lf 1155211)) (node (lf 22542605918217) (lf 918820091662532636) (lf 1044936279760633894) (lf 22542605918217)) (node (lf 58829979639883) (lf 981890277923536960) (lf 58829979639883) (lf 58829979639883)) (node (lf 909359) (lf 1130514568150859812) (lf 909359) (lf 909359))) (node (node (lf 1812111379) (lf 102258474024971) (lf 936836693355659284) (lf 1812111379)) (node (lf 3154485289) (lf 918844280247222312) (lf 972886384317087812) (lf 3154485289)) (node (lf 941365585509941392) (lf 1026940568519524436) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 136904835801273) (lf 134704671522884) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 85232590831888008332066826) (lf 102263641784378) (lf 8191102048734865047574) (lf 85232590831888008332066826)) (node (lf 9224227824150620029098) (lf 900814489246040108) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1008928926708908190) (lf 138001058430984) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293455) (lf 7305577260705321746440) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597587) (lf 3408201) (lf 8560181037701221892104) (lf 1597587)) (node (lf 15101075617) (lf 125351439925259) (lf 118759605141536) (lf 15101075617)) (node (lf 56629748359235) (lf 1035951066443415604) (lf 56629748359235) (lf 56629748359235)) (node (lf 8781695141208057757862) (lf 138003206029334) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 112710479093893) (lf 3408249) (lf 8191102043237306908684) (lf 112710479093893)) (node (lf 90068884478223274941366282) (lf 8412724189696705167388) (lf 1071975469710950438) (lf 90068884478223274941366282)) (node (lf 182524098199620) (lf 9150620994035402981440) (lf 182524098199620) (lf 182524098199620)) (node (lf 974947) (lf 134704134406182) (lf 974947) (lf 974947))) (node (node (lf 46732801122323) (lf 9060565032) (lf 891813891221798932) (lf 46732801122323)) (node (lf 3557187619) (lf 123151745450024) (lf 122060287901790) (lf 3557187619)) (node (lf 47834326425623) (lf 119853881704534) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105533) (lf 134704134701130) (lf 2105533) (lf 2105533))) (node (node (lf 18143888236557) (lf 105562176651328) (lf 8191237156723686408214) (lf 18143888236557)) (node (lf 4362592287) (lf 1026915279752052780) (lf 4362592287) (lf 4362592287)) (node (lf 123709890961617) (lf 1103509461182251016) (lf 123709890961617) (lf 123709890961617)) (node (lf 3375389) (lf 8191029983444245594120) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221568645) (lf 3490133) (lf 5903624713299868942348) (lf 13221568645)) (node (lf 11476983971) (lf 981870486713860124) (lf 118761215754272) (lf 11476983971)) (node (lf 1035941177349128326) (lf 8265042167208377647162) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7047258153) (lf 138002669191194) (lf 7047258153) (lf 7047258153))) (node (node (lf 647215) (lf 3383707) (lf 7305766414088694906892) (lf 647215)) (node (lf 1351104630041640972) (lf 1026915279751708712) (lf 114361961480254) (lf 1351104630041640972)) (node (lf 121509793800333) (lf 981894677043822664) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056419) (lf 1130531061228175402) (lf 2056419) (lf 2056419))) (node (node (lf 10671546515) (lf 1026915282369413164) (lf 8560199058696801173524) (lf 10671546515)) (node (lf 16577405095) (lf 123152416636968) (lf 16577405095) (lf 16577405095)) (node (lf 1558297154224209946) (lf 1117012562409242714) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 17249018081) (lf 134706148016238) (lf 17249018081) (lf 17249018081))) (node (node (lf 6936696433977169445004) (lf 918844284206678088) (lf 7010483408616565243930) (lf 6936696433977169445004)) (node (lf 106115557171361) (lf 1116987273641803820) (lf 106115557171361) (lf 106115557171361)) (node (lf 7181459491) (lf 1103490769752735756) (lf 7181459491) (lf 7181459491)) (node (lf 3309863) (lf 7231844327605877866504) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1630343) (lf 3408225) (lf 6272568601973985820684) (lf 1630343)) (node (lf 1026915284114751620) (lf 981870486713958428) (lf 118759605174308) (lf 1026915284114751620)) (node (lf 119310502125705) (lf 1008908578226700346) (lf 119310502125705) (lf 119310502125705)) (node (lf 58830516477995) (lf 138002669240352) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 7600842271574581133446) (lf 864776894657298443) (lf 999917873928060940) (lf 7600842271574581133446)) (node (lf 385063) (lf 900822184887795752) (lf 1044946176573243466) (lf 385063)) (node (lf 14027448519) (lf 112157300277324) (lf 14027448519) (lf 14027448519)) (node (lf 8121147479) (lf 138004682702958) (lf 8121147479) (lf 8121147479))) (node (node (lf 14564139157) (lf 5771788299) (lf 828750302432985110) (lf 14564139157)) (node (lf 1531963) (lf 7084387488397454164012) (lf 1531963) (lf 1531963)) (node (lf 15101304989) (lf 138004682154094) (lf 15101304989) (lf 15101304989)) (node (lf 3383707) (lf 5903588682303826657288) (lf 3383707) (lf 3383707))) (node (node (lf 6375858207) (lf 125351037141003) (lf 999900282681540634) (lf 6375858207)) (node (lf 14161584323) (lf 109956934729780) (lf 14161584323) (lf 14161584323)) (node (lf 130307766132901) (lf 1103473178103300116) (lf 130307766132901) (lf 130307766132901)) (node (lf 3309873) (lf 7010510420318724866056) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138821) (lf 3440961) (lf 118759604944904) (lf 1138821)) (node (lf 87046201075363972919820304) (lf 119856096428122) (lf 7231871362397781671968) (lf 87046201075363972919820304)) (node (lf 112713432342661) (lf 136347495596084) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407277777095) (lf 1130496975025029142) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1155085) (lf 3506539) (lf 8781370831999322030092) (lf 1155085)) (node (lf 57727112241161) (lf 1026906483659014172) (lf 936856485773213734) (lf 57727112241161)) (node (lf 99740291233317385855918090) (lf 1116998268757917760) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7449927759) (lf 1130525563267301412) (lf 7449927759) (lf 7449927759))) (node (node (lf 5570256915) (lf 109960223064104) (lf 936838892378947604) (lf 5570256915)) (node (lf 532527) (lf 1008916274136809512) (lf 999913479639646276) (lf 532527)) (node (lf 1728595) (lf 1026943867054456916) (lf 1728595) (lf 1728595)) (node (lf 9187586568371679461560) (lf 1130534361507938372) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 102814874558611) (lf 1008908580172857402) (lf 891813891356016662) (lf 102814874558611)) (node (lf 9224227823600260169882) (lf 9150485875051465343020) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 23623114846) (lf 1130511267736879112) (lf 23623114846) (lf 23623114846)) (node (lf 3162391) (lf 8191020976244990836744) (lf 3162391) (lf 3162391)))) (node (node (node (lf 872488965) (lf 3244363) (lf 8191264170624869285896) (lf 872488965)) (node (lf 2885984291) (lf 126450951569419) (lf 936853186835628064) (lf 2885984291)) (node (lf 56630687883331) (lf 125351439925300) (lf 56630687883331) (lf 56630687883331)) (node (lf 1908841) (lf 1130534358420930582) (lf 1908841) (lf 1908841))) (node (node (lf 7526974222789667537028) (lf 3506553) (lf 7305676342096147333132) (lf 7526974222789667537028)) (node (lf 102815948431523) (lf 9150611967044938924060) (lf 999900283755282474) (lf 102815948431523)) (node (lf 121510062301387) (lf 109956934828104) (lf 121510062301387) (lf 121510062301387)) (node (lf 811059) (lf 1103509463195516966) (lf 811059) (lf 811059))) (node (node (lf 10182836931262867980292) (lf 136348770959400) (lf 7305766418486741418004) (lf 10182836931262867980292)) (node (lf 1466515) (lf 119852807929896) (lf 1044957173837004894) (lf 1466515)) (node (lf 12618104422856248672278) (lf 125351439925334) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1941725) (lf 999910175803162698) (lf 1941725) (lf 1941725))) (node (node (lf 1279039888305635340) (lf 981890277923356683) (lf 936859783234404374) (lf 1279039888305635340)) (node (lf 106115691405487) (lf 8412697176895033917484) (lf 106115691405487) (lf 106115691405487)) (node (lf 141302345375905) (lf 1103463281961631756) (lf 141302345375905) (lf 141302345375905)) (node (lf 3490077) (lf 6272586614173472079880) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074183301) (lf 3424599) (lf 828743704692031500) (lf 11074183301)) (node (lf 15235113123) (lf 1116978477548240924) (lf 999917875270238240) (lf 15235113123)) (node (lf 57729259986953) (lf 9150503897146556252218) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751456828358694338600) (lf 1130534358689366042) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1302673) (lf 3506559) (lf 972885281047347212) (lf 1302673)) (node (lf 103915460059277) (lf 105557411659816) (lf 114362364133444) (lf 103915460059277)) (node (lf 8707800064226900869260) (lf 1008916274808094792) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859763) (lf 134703463465030) (lf 1859763) (lf 1859763))) (node (node (lf 14563860629) (lf 1116987273641295879) (lf 1071971070456479764) (lf 14563860629)) (node (lf 12819161239) (lf 1117018059967332392) (lf 12819161239) (lf 12819161239)) (node (lf 122610245066907) (lf 9150621011627589025888) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162371) (lf 134705745428584) (lf 3162371) (lf 3162371))) (node (node (lf 8117414155484147122316) (lf 1026930675263766600) (lf 828753601236353050) (lf 8117414155484147122316)) (node (lf 9445602264933595545760) (lf 1116994970222805044) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15504007363) (lf 138002669076492) (lf 15504007363) (lf 15504007363)) (node (lf 3162411) (lf 972865489569316872) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740061023700435124228) (lf 3539297) (lf 972859992279531532) (lf 9740061023700435124228)) (node (lf 1368103) (lf 7527109337371195686940) (lf 972886382169604132) (lf 1368103)) (node (lf 114912455598217) (lf 9150620990736868098106) (lf 114912455598217) (lf 114912455598217)) (node (lf 1630361895557480490) (lf 1130525562998865952) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 139277) (lf 85770967367708) (lf 7231799298206673846292) (lf 139277)) (node (lf 4228243499) (lf 1035930175722176552) (lf 130855843856494) (lf 4228243499)) (node (lf 14966972619) (lf 1008918473831350348) (lf 14966972619) (lf 14966972619)) (node (lf 16712130791) (lf 134704134602814) (lf 16712130791) (lf 16712130791))) (node (node (lf 14564139145) (lf 125351036878859) (lf 936836693489877014) (lf 14564139145)) (node (lf 32439015923739) (lf 837764095804915756) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510338139) (lf 1130484879457419272) (lf 6510338139) (lf 6510338139)) (node (lf 3260681) (lf 828739306377019400) (lf 3260681) (lf 3260681))) (node (node (lf 14966595743) (lf 136348502523988) (lf 936856484967907354) (lf 14966595743)) (node (lf 15235342531) (lf 109958276907060) (lf 15235342531) (lf 15235342531)) (node (lf 9003074085041039229092) (lf 138001058529300) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3473717) (lf 936839991085285384) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 548869) (lf 3440955) (lf 7010528434717234380808) (lf 548869)) (node (lf 14966579351) (lf 123154362794070) (lf 118761215705114) (lf 14966579351)) (node (lf 46734143692867) (lf 1008918473160097844) (lf 46734143692867) (lf 46734143692867)) (node (lf 61029942616135) (lf 134704671129620) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 13490069641) (lf 3506533) (lf 7010456379322219577356) (lf 13490069641)) (node (lf 10847144904496058220550) (lf 7379562406379015110684) (lf 855785095410728998) (lf 10847144904496058220550)) (node (lf 128107132035209) (lf 918839884214009920) (lf 128107132035209) (lf 128107132035209)) (node (lf 1957999) (lf 1130494776941264932) (lf 1957999) (lf 1957999))) (node (node (lf 10805715085) (lf 1116978478823964700) (lf 8559964871516177481748) (lf 10805715085)) (node (lf 11745452199) (lf 105558888153128) (lf 1071978769453793374) (lf 11745452199)) (node (lf 114912858317001) (lf 119852807929940) (lf 114912858317001) (lf 114912858317001)) (node (lf 206716307161204) (lf 1103509464806129726) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 972878685320429704) (lf 136348502523956) (lf 936838892513165334) (lf 972878685320429704)) (node (lf 105016045559979) (lf 8043645201829859950636) (lf 105016045559979) (lf 105016045559979)) (node (lf 6376087583) (lf 1130491476527284232) (lf 6376087583) (lf 6376087583)) (node (lf 3244301) (lf 972854494452875272) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204359) (lf 3227973) (lf 936853185225015304) (lf 1204359)) (node (lf 12953329823) (lf 1035951068658057312) (lf 8560036935707285307424) (lf 12953329823)) (node (lf 8412634141899923931268) (lf 136347495612468) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143526599) (lf 1130511268676403222) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 81000833945388945089052676) (lf 3441009) (lf 972867688861040652) (lf 81000833945388945089052676)) (node (lf 10920940888539839889416) (lf 1026906483659030556) (lf 972886382303821862) (lf 10920940888539839889416)) (node (lf 8043708269824413548682) (lf 9150566950839874437184) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407076245678) (lf 138001058676774) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 12013723795) (lf 119855827861544) (lf 936839991890591764) (lf 12013723795)) (node (lf 4362412049) (lf 112155823800360) (lf 1071971073811923014) (lf 4362412049)) (node (lf 14698569875) (lf 125351439925332) (lf 14698569875) (lf 14698569875)) (node (lf 2105595) (lf 134704671539270) (lf 2105595) (lf 2105595))) (node (node (lf 6862900449933387776138) (lf 102263910383674) (lf 1044936278686892054) (lf 6862900449933387776138)) (node (lf 12953559197) (lf 94563772039212) (lf 12953559197) (lf 12953559197)) (node (lf 123710025212113) (lf 134704134160392) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326231) (lf 6051207670890045292552) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2483134469) (lf 3391821) (lf 999917873659625480) (lf 2483134469)) (node (lf 6644097059) (lf 136348770959466) (lf 8191237162221244547104) (lf 6644097059)) (node (lf 98531217821735768159698950) (lf 7379562422871689527354) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274569) (lf 138001058578458) (lf 7047274569) (lf 7047274569))) (node (node (lf 253969) (lf 3391869) (lf 882806691430170636) (lf 253969)) (node (lf 837764100167843978) (lf 864785690750451752) (lf 972886382572257322) (lf 837764100167843978)) (node (lf 112713566560397) (lf 981894675970048072) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 1130511270018580522) (lf 2007267) (lf 2007267))) (node (node (lf 1237015) (lf 864785690750451723) (lf 7453376399873705295892) (lf 1237015)) (node (lf 11363716796102272647188) (lf 136347495612456) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 136354476007624) (lf 8412724223781565628506) (lf 136354476007624) (lf 136354476007624)) (node (lf 7986864191) (lf 16443441360) (lf 7986864191) (lf 7986864191))) (node (node (lf 103914654638235) (lf 1035933476472012864) (lf 999917874599149590) (lf 103914654638235)) (node (lf 864796144299262110) (lf 8486511174787770613804) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9445746397715736690848) (lf 747674511809495052) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3277089) (lf 972862191034384392) (lf 3277089) (lf 3277089)))) (node (node (node (lf 73735) (lf 3473755) (lf 936830095748923404) (lf 73735)) (node (lf 55528894308389) (lf 8264916049926136627228) (lf 936839992964333604) (lf 55528894308389)) (node (lf 114912455614661) (lf 1116994970223034426) (lf 114912455614661) (lf 114912455614661)) (node (lf 1117020816129425608) (lf 138001058627616) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1695883) (lf 9060401163) (lf 972888579582279692) (lf 1695883)) (node (lf 1062952877763674276) (lf 119852807651368) (lf 909835988728627270) (lf 1062952877763674276)) (node (lf 5302214727) (lf 1117002666804592712) (lf 5302214727) (lf 5302214727)) (node (lf 958549) (lf 16846028984) (lf 958549) (lf 958549))) (node (node (lf 14563860617) (lf 105562444922932) (lf 828747003898052630) (lf 14563860617)) (node (lf 1107986675349635222) (lf 900814488306352172) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9224371956933029609626) (lf 137997837049864) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3252619) (lf 1071978764957499486) (lf 3252619) (lf 3252619))) (node (node (lf 4228128799) (lf 1008918473160097803) (lf 7305676349792728727578) (lf 4228128799)) (node (lf 4765294659) (lf 981890277923356724) (lf 4765294659) (lf 4765294659)) (node (lf 13134604255219359170596) (lf 1130534357749841932) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3375405) (lf 828752500516749320) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 286731) (lf 3162431) (lf 8191120055436793167880) (lf 286731)) (node (lf 53328528793629) (lf 136348502523990) (lf 6125057710773940551712) (lf 53328528793629)) (node (lf 55531042054213) (lf 1117004865827602484) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808136231) (lf 1130534358286712852) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 221195) (lf 3424615) (lf 8781343810401557757964) (lf 221195)) (node (lf 15503581351) (lf 900805693153017884) (lf 114361558679590) (lf 15503581351)) (node (lf 8560262138234951729288) (lf 1008911876090396736) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 909415) (lf 1130507971080994852) (lf 909415) (lf 909415))) (node (node (lf 14027071633) (lf 94567328481320) (lf 8191048004439824875540) (lf 14027071633)) (node (lf 16040452263) (lf 1035933474257109032) (lf 936859785918758974) (lf 16040452263)) (node (lf 123709085556881) (lf 7114244180) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303956185305) (lf 1103490773510832196) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 50031738740763) (lf 900822184887795723) (lf 7231871356900223533078) (lf 50031738740763)) (node (lf 105015911276699) (lf 864785693569187884) (lf 105015911276699) (lf 105015911276699)) (node (lf 123160269373646) (lf 1130494775062216712) (lf 123160269373646) (lf 123160269373646)) (node (lf 3211535) (lf 6124985639985762959368) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335435) (lf 3260743) (lf 8191237149027105013768) (lf 1335435)) (node (lf 106113677893777) (lf 1117015860944044043) (lf 882806692772347936) (lf 106113677893777)) (node (lf 1630279) (lf 119853881704500) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 134704134275094) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112710479126669) (lf 3391859) (lf 7453232280287582666764) (lf 112710479126669)) (node (lf 58827831894059) (lf 8412697168098940895260) (lf 1044949473900167206) (lf 58827831894059)) (node (lf 981897982089117834) (lf 9150593972437638709312) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974965) (lf 1103490771497566246) (lf 974965) (lf 974965))) (node (node (lf 7748434236364146507923) (lf 126452897726504) (lf 936842190913880084) (lf 7748434236364146507923)) (node (lf 11215908652483279650832) (lf 1117004865827602472) (lf 8781695123058330501190) (lf 11215908652483279650832)) (node (lf 12544308434414017740820) (lf 136347495776340) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2105589) (lf 1103509465343000646) (lf 2105589) (lf 2105589))) (node (node (lf 8043618172539877081226) (lf 1116994971498381370) (lf 8560145016600784257046) (lf 8043618172539877081226)) (node (lf 35738356244527) (lf 1116987273641623596) (lf 35738356244527) (lf 35738356244527)) (node (lf 141302345490641) (lf 999873891919446024) (lf 141302345490641) (lf 141302345490641)) (node (lf 3277083) (lf 7453160220494521352200) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9463472261) (lf 3391829) (lf 8781695088973470040072) (lf 9463472261)) (node (lf 11476967587) (lf 900805692213231644) (lf 972886381901168672) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 864793390150582330) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273269289) (lf 1130512368456482842) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 385035) (lf 3506557) (lf 999900281742016524) (lf 385035)) (node (lf 3020251149) (lf 94563771711528) (lf 882809992917844030) (lf 3020251149)) (node (lf 114912724033677) (lf 109958277021768) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023651) (lf 134704671309866) (lf 2023651) (lf 2023651))) (node (node (lf 10256777031044682629126) (lf 1008900883591462956) (lf 8560181044298291658772) (lf 10256777031044682629126)) (node (lf 12819308695) (lf 1117012562409111592) (lf 12819308695) (lf 12819308695)) (node (lf 50033349713947) (lf 9150612001129799385178) (lf 50033349713947) (lf 50033349713947)) (node (lf 210014640652350) (lf 134705745363048) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 121506572230797) (lf 1116998269764829248) (lf 8781695096670051434518) (lf 121506572230797)) (node (lf 106115691421857) (lf 9150611975841031946284) (lf 106115691421857) (lf 106115691421857)) (node (lf 7181475939) (lf 138001058463756) (lf 7181475939) (lf 7181475939)) (node (lf 3211559) (lf 6272613635771236352008) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1122439) (lf 3318163) (lf 8781316788803793485836) (lf 1122439)) (node (lf 125905692565637) (lf 9150359765465805717532) (lf 882806693040783396) (lf 125905692565637)) (node (lf 119311039013063) (lf 9150566947541339553850) (lf 119311039013063) (lf 119311039013063)) (node (lf 136355080077512) (lf 1130512368859136032) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1433759) (lf 774704907143184412) (lf 999913475881549836) (lf 1433759)) (node (lf 1062952877763625100) (lf 7113965608) (lf 1044943977549987910) (lf 1062952877763625100)) (node (lf 7449731143) (lf 112157300260940) (lf 7449731143) (lf 7449731143)) (node (lf 2023543) (lf 134705745166440) (lf 2023543) (lf 2023543))) (node (node (lf 14563942549) (lf 9060384820) (lf 972862191973908502) (lf 14563942549)) (node (lf 16711688377) (lf 1008900880973856812) (lf 16711688377) (lf 16711688377)) (node (lf 14832853197) (lf 138000118751274) (lf 14832853197) (lf 14832853197)) (node (lf 3318163) (lf 5460866824533992112136) (lf 3318163) (lf 3318163))) (node (node (lf 6375596059) (lf 9060401236) (lf 891813891624452122) (lf 6375596059)) (node (lf 6644392003) (lf 1116998268757737524) (lf 6644392003) (lf 6644392003)) (node (lf 128108474425509) (lf 1103469879568367636) (lf 128108474425509) (lf 128108474425509)) (node (lf 3211569) (lf 972867688592605192) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548899) (lf 3309887) (lf 891813890416492552) (lf 548899)) (node (lf 53330676293649) (lf 1008926169741606923) (lf 7305649331493499338784) (lf 53330676293649)) (node (lf 125907571876035) (lf 125351037141044) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108608643271) (lf 1130493676490096662) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1269899) (lf 3391851) (lf 936836692818788364) (lf 1269899)) (node (lf 57727112241189) (lf 8486421093999130017820) (lf 1071957877524906022) (lf 57727112241189)) (node (lf 58829979607107) (lf 1008911876090413120) (lf 58829979607107) (lf 58829979607107)) (node (lf 7449960551) (lf 134704134389796) (lf 7449960551) (lf 7449960551))) (node (node (lf 1812127763) (lf 102263909990440) (lf 8191075026037589147668) (lf 1812127763)) (node (lf 4362461229) (lf 109956800512040) (lf 936859786321412164) (lf 4362461229)) (node (lf 1008921229322190992) (lf 1035947767908483156) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 9445854497302812360920) (lf 138003206406212) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 85232590957989897477251082) (lf 102260353220619) (lf 936842191048097814) (lf 85232590957989897477251082)) (node (lf 9224227824150620029082) (lf 8265042159511796252716) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123160269275294) (lf 1103486371437723656) (lf 123160269275294) (lf 123160269275294)) (node (lf 3326223) (lf 7453151213295266594824) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597603) (lf 3457353) (lf 8781541966586139164680) (lf 1597603)) (node (lf 8265006124671624773776) (lf 125353654567012) (lf 999900283084193824) (lf 8265006124671624773776)) (node (lf 47834058006599) (lf 123152416636980) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076843046387410583718) (lf 1130525562327777302) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 112711552835717) (lf 3424633) (lf 8560036924712169029644) (lf 112711552835717)) (node (lf 90068884532267570048622602) (lf 8486511165991677591580) (lf 8560289140584953397286) (lf 90068884532267570048622602)) (node (lf 182524098199564) (lf 1116998268758081600) (lf 182524098199564) (lf 182524098199564)) (node (lf 974931) (lf 138002669289510) (lf 974931) (lf 974931))) (node (node (lf 29139004465157) (lf 9329000488) (lf 114361558532116) (lf 29139004465157)) (node (lf 3557187603) (lf 125351037141032) (lf 127557846040680) (lf 3557187603)) (node (lf 52232641372183) (lf 1117012562409111638) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007277) (lf 138002669584458) (lf 2007277) (lf 2007277))) (node (node (lf 15944730714125) (lf 105558753935371) (lf 936857584211116054) (lf 15944730714125)) (node (lf 4228341791) (lf 94565114232876) (lf 4228341791) (lf 4228341791)) (node (lf 123709890896033) (lf 1130531058946473992) (lf 123709890896033) (lf 123709890896033)) (node (lf 3391773) (lf 8559964864919107715080) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000375941) (lf 3539285) (lf 6051198665889813790732) (lf 10000375941)) (node (lf 12013854883) (lf 1008892084880736284) (lf 999913477223727136) (lf 12013854883)) (node (lf 1646665) (lf 9150485882748046737466) (lf 1646665) (lf 1646665)) (node (lf 8121032777) (lf 138003206062106) (lf 8121032777) (lf 8121032777))) (node (node (lf 81605370723245044590002182) (lf 3408255) (lf 7453340366678639755276) (lf 81605370723245044590002182)) (node (lf 103915460059301) (lf 1035922479140667432) (lf 118760007991358) (lf 103915460059301)) (node (lf 130305886822541) (lf 9150566955237920948296) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056403) (lf 1130534359763107882) (lf 2056403) (lf 2056403))) (node (node (lf 10805764245) (lf 1035922481624170540) (lf 118761215655956) (lf 10805764245)) (node (lf 12819259559) (lf 1117015860944044072) (lf 12819259559) (lf 12819259559)) (node (lf 1558295504352788506) (lf 1026943867457142880) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 17249018049) (lf 138004682899566) (lf 17249018049) (lf 17249018049))) (node (node (lf 8117288054694580748428) (lf 109960223162440) (lf 7305631313796454940698) (lf 8117288054694580748428)) (node (lf 141300197695649) (lf 900822184887795764) (lf 141300197695649) (lf 141300197695649)) (node (lf 15504023779) (lf 1130512367516958732) (lf 15504023779) (lf 15504023779)) (node (lf 3408169) (lf 7305631303900850290696) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1122313) (lf 3440993) (lf 7231799293808627335180) (lf 1122313)) (node (lf 125355399856260) (lf 1026906483658752028) (lf 1044936279626416164) (lf 125355399856260)) (node (lf 128106595147913) (lf 9150593969139103825978) (lf 128106595147913) (lf 128106595147913)) (node (lf 1630363545429098570) (lf 134704671227936) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1187857) (lf 918820094950866972) (lf 5903633724897170210836) (lf 1187857)) (node (lf 516143) (lf 102260353220648) (lf 14497218744) (lf 516143)) (node (lf 14966989007) (lf 1117004865827684428) (lf 14966989007) (lf 14966989007)) (node (lf 974951) (lf 1130511271360757822) (lf 974951) (lf 974951))) (node (node (lf 12416458889) (lf 119852807651339) (lf 7010483406417541988374) (lf 12416458889)) (node (lf 34638576115755) (lf 7379535393577343860780) (lf 34638576115755) (lf 34638576115755)) (node (lf 14832738461) (lf 1103458883646619656) (lf 14832738461) (lf 14832738461)) (node (lf 3178761) (lf 6051162634893771505672) (lf 3178761) (lf 3178761))) (node (node (lf 10805829787) (lf 126450682986507) (lf 7305766421785276301338) (lf 10805829787)) (node (lf 15235326147) (lf 981894675969933364) (lf 15235326147) (lf 15235326147)) (node (lf 128108474179749) (lf 1130494775867523092) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375413) (lf 7231871349203642138632) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 999900281473581064) (lf 1204357)) (node (lf 10625756967207516225552) (lf 1117012562409111559) (lf 7305658338692754096160) (lf 10625756967207516225552)) (node (lf 125907571875973) (lf 119852807929908) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407277777063) (lf 138001058545686) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 42333143965709) (lf 3539307) (lf 6125057699778824273932) (lf 42333143965709)) (node (lf 2751766537) (lf 85769021194268) (lf 972885282792177702) (lf 2751766537)) (node (lf 99740291233317385788735498) (lf 8265123235300205346880) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040902862) (lf 1103509463061299236) (lf 16040902862) (lf 16040902862))) (node (node (lf 10403094675) (lf 112155286634507) (lf 8191093040436098662420) (lf 10403094675)) (node (lf 4362444841) (lf 1026930672914726952) (lf 999917877686157380) (lf 4362444841)) (node (lf 5839167571) (lf 1035951066443415636) (lf 5839167571) (lf 5839167571)) (node (lf 9445854496202495295672) (lf 1130514570432561222) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 120407060603027) (lf 1026922976333217803) (lf 909828289865531414) (lf 120407060603027)) (node (lf 12953559227) (lf 8265060173910305767468) (lf 12953559227) (lf 12953559227)) (node (lf 193520556818464) (lf 1103490769484300296) (lf 193520556818464) (lf 193520556818464)) (node (lf 3211543) (lf 8559955857719852957704) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1409359877) (lf 3260747) (lf 118761215557640) (lf 1409359877)) (node (lf 3422855203) (lf 1117019160485757030) (lf 8560145022098342395936) (lf 3422855203)) (node (lf 56630687948871) (lf 1117018059967332404) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047274597) (lf 1130491477735243802) (lf 7047274597) (lf 7047274597))) (node (node (lf 7527046280383705464964) (lf 3539321) (lf 7453250294686092181516) (lf 7527046280383705464964)) (node (lf 102816082649251) (lf 1035913683316555804) (lf 1044936280029069354) (lf 102816082649251)) (node (lf 130306155323595) (lf 1026930672914825288) (lf 130306155323595) (lf 130306155323595)) (node (lf 679987) (lf 1130531060959739942) (lf 679987) (lf 679987))) (node (node (lf 10182981046450943836164) (lf 94567060111404) (lf 7305793440084505690132) (lf 10182981046450943836164)) (node (lf 12550824099) (lf 123151745466408) (lf 1071978771601277022) (lf 12550824099)) (node (lf 136904298930377) (lf 1117018059967332438) (lf 136904298930377) (lf 136904298930377)) (node (lf 1941693) (lf 1130525565817438282) (lf 1941693) (lf 1941693))) (node (node (lf 1279038238836817932) (lf 1008911878707740736) (lf 118761215672342) (lf 1279038238836817932)) (node (lf 106115691405471) (lf 8486484153190006341676) (lf 106115691405471) (lf 106115691405471)) (node (lf 9445746397716005191888) (lf 1130484879725854732) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3522845) (lf 828747002958528520) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221666949) (lf 3490135) (lf 7010429357724455305228) (lf 13221666949)) (node (lf 8338730055520019054755) (lf 774704901304713244) (lf 1044953871544025120) (lf 8338730055520019054755)) (node (lf 57729259970569) (lf 1026922976333430842) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835916005) (lf 1130493677161185312) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1433745) (lf 9060024331) (lf 7453376395475658784780) (lf 1433745)) (node (lf 130303739125901) (lf 109955995041832) (lf 118760410644548) (lf 130303739125901)) (node (lf 8707854109071898132620) (lf 9150593976835685220424) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1728691) (lf 138001998348358) (lf 1728691) (lf 1728691))) (node (node (lf 10805764233) (lf 1116987273641295883) (lf 999917874464931860) (lf 10805764233)) (node (lf 16577257623) (lf 126450951569448) (lf 16577257623) (lf 16577257623)) (node (lf 122610245001371) (lf 1117015860944126048) (lf 122610245001371) (lf 122610245001371)) (node (lf 3187075) (lf 134706148081774) (lf 3187075) (lf 3187075))) (node (node (lf 8117414157133615890572) (lf 1117002667811340360) (lf 7305658335394219212826) (lf 8117414157133615890572)) (node (lf 1153027620231151776) (lf 900825483422728244) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15504007331) (lf 134704671064076) (lf 15504007331) (lf 15504007331)) (node (lf 3195179) (lf 8191075019440519381000) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9740205138888510980100) (lf 3375461) (lf 8191029985643268849676) (lf 9740205138888510980100)) (node (lf 56627600613411) (lf 8043618171436002656284) (lf 118761215787044) (lf 56627600613411)) (node (lf 119310502109321) (lf 1116994970223198266) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676941) (lf 1103509462792863776) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731785) (lf 85767678558219) (lf 7305586274501646270484) (lf 2214731785)) (node (lf 7449468971) (lf 102261695397928) (lf 122060287705182) (lf 7449468971)) (node (lf 16040714443) (lf 9150593979034708475980) (lf 16040714443) (lf 16040714443)) (node (lf 2040055) (lf 138002669486142) (lf 2040055) (lf 2040055))) (node (node (lf 828750302433935496) (lf 125353654517812) (lf 972865490508840982) (lf 828750302433935496)) (node (lf 1414164371814629418) (lf 9150422824656682041388) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510338135) (lf 1103464381204840456) (lf 6510338135) (lf 6510338135)) (node (lf 3293449) (lf 7231754255613330292744) (lf 3293449) (lf 3293449))) (node (node (lf 10671579287) (lf 136347495596043) (lf 7453376403172240179226) (lf 10671579287)) (node (lf 14161633475) (lf 1117002666804314164) (lf 14161633475) (lf 14161633475)) (node (lf 9003056068993060733092) (lf 1103486372243030036) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3506485) (lf 972868788104249352) (lf 3506485) (lf 3506485)))))))
set_option maxRecDepth 524288 in
private def p39543 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5044a07827aa82f1d7c3bb807ca81f1c8c0fd83d1078d09ee9c38ed704f60b3475082cf1bce016404a82f328221c8c3908e83281e507c6dc941b036202ec06e81ab069e0d3472e8e3d1d82045c1219416a837019c081940f05e60244a0d8209040a08047b48e3d1cba4fdca11c11701ae50863c6878f0f221d7c3b187670f821eac3d0821b032a15ec0a5541b85e6024439183c7069a0f2476082432835507e02c80950e5a1cac0828271017600cc0b881d9283b08049f1541b8532040ca07806b04321f043e2875f0ece1e343e6877b01ae0a14042807d0c0a10e40218f311eae164c78e541181be03949c38ed704f60b3475082cf1bce016405d830d1d82090c17880ef069e504471e541980d60a0c3e6875f0eee0404a079417000601f2a08c05904e200cc9f18e5d03d6045ca08941702e236e2a0bc06b0532052414187a311421f4aa08ce5d022e07ac035872d0e56383c0ec81771b7200fc14c8101280b052403e93fd8f3a4fae46087768f331f0c327c8c30f3109ee77a827b0c9e09cc7508293069a3b029f3c4b109314e1e3918d75813250125e6c4c109552b16088811727d5242604d938685630a0c157c76f0fa909ee3908ad104f608249f38f6884f735d456c8723158a243ca088ed7055e0ac43278bcd0b9e2424486872115a209ec36c86cd075a4ff41e3830d1d820d9c14187d10ece1e44a0b80d70206040474181771b71505e9fb84950ea619dca0ac8d7112f232444b53fd9dea0f2456c8723158a243ca088ed7055e2424486872115a209ec1e88e8302063d5ca0084e527ee12549fe8f691e8a165428784aaa8271f5406b876f0f29500e391872128055046391940586120b1213dd4051cba07aca03427384e6008413d5405a81e3a0c0f080cd018e193c5e687230e42025c0d581af038606c40e2801f006604447078de7008a02943c287870ec61d9c3f7879b280a09d47508267027950160f080d1018e1c8ca0283c707920cbaa07c1e10e461c840f181e51cba38f4a06c0972805502e1218282a80b078439080e501e65014a04c5991ed1501e6ba8e3ca80b1c8c39081f303de38f472e9403824a06baa00c32f01ae1fb49ffc8c10f194ff6391872102060cbc3f687f30ebe1dac3c687c701ae4fdc7b485950b3608740d893fb035639729fdc1b1036606d47078de727f3015c05d53f78e4213b42748f31274a3d129facad127cf160c567464f8c9e1c9c36686c527ce0dc438c53e78c9e3d8438a8ef4915301cc186824d05211dce3b988a88c9f193c9f38adb06522e441b68ef4a7cf18f41d6934aa7cb037c9d7c3e3078d229e3818771916e1dc445386aca6971bc43a78bd3a6961c0a327cf610c9e2f4c7b686c50e521b542fd86cd0c8a4f943188469275d4f963908b9912ae2f445df841b082e4f945d14bd38cae3db2327c6d50d8a1ca42fd8f6d0d9a4f9c5ce8adb0c9e2f4c9ef8632a7cf25843908bc317aa106c20b93e6a7e701d41f88450a7e3008c01b8270a7df01549b553ed8b062ee29f5d3e31cb94fa637b88d38e9e1dd64698775118b231439253e7974a4f9625684931e894f8e391872127c3025c0d753cb8a0216625e6c3ad27962f3c378874f11a61dd44598bcd27bf0d3477a4d75869e3bd25e6c6f11aea1b5436687050c7a18cc3228bcca7974f2c2a18f60a7971c845de8bc50afa4f2c7b453dd81e20f1a9d8c65727614f169e2880284b3095c12c86e0a7b702bc271464b8de6192c38153d98de21d429ebc8c90ff14f569ea877111961b8c39253d58dea1b8c45b8706a7a71b9c28f852ca7a31bec21d853aa79f03cc2cb53cd8dfe1bac3ab836f0e35207e40f83cca7970eb45e28579176a1be49e4c751278f234c3ba88730b394f1646a87f6a71b0d143fdc725271a1fea9e1c6e30e0d4c9e347843b264d214645c8850a7832134430c8d510c14efe29d884d10b3235442c53bd8e460e5c1cc833f05854eee45c87faa77315dc057823103b54ede1d38742a76b0c2416053b3860e0b0a9d8c7030a37167445b88b910ed144628880e10a354ebe32b865915914eb6373851f0a554eae00f803508490946128824f27414ea61cb93a10132093c18482c2a74f093c16b82c0a6e70fe49b953a5813613ec1fc84aea7471f3446087ec87371c8c1d0839aa7431c8c1cd539f81ba03842c8480f9182203a9cec3a50e854e6e03a844ca73320bc9cbc8a10f454e5630b86210dc14e4e07380ed00714e4637285eb271f1c94441938d9172232a129c25104a61b829c5c07509f611329c4c09b1b664e1e27e84aea70b141407a538383fa16429c0c6fd0e394dfe01a8144a6fb15249b4936ca6f7036c0748236a6f301bc24380888e3f1bac38f53778b624dd627b8518a6e7026c27d84a68b6f16f42db8742a6e316bc2d38742a6df13dc28c80dd0b294db66d2854d1b654d9e04d83f326cd164e27a807508ce0fc4227458f8b2603c42c7536389ea4d8a9b5c06f021a11f4044536983fa16c427b8594a6cf12ec27984a6a6cb13d4239844ca6c711cc28c53618aee0ea43a1535f8aee1d0a9aec4930aa24d6e392886126b32354462535786160b129aac25505814d4e249867aa6a31b8c38285e7116a22064648880a69f15cc3a1534d8926155a9a5c8b32693235446953478dc61bd43835345825a06a29a1c57b0a461542381c6e30e05) (ReplayFast.packedGroup 6 0x51de458882ca8eb1f544378830a8e701ac0368eb0a8e308e4164546f869e3bb2a36c24305092f3604a8721179951ae36c86cd06cd51a61f58537088d519e3908598a8cb4f8c184946380660b22a30c3090591500e04b940292b74e947964009801250d49c3834d12b63b0aa2fc7a10291399e0888117283a39124adcac5069a0c3439687270e4602444ad83e3078e0d740f082090402399aa2ece4f274a39426e7c1172895256e5628009069a50d4186872303f60f1c1ae895b1b9d516e03e800302915166029937892b7387c039945903d6045c03480fd059e0bfc048895b28b603d427280d70f221d9c3d0814f1dce13dc27a8eed0a6e3b7aa2dc10f1dcd256e04d895b0ce63b82a2cce470456506a3f7c0a5065e1e1446187eea8af026c9efc4f301e900261a6830d158a00240f08209040a08040fd93dea89f4df406b544b8892035aa11c8b10f414f7e04a93df2876399a9fcc68b1621399e17c8e1f1cce391c034811702060524a25937d8f421fb6458879088931dac3c94009861a4ebc9fc824d00b202549ef8073158a1cb43938723078e03d41e483e306ba510ca1182cb28760024148944f1c8e01cc36a86cd0fda18c427a8449011236a41528ef08fdb0be4272824d00e618943f68e1f00d2045c9be810101ae3b7c3c887670f42053c29b8ee709ee3bb29bec7211b4236446d484f309ee4df46d28db30ce614dc69a47f58ede1fd2a27ce1f03d6391a004c721001251349b48e5503d638c2a26d43d1cb207cc708543d83d607bc71b4007800e110a004d43b09ca093403986d50d9a0024080943d1b223b349bc84f50c620a42a1ec721287a4e9427a85011e6e3954a2b8f4ca87b040412680730e421b5436682910c621fb46c1943309e64df46d2867316991fb6a0c808880130be4390832f28021fb4004806900da1d7c70e8e290fba4e9415a86731c5550ee04780911c8950ce0808da8a847093402c8270a7f30c3404a93df00e62b1439687290e4e1c8c36c86d705ce50cca1183c707920d341ae93af07c603d4a21943b27f204bca1e8ec31c3e391c17f81eb011e139404a86d70daa01a4a0081011dce365402784f309ea02fc9c984cf080550f6a1e8e8ca7f302540e893f8a87b0b34761479d91821e72a1dc34d289e013ca2654238e5a1ca4186809527be0b9c56280dd03c20824102820103f650ec04882ff287a385c7208e5f1d3a040c2789423012a06c40d980bb00ae37caa2bc6730a9a2d32a11c06928455156034804101fe514e03e93ff81ae4ffc3bb543d958a0c3404a93df287608f40fd8201040a08240f080f10e5a1ca417382cd069a50f2a28c537029d512e70f8eed00d213c406b543d812a1c8470f8ee700d251445e68ee0a8770d3476154338e5a1ca4186809527be0b9c562872b0e4200840198037283a50f4a2780dd01e2078410481fb017e02ec25781d9096206c4a198205287550ce019941d04721cb4394830d27be0b9c04882ff289601a4a2994328f5f22843d75453853e0b34a288ee102e23692a28c2ff01221c84275867317820ad43ef87630f1e035c0818e3f0a9a39f2a19ce411cbe3a7474a8117020650caa27c72d0e520c3404a93df05ce1c9c39183c7069a4ebc1f1822b01755136746829f1b29512e1a6835d1c3d50eea1d8e1ca87b1cb4394830d012a4f7c1738ac5069a0a34a1e944b28923b0a9d7c72d0e4e1c8c06e8107275d512e3478b5ea8931c8c155869715f950f656c869715ad50ee7318e451da23b2c08182f9011e045ca19c4f10a9a002a9efc72304aa0b22562d3df04f72b14750943b28663b0413d8295052e36e47b6806f009e02242448f6084f72b147508ec1047601ac13d82cb0e5a1ca4391943d018e03440f082e706120f1ca23c3c9274551063b387d128151dae3b587a3029150f65628ea11d8208eca1d809504f61cb4394872305ce0c241648033283a3974047943d2842040c741940f1de950f63918309287602541648029286613949fb80f504123da2a10c2f500d6501e15880d6958b50ec13d82d91dae02441798ac503c20824102820103f63da471e8e5d1d064fdc034810301ae1e443b387d127be3b04a058103053236e477a940728414fae9f587cca80f05dc0b88e830366383a562d43d1b722b1414c93df1d812b16a1d94071d06510c72e943d1b72019c13d82d91dae0bcca20875f0f3a1f34a058ec106ba38f4562944583d60522a20d43b04f650f46dc810100ce501c74182d91dae0bcc16587230db21b343bb87ed00fa5104197803f0792383c1e3816d061a0d9aa21c1c528355106033815700fa00fc707543da80e3a0c0bb8ef4a833198413b5407a80e36e477a817d1ec1501ea1e830d1d8250ec13d829905b23b5c12182f32832501a9d1c32f27460a0aa1fc8c10f9950f6105872d0e4e1c8c1e3836d07c550eea1a827aa873230c3d554358e5a1ca439182eb05de02641849434a86709ec39687290e46036406f943305d650de1779435849e0b22a19c1091ead50c62608f56a85f13f42cc4829918220a241fc8c30f1d002e0ca87ab0f5e1d8c3b5878f107e035c005849884f709ec77a542d8f5e228441f542b8f82086aa10c11700d25082158c2b10f294f9639687270e464f92a14c219284f035ca12d3ff0f81506e39187212823025c0d553fba7f606d404a8de684f7)) (q (ReplayFast.packedGroup 6 0x5074a218033003e50d413854eb91ae218e4648862a7db1a1c3194b5588e21452383c72327da2bfc3838b110762082c1e694eb10351c1e9f6870716aa39241e88e4696ab1c1c9f6820b0e422d3449b872303ee06ac1198b550afa167c2be887510f2232443d886311ba154c35b87508e0f53cc0a386d90d9a0eb41b2836f16c61c1c57748b7917222da383c72315fe0ccc37886e30e5a1ca438388b511921fe44028343070a098416682a905ce2b62a7bc79501ad53d672494031c4553ce9f694ef02c253bc9f6817b1c694fb63918aff0e5a1c9c9f683ad07622c44a78c36d07b953be70f94031c8d217e42f887b11b94fb63918aff0e422d345a286f90b061d4446b88c9100a4fb2427c8c9109d53ae464880529d553b63748333068953ae39193ed15fd31e61648ec48c831c843918c6d18fe31d463c8c7b0afa19047b24b7d8e462df41d88b8ea9d31b64366836aa9cf0ae43f088b10fa25396a3694e38c0a1a7aa70c6f90afe1d42a6fc3330685537677d84eb1e19536e04b8723058e0b1401980ef27c55366a6c8e10a80707fca0153f5812e1c8439193f4a98f025c3908723007a00fc6e98e0127eb047c0e481aca7db0e041998aeea7cb0c4476fc4f90d491a7676f8ac50d3a531a778ce450ce6394234ecedf00121a74753829305320a6c7468d951de24fb406e810b27c94fb6a2c8ee69dbf1a7439686d90d9a1c9c39183111dbe0f1c1f193ed06ce4fd4753829902be36529b6d36d1b054fd676f86cd0db20c4434e93ed06ce500c3908ad10d4a13fc27c85051e9a3cdc2a68e548b0f063c2c38e58a7db0c4434e83ad0d42187ca6b93f529ae3bb436686c50e4e1c64343872129b64fb45e154db8cb24d2aa6bc5050d494fd63908ad129ae2b3a76fc3110d3a4e1c39687210e4e03c40f08201040a08240fd86a928760f8ca35862f29b63b7c77693f509da0c6c1938e1f1c8e14dc08b94bca9b71c845c38b8529af160c77654bf89f203d2a5bc2f305ea3a8a733c0691da23b2473381f328a152d627684e9297d52be0829486a9570c44352541f823e507234ec69d283e517aa46c24d04e13706a4694ab1b7e06cc6e054ab837206d46f6548d9be238fc0db8dc28ec71c8c3b14e5f8dd2397a34ec69d283f0c44391876306224e2607886a49be71394352476386da0f1a34ec7630d3936de73881e51c551a766db869d03c21c843918bc115b22df4149818f271205dc1a78df2a7131c8c5be83ad27c600cc00f82711ada2dc472fc333296d36de34e80cd03c20bd403593870e421c8c3b18bc115b22df414c829b1b16063c2c38d911b6e360c12193e3056a00cc00f80350222047c3f08275271235f445885f71b4a1d946ce83e9009600626f9d4ab1c22078c70a476b83c2398c0f181e51c8a500c70e47638d162b1234ecac505ea01ac9c3834f29ae0a643b1817702da36046c88d7d0122090c08981490f4622843f1869d056a52d4a574763a9ae0a6c14c8293158a09f49c38e5f0ed63644a4687628ed7535c149829b1cbe2b141a782f500d64e1c0b8941f1d12385c6f980910486044c3b5869ca83f4e1ca6d8091011a507c6e554dba9ae0a4c14d8e5f158a0d3c17a806b270e536c70e8e6702921e8c450879301ae13ac27794d4a9b7014c0be872b02e2535c149829b1cbe2b141a782f500d61cb439087230486507c13881df005e00cc0d6869d11421e8c71a94d98292045c0898dec8d3b01ac3c987d301ae1a741454e5f81ee52c40818e811cea516472f54d7a98e2b12a5dc2b501ae20fc3ef47dd91821f726e2d4bb1b8a372aa46c4eb09de52a23b1c06b158a0be404880d70f1e1d8c3ef82430e421b5436682b50ce63694a5493a50c1e18eca4654d58e423b2c9d28ec8a843090ca104b5f8d162d7aa69c09906121c8c164823928415346121860f0515533e035940b0512183c76454cd91621f42a65c1491c39532608080fd1af152be08094af0ce63692a63c68b15b1362e14982991b1552ee16982cf1d1152ce3e2877b91621deaa54c7211b4a4e946d0546580d60a64a54545f869e0024a3294b30e42386ca2f81e503e6398475d93691d6d5196391808b011e02447218ea304025192a59c10329763982a2fc0091c3652cc0348ac529820be4a2547678ece517aa62c0690291530e3398eb2a9831c8427584ef297f3acc9d28eb0a97b01a40a7c0d726fa053aa5dc10102ee363aa59c111022e52caa5cc7210a6e166475d54b786864f141c0480391aa200aa5ac10101fa50cc5e68d78a96750747214dd78e42026c9d284ab1bae130479254b1820604046c354afa70e040c0808e63295b05dc6c854ab83ca07ac71f4dc5859a3712a54c03f00f9529e3fc8342a94b1b64366940f06cd528e759860f1e3d52864618784a93f1c847218e510c1e4e9472753598d821c949ac88aca93b1dd43a853d98dc61dd49ec549ba69221faa4ccf25291e3d32a4bc10900b202eaa4ac8c30fbd1fb63f687d0a92708cc1f1549180d651b2a47c50128cd52363458bd0a917078c0da80d7014e52263c688c10f05521e04a804f01755216391868b18f5520e0ac81d8a9031cb4395804f00a207725e6c4f317991dbe27584ef1e3d1d7e3e687d50ebe1dbc3bb8831000d51fe3b3947d8f22035aa3dc0d70f1a1e443af87670eee20b4003c007010151e606b84430f22) (q (ReplayFast.packedGroup 6 0x1c3a58e48a8d71ddca8354138e963b12713c08f1d5a372402181b5014d387e30795249c2f19cc6364d6baa9a51ac00381e101de038c03387231c22386c71b808f2a42547c6b58e1d059200dc1278e17052a54ec71e83031c3e04046f54e1f81e203a4302860f08aa38a26f5d413050935aea3580f101de53eca358e1b05f6553471b951f000e38440478d6b03c203bc03387210e4637ac715854d0ce631b43a2874b06fa388ca528e1501fe035c3c788c31076127c1f683ef26b137aea9080071c22023c0f080f101c6019c39093a5095e38a41f283f30c1e389c021845b088620ac41688c311621d843c8801901ae045407f8deb1c2a05b470f554d8db21b34104953f840e0daaa90c0ef01c61c8c11c824305923872a8ec72109d613bca90546ba8d654faa38c6731d8951ae077814728d6547400394a51c7e0a64a38554b83fa08247345507889e115c04048af919222bc3605471aa3a51ac0a380f101de5294a3883032a0d51c603381e128e21f5443787a51d1d552672c81fd1c7d551e2dd954588de1462a8ed46b028e03bc36c86cd1cc252941b54c498b063122a35d53f2a3a051c07880ef28d61a94a2f554387e21092aa0c067052a010403e553f828e53a2a9ec37b077154ee078953981de1a92a9bc77b0fe131e607780e30e4608e41218c78aa5f3a1c020829f00f954ae07f94c6aa3b03fc0f094c785320bd4a0240078db21b34a01820106d603c407795092a6e37c4a9780069be3024404680931b963b2c5e68ecc800f54240fb820103c2019c6f88ec51cc603fca63800701ad531ea8480f101de0c143528ed6800f001c0fb95091cc603fc100951d1d8937c6a958007040207840338df10006531c0a482fd289d37c6a959537000e08040f080f101de03a407180670e421c8c6f881ad006600d408884af02921e8c4508793105e035c17e82ff05223bec78686050c5e51a477c552b81f254aa6f8c1f700ee52c417981b12a6e078403380d71be20b3ca9c4df1800e07dc0f080670f1a1e4446088b10f821e840a4814d022637c42bf821a9be3370c9fa8df0aa57062c0d581f701e203bc07f8e751b862f34a958e70aa7303e4a9b80070402078407880e900ce0294a5387870f0a115c45888c30f421e3c0a680d70a6e0bf417f8ef91e1a18bc2295537aa12001c0fb8203040207840338f051cfa3b4407f809105fa54dc06b951d8f1a1e4446088b10f821e841e5951caa6f080c07880ef0e4254d479f93a51e5a13bc3528f68aa6b03c407784e709d63cb47b495338c5e1aa26fbc03d007e37249fa8df6aa63019c021845f00fd52d639094b4aa5f13c435293f6aa5b0c1476b552b8ce6541aa92c45b0885001ea0182031c6e547c1008e232a4a386ca848e1d05fa07dc70a80ff03c2019c04880d70f2222c4416878d11821ddca9580070e9638f271dc6050521001e07880ef00ce1aa431795290c0a38a471d845d000d54aea0182031c6e080471195251c360a9471d874b1c7a54a607880ef2a4f187c35455258402500c36c86cd04fa0daaa38c0ef01c61c8ca05828328e2398aa02c06728b621bc3ea828300260014a02545b80ce1dfc3d2945aaa4713c49fb47ed8fda0a22a90ce71274a39baa8ec1e101c6019c390872302920864088951ca84b035ca12821eaa3f1c8427484ed1c564e94714551d836206b2a8dc4e901ad5466a1187ac907f006406b883f0ec11f9643787e4aa2b545472e551781e61462a8ac37b1dad209e4588826aa27093c1754833903220caa88c86f0f615226a4480d6aa1b016416c824f04e1542e3c780d6aa130264a7f54f9a9660862a53c06701f2029403f941f8ef61e1a747c11702913a061bd82b28ff3148c2bd85528e0f024415941ab8e0e543453c81ab1d1e542c03b941f06da53e43fc47d98fb222ea3fcc6e3054a0a6475f8e891d020d3445a8f0911920f2c3fc94a6a9f329e438380772a1a06ac747941f2a161b8c1b6863d1d1222d446487f90652529e3918c4f29be2fb2747d403012e1cb436c86cd0e5207dca2194352a213a2637194f88357543453c870700ee544ca8481ab283e0db4a8a94db1d1235b43918e8f16fa0a9418f94f9189e2fb445a83771192529a746d3e3023e077a0d5ca792a1a544ca6d80970e0e1c8439181f70356510c746822b2a2a3a3c6e28b7caa2b0d3414c8e86aa13544ca868e8d14f2542c04b87210e4607dc0d5870706e208ac65b8c7f2a123112a89ca792a2609c4a0186d90d9a00cc126941d06d5544e04b872d0e561c84391801f00ba01640d681af03ee077aa88c36b29fe0baaa87c2711b89543614f8706aa1729e403b950b283e0dc4622550b94f201dca0f837106da1c1c3918cb718fe54261d89508a9ff1c8ca7f5509853e397aa0fd4030db21b340bf941f06c9541e3528e82aa0b235c402c8c91009395e03380ff03ca08640a48deda8461f1253cce5714f237b40ba8e46889b01d427a83f10899540e238845294f3391c53c950182f6395a53cc72d0e5604c40ec8e3f1c8e0db438387232a0229e45458a830796397c7248293069a390aa80ce4706da1c1c194950117d94ec6378857d2761540609c8c90903b22dc40e54ff84aa0c1c16447058e0a53f639288b51192231a3ecc8ab0fb1509e00f804f03be06b210ed427043953ee3528e3ca9f31bc438254f383f6) (ReplayFast.packedGroup 6 0xf1c1e48e571ce2503c77048158a9a1c84391837b2ab200a4012802b01d603b41648814855b0ab49d7946f1e094ebe1bd8ed106163b7c7a642ad80e25564156951d062255a2156c0712ab215340c8818d031e023c033872109da4ebcab284f927ca552477d80f9007a026c25584af09620f9405387870f0a22c446187650f1e006415680d6aacb153403895590e561c843949565013613fc25584af07e6138c04e956906225522ab4c54d2aca559e27f86a4a75f4ebc27c955d29563b129d7c071000e1cac39087292aca026c27f84ab2ac212bc76283f306220d3c27193af01e9559677d834f1dc155662a6837b2ab2545418595611e3e3cdc27a86a4aac7042417755618e46026418582c9006e1c8427f84aeaab30dec2a6818d031e023c00380670e4213b4aac9561021e13e4aae8ecb2a5a026c25580f9007a03d425880a705e25222ab0c54d000e1cac39087291e6e026c27f84ab095e0fcc271810701ea0c2c766555989da153404780670e42556427c955d1d96398ca96809b095603fc01e84b12916557e17886a4aabb13e4aadc30b0d4955662a6872b0e421ca43918f37013613fc25584af006e0fcc271809d2a5a0c2c16455578f221dec04055558b761462aa9cf690a6e38f2aa7cec51da21d2c76b554b9bc62f347a655499e0a3bfc6e9854d2a9d54b67688dcb1d9a15345e68eca9ae714dc63140078202001a3cbc79701ad1d161bd86730a9a153c15c8d730e8e1d12a92ce370a9a38aaa83ce232a0d54763908ef91e0a4e942a68efaaa2b53542a68ed0aa0f3b1417f8f0ca8f712c425553f9aa123b329fbc06702953bd60d58ef19de23972735cdd91bce153471dc673093d388e17e952c9ae31e44458882d07ca00dc033845b1c76110a63cce4b0086116c03f4815895e3b2a3b3c34d1dd91d16125824926b1125e17e837b002a005c0cc84970571001e07880ef0d4a001a1f6c2a508ba0df6033947a800f1d9c0038c792a1250ec0f08067001254841be83ed18f2542400495210ece001ca1d81e100ce1cb439387230e8a35c406b88150f2238fc73183df11620dec627882d0ce6388a6b8c4eb1ae120560fe876718f20024a84952107da1d14003943b03c2019c06b8793114220543a595492a7a3b423a2c00718f25424a1d81e100ce3a0ca8a81fd1ed24fdc1f7c0d70f26228440a83b887db31e4a8480092a421d9c003943b03c203c407180670e420fb41f78e5d1d0654540fc81fd1c7a3da408b93f701ae1e3c3c888c311621eac41681990a9a3d149d284af1e620f941f985370882116c78e43ef80ce001c63c876700125424a9083ed287607841f787450ce635c406b8791116220b4711cd7101e2038c03387210e961a5c71181fd1ce24e942578e6f07ca0fcc221845b1cd5388e07880e300ce1c8479f93a5095e3cb41f283f32a0d35c6390951d09e235c21f7d43b14f20fbc3a2ce6303fa1d2c76843ef83c20374071872106f61d1c3a583ef0e8a1f7c461878f01ae54746b8c4ef03fa256a3a2c723056e0c7c57f43ef8e421c8c63684eb0a9e035c3c788c30f561f7c41d82b9056e005c009824b04920b2c167849b03264d6425881b1018235a21f6d509287607841bed54b1cd239246b88f0d1d8a3c140fc8d6b1c46035c08b878f11861eac41d8ef50ce6153424f83ed03320fbc3a2837d26b13bd60f08d6b0e423bec9d28ef915e714dca5e476798f2542407880ef01c61cb439087270e52082c352800907be5484579876707960ca47868ec51db21aac7848ef5006e093425782e71df619cc56c4ef598f2001c72495092876078407780e900ce0a4431283531df2388c2778dce8ecf31e407880ef0d4a0024393872d04160f7ca84952127f2549463c9509000e545472e81e100ce3bd41a983b91c7a204c08b8766aa4b001c63c950928760784033869301ae1e4c45088150f1a23043e0872107721a2c53c8ca5031a08629fcc00718f25424a1d81e100ce392478686932a4a035a579c0f101de1a94192832115e64fe47864af386420c943918af306420c9407880ef0d4a001c63c950927f25452a92c7912a4a22c471187a11d1d1dbe3b78f3109ce3d12aa8c78d01ad553e5e68efaaa9b0f2c1bd8b74aa4b0d4c76c552185e60bdc7624c7981e203bc3528c78aa3f50ec72282431bd5517639084e909da51726b5c72109d213b477d93a51df131e66b5820518f24fee9fd8303060a3aa29fdcec106023c3263cc1011ad607e4102954d000e078407780e300ce1c8c63c8ec11cba3a0c7868f6927ee023c06b879111621f449fd8ed7059208e41278ea1052a0a0a9fdc0071cba023c0f0806727ee035c3c788c30fbe1eac07880dd01c61c841bd824305660b2c9fd8193032e000c2a68f45095612c4a4594fb9bce2f347ab4c79820235ac102954d000e1c8463c8ebb1e0a3964a7d8ed106f6547c27584ef12b7256c79f551fa9f63b4412180071cb2023c0f080f101c6019c39080d70f1e1e4446188b10fbe20b415c86731e7e4e942578f2d07ca0fcc3079507aa4a3c62a7dc0071cb2023c0f080f101de03a407180670e421c8c16480370472093c2578e9d1e7e0a5402084eb1bd6035c302860f0f1a3cb4460946a98f304046b5820529f631e43a58ea898f331e414c950698f308143a58c78aa0f13c40f08067011e501aa7dcd6b040a)))) (q (q (ReplayFast.packedGroup 6 0x183c08084151e0a07b404d94ff1d761d9c39093a51e5a0a641be47678e424e94796845b1e324d9c7a642b182020ac22c3c63b0c1e31ea158c191055a3da479f84eb05623c1420a8ed10ce6161c3a2c7671d75161e0c882ad1ed21054768808f03161c8c14c94210b0e2bfa20ac00700ce1c8c04c94ff06124e1c75d82c9078e0b2c1818239049e0f2474e829527450ac60c882ad1ed213ac047806703da0c1406b878f11861f7c15895090e8a3b42158c191055a3da4275808f03da019c18280d70f1e230c3ef8ebb05623b44339837b04860ae2158c2ad1d7606447b484eb011e07b4033830505321aac7a68f650562037c07984151e5a11c428a84b11c4d399e33893589c4f13ac06b878f118620ec345868f0936005c6f5441589d6023c0f6830501ae1e4445887d10c1e0a22158c2990132001c033872305923bb411c84f51bd6183c79642ad83220ab415884151cce389c07c80092a91389e1588191055a1054733882505fe026ca9181ef011e019c39080d70f1a23043c180091dfe389caa44e1f859e387a733c1ef011e04043a5952305fa019c06b878d11821e0c04d872129f63d5c713c2cf09e6387ea3d8814882b04040c882ad05621054713882501361c8407984af07e60f9417893a52a4607bc047806701ae1e44458882d1c3e3a3cab8860f1e19387e0c8882500ce54747548e1f1ded389e04d872101e612bc1f983e505e24e94a9181ef011e019c71380d701f21d2ca7d4e278e961e44458882d2a46019c7988f1d08b6160c220441582020ac40c88415104a0bfc39082ad274a026ca9181ef011e001c03380d70f1a1e4446088b10f061f447478e67179a4d9c27984ab095e12c401583e501ea3ab4087860f1c4e3982786d45f1d4d3a3ea378eb09ccf0bfc03394d11d6d10560c882ad056207bc047837b0e96105407c94fa882b3b0412182fd0e424e9404d952300ce035c3c6878f1182230c3bb87df056635c416783f31bce131c25642b183220ac420a950900123b1220ac19105622094156809b2a4607bc0478721082a399c07982f1061212bca8e8ea907e6183c08082992ac63bda733c41503220ac441282ad02020be4390809b0e460b2401b84ad096212bc27982c505961b349d286d50c76548c0f7808f00ce035c3c688c10f0620546ee80b90d161a3ca42818d157d20965628f0c882b0ac439082ad274a0644a9181ef011e019c76b8ea31d8a0c0c080947f0f42399c70e834f1d850ac6156809b0322548c0f7808f00ce1cb43908729056203cc17884ab095e12c401b802307ca0fcc74795092a2a3b1c021845b020254b406b809d0f1a0bac4608783104a02a420a8dc50bc209d2747c2b101e60bc408081910e420ab49d2809b095e0fcca9181ef011e019c06b878d11821ddc3a58d7180ce3b047988f1d0532010c22d808085630ab404d81912a4607bc04780670e42040415880732a12545471180d727f24d9c2798ec71ae212ba158c191075a4fec156952303de023c03380d70f1a23043c1874b0561205601e80a88563026c04787210e463b5c16282c9059600dc12784ad1d4212c4a1880410152379a156c54d0322548c0f7808f05620ab476588151df60c3408094e6902b15340c8946a82c31b64366836b02c20d8a156c1912a46023c0f782b105e2019c2a6810101ca53fc75982991e8a03cc07582ad0fda181430494a32a063d0a3f6c7ed01ad0ac60c8854d1e8a0ac476582ff2a4607bc0478067102a040406b4815832215347a282b11d960bfc0f780670f2222c43d087d128d63bec24a8e8f1d650ac60c8854d1e8a548c0f7808f02020ac440a54e79d6651be14c9420a8d71d2c7a2481580ce1c8c04c94ff05923acc01480370472093c1818e9501ae0a54020878d1bd62304302946b29451256033829928150ac607381910a9a3d14a9181ef011e019c39194ff05923acc11c824f06063a5406b82950561064604780670e42064440a849501364e9427f9561095e3cb476883f31e32010c22d8f4d179a378c07c956705e20c3c75d82cf04860a6415980810ef61f8224ac8150322023c0338f3f28de13e4ab582f1061e0c441858ebb1e0a3b440808243053207b4ab7849529cd55be27c8067281d55ae76f946eaad3040427383eca8df20547a6543da8de50f2747c35d1d1e5492ab2c6050d412056ab2881506160c3c17880f301ca15340f7808f0e4255bc9d284ab097612bc1f295690202019c34f86052ae255ac758557180ce13b4a3f8ead80ce20b43e8844308b63ab41218299050955a62a681ef011e019ca9694d51d463b1c07c803d09da0a64ab4556f86160c3c17880f300ce3b2c75981012ad70a64ab5556d820213b430583ecaad7090c34f86050b0a37aaab2c815061e0bc407980e50a9a1c8479b93a5095e0fcca719564aad3116caabd55701ad55960f7808f1d6e3c947898299020213b4ab1c45b06f9556614c8deaa81f538c6f54eed8e46026416480291dd9205676f8814a75f0b3caa64eed8e5a1ca43918099058a0b2407a824f2ac52056ab382ad8a9a3cda0c8c18d03220ab440a8eed06224ebc7824eed9c6e001c39193af1e0a0f1c1e48e571cfa503c7764815831a063c0478067102a55641788311061655247628d6b01f200f4167948901495566ab388150a9a0ab40c8818d000e1c8ca928efb0622) (q (ReplayFast.packedGroup 6 0x372606182a91ad24fec743808f0e421c8c1bd8c6d0332004c15982cf1bae1254a618ec09ae331ac743808f00ce0ac49fd80d70f1a23043bb80c3000e1c846b88eff1df255247548ec500ea4e9477682991df6037c6e485931dee010c74e4dc981ae1e3c461883b0daa1b3430286331bd611c47634d7198d60ac46b88ec12796504a6b8cc6b1d0e023c03382b127f60a646e48d710fda03ac07986050d1e0a64047806701ae1e3446087771e6255c474ec08108ae114a6e4cc6b0562030c76b8e9d2a9535c604c87231ec131ae743808f00ce0ac49fd80d70f2222c43e8878f11861f7c3d5878d11821ddc061842f1b923c64635837b1d52209414c860f28d931ae36686d50c76030c04787210e4631b44cd8199032e31ac009811503621a5c1598e0f1ae20b2c167805f1bce3d9608480ba9e331b3415886d5085e18ec061872128f60ac4743808f00ce4fec06b93e71d823a8c78c8f6528271d2c75d4f1981e63c629f3c0c305623724743808f00ce4fec06b879111621f44003829927ce504c77680df0d9a1b54217863b01861c84a3780c31b9210bc047806701ae1e3c461883b0f1a23043bb87211eca35c47b493672ada3d147b683eb08f655daa09c42f299e3b5a9f3c0c305623724743808f00ce4fec06b878f118620ec39180e701e613dc9f38f619ec20b229f3ced728261d9a6e4c6cd0daa10bc31d87211d6e51bc7ab42b19d0e023c158952f27ce0bcca2f8dc92ade3aa26e4c08f00ce035c3c788c30fbe1eaca9780c30e421c8c1bd899b0332065c00981b105660b2c16782cd2ad63722a2fce87011e4f9c17982b12a5e55bc75b53e79d0e0ac4a9793e72ab63b129f3d5731d0e0ac4a9782f72ab6535475194e308ae023c03380d70f1e230c41d952f01861a9434f80df04963b1e28a801727cd3a1e0f681e3287a53ea158c2b11d8e0bcc061808f00ce1c8439180d70f1e230c3d587df28be3aa41bd899b0332065c00981b105660b2c16782cd1b933724a4b8e86a8bf1e4445887d109f2019c14c94e49d8f030c39087231d6e556477f42b18186023c03387212ae613e4aae955f1d8a07b406b94e30f1e115c22d88c31d8e1eac41d936728be1a9415880df2aef1264abac4b10a2955ce3918eb71d9a3bfc180809906160b240f68f6184723d82aacc2992ab13c3614c8f0caae300147b0c08f00ce035c3c888b10fa23d82ab7c2432ad7092c34f54e3811e3a8c14c94e328fd09ee9fd82f904f5558e07980e70e460b24162823905964e8aaacc37b15f154cea47811c9ad335a4a9795332a92552e3a58e16aa933bfc27a8ef8aa6754bc7ab84f51e6154be27c85031e493cb628284f91e99385e39087231e5a3b447b493a506f6385c79f552d8b321d9e061808f1ed23b443b3951d1e7d37b66f6821eaa3b0fac71d55159a92540e2bf8d34a9f707b40f78f04a8e313dc73a4f2985f6502a50ec721013251c450e411d8e42139400385951e4a16a4794411b833219d43a4811d02364d62a68c82b2947230c41d5485813612aaa3fc06701ae1e344608777010200146f5547b9d522094a37c60f0d163542a2fc1ed0186023c00a83eb03320dec1584191a9562092061c1910e42001c0618598a87b1c8477f93691cd13c5e3908f13813612ba061c1911ad2030c0c88505104a140427b86d50d9a3bfc0048eb70c76183c14c8b5e9cdf1a3ca424e27a91e39ba6b4c4f70a023c92061c1010185161e79b8f570ce610bc36a86cd0e46161c75b4b7781361c8427e84af07e6001c2ca84ab06f60aa41d6872d0e4e1ca43918d69179a4da42d4850b05d60f7c6b68b77064a311a6b6c45b1e2d35a617e80671d6e3c4c14c804308b602043bb88c10f9a502a061c7210322001ca178191000e1c8406184e50b3131ee1879532856f0f2c62742498e42001c272859509ce0922125c0670c0a5562061c191000e1c84061859884933cec2d48f368187389c17e808f03da019c06b878f11861eac3ef883b18f6030c0c884f71e6d030e1bd82fd03da023c391854f092e19cc24d82b9134e0adc2588013047a092c12482cb0e8e064c0d880a326b235a46b68059018550c62829421861e1a929fcc7210b323d0e27b85051ead389e0c88f431c4d2a1e04d872109fa12bc1f980070b2a12ac24883ad03161cb4395872729aa3b1c22d8ecd179a4da42858dcb03b6398c1ef81b507962a1a7a1c721000e50ba713c191000e105471381911e86542474e4f65800e519a7a1cc7b03223a747a1819103da023c7b293cb800e1c849e58eb09ecb0c1403380d7000e1c8478e80990e460b2411c879111621f4418280671ec30a641414f43860a07b4047806701ae001c3908ead1e323c7607985989e3302643c688c10eee019c39182c9049e54ba756c09900ce001c39087230c1e166407982c90472556274ec0070e423b34747c4f70b3131ee0c8841518f5389ea47876e98f7001c3908f611eae2bfe27b85a90b291d1627382b0882b1c8400382ac85633b2caae8f36855b14142cc41918e42064415682b1274a3cb420a8aff0ece3c14a1e8f690e8a0bfc277808f00ce090c30795588ecf2bfc04781ed0ecd2bfe07c954a8ecf3da417f8721274a3cb4277809b00ce035c3c688c10f063d345e684f31c3e378a20ac191055a3da439082b1274a3cb4277809b011e3b44a7f8ebb0606) (ReplayFast.packedGroup 6 0x16620a7cc6d0e421c8c04b8007035e0444a01842f0ede03040d58067029e024c06b879111621e844ad899b0ce6554c0a5499b80ce5144768495b933638f20a7c0671d9638ac79f80910a6e053a24ac24b27f62a1c217876f01821c8472e8c6d1ca2390c24a81e7023a38fc9b48e54892b024c06081011d5a1d2c72c424b92b650844ad8d6d12b6001c390859912b612546eb8097000e04043908723035e009c352830b006a0bdc033824b1d463ac46fb8ebb01221154a5a861d01ae3afc3c682a5282d092e4ad84951bae025ca01800702021c8439181af004e1a94185803505ee0a646ee8de708aa092ca028e2a9bcf5014714424b848602440338605049651b427487d51c6e21bca2d4ddda80a38726ebc2f70182001c3908e511c861664060955b1c8a090c0498101023a3964a2e956a9523152c9ac449592b650844ad8a91280635b408082f70d4a0c2c24a8eb31c56372614c94049adb030400387210b32047224ac4e701260bdc3908723012e001c0d781112806019c06b878d0f22230445887770f421f446b584951c3652e40a54d6b8e421c8c04b8007035e047c6fc94651d452a464ad80c11ca2508400387210b32030472182990d4a0c2c722824309ce024c17b810100ce0474a07495b8182001c03387210e46039c07984e509f21414281895b023a35aca0181af00660444164952115223c7c714809328952a4639180f301ce1c840038d6b035e00cc16495210182141408e84f901da2a4414886050c3e3d447668f37012255a2548c72301e6039c39080071ad606bc01982c9023e0444a0180c10a0a047427c895b09ca019c17b8a910122035c3c688c10eee256c75b94651c0935ae0608d6989f23952636c0c11de931ae70e8e571cc52dde07980e7018206ac00387210e4613dc7a184fd1caa3cdc0d7867300660b247664af3a8060daa548c4e501e6039c03384150126035c9be94ca950f500ca744a1d83e238f4715899b8ce638724adc0c1000e03fc07c8e751bba510c72a483b82222bca3b3c8290eed1d1606080070e421c8c7248ec50493025c12444158182001c39087231ca23b2c124d463035d04760f881f51c6e500c72c40c182020302061d4391055030606180c1023a0924562800929820a643b34249823a030427294aa823b0304061872d0e421c9c39184150492548c3a2811d06f631b434d8f6926d20f7c74187958796312a08ec0c10492548c39094dd104a3c149d284ef023909260608249061e37ca124c0c109ca001c39082491ad612ae2cc8f04849309243ca84150186001c39687210e4e1c8c1bd84ab26d20f7c62583cb1c4d12ae25587230e42030c20a837b1d760a6457c44ab818252d414c841506f61c8c061872115f109263ca841501821394061818b000e1cb4395872109ce13b41248f051df61654a1e936901362f349b384ab0b52142c0ed8dd31ada06d45484249818213b427380c306f620ec5bb824890770aa439687210e521c8c79f8bcd05d6378c1678b7a8f2b105406080070e423bfc3ca8f25274a3cdc27494988f2b0304272942109ce13b479b8b771e99105606080c3000e1054a9187450f2a13bc27595330e42256a3cac72d0e421c9c4128ed71ed20264a7f93691d820f7c741829907962c223a2c0c12a461c847ab8f4d09de13ac08e93a51e6d105606082b11d8a1d14a6a84e9082a3b423a2c4ed0e8a2a1c76842b189ca556a060c0c301820ac456280091e1a1d9e390868b16990fb603382992ac50ac6060831105620bcc1f68edf011e3adc1ae94211c6254bc796811703d62bca1f6c2b105e60304188808f00ce0a64a0587d510de1e5406b81ef1e5a1a92158c0c106224f940038723078e0f240338ecd013253fc9c382c91d6e0b2c11c829905ea4e8a060c0c3011e001c03387211d0e0ac4a84952101ae1e3c46187ab0fbe20ec1f68c6b0ece266c77f88251df24e9477d8a1d0ce638ec24e8015002e12c40ca82b503620b2c1678dd3021203024cdcd692a423a1c04787210e460dec636899b0332065c6e48013022a06c415982cb059e0b346eb8de70e9619cc70b948f1e3d1d9e63583ed1d0e023c03382b12a12548406b878f118620ec3c688c10f06030c39087671dfe2094a8e8efb01362f342798e1f1ba51d9e63583ed1d0e023c03382b12a12548406b878f118620ec3ef87ab0186001c390872306f6266c0cc8197002a004c08a81b105660b2c16782cd1b921d9c6f3874b2a59379e7078de71d4201747b247678e461c84061837b1336023c07084f709e61d9c735874b0176383c02e8ea09b931c8c3908c6d0d163d5a635c3ed056254240618ed71d9a31ac6b48ec91ae21aac76a4d7180e611c4312845298d731ac15883ed000e542439085992a9d31ae15895091d9a3b141f68ed71d0e023c033952101ae1e3c461883b09ee1d2c3b343ed9d0e023c03382b12a12548406b878f11861f7c3d5830f18d635c477f84f90d5231ec302861f1df20fb47844d71861e030c04787210e460dec4cd8199032e004c08a81b105660b2c16782cd1dbe38146ee8e992842017407080ba98d70c3ca848ecd09f21aa463d86050c3e3b241f68ed485633a1c061808f00ce1c8415893fb01ae1e3c3c888c311621eac3ef883b0fa231ac6b88dc91dfe3be47548825274a0a6477d946d1c7618141f485931ded))) (q (ReplayFast.packedGroup 6 0x1d144cdc0072959256e0cb84f90e4216643e649318f26035a3e6c7270e5a0f7c13d87468f2b1cb439587290e460bac0ed879506f61f342a68e7d275e378a3e6c7210e46312c5bd83cb059e370a3cac7211b96398c76881b5079615345444747800e1c843918d911b0e4db41bd8794832f04740cb874702ee3a9a3a3c1971d460dec39687210e4e1c8c1ef8e610796312c2a682ad1d75065e08e82b3032d1d1636c86cd06c50ace36c86cd02ee0d8a0cbc11d05ee1c843a282ad020a01ac0f6808f1d9a0dec121876b0f1e230c3d587df05660b2ca4387470362065c0c981172a491dae73a8f4d0206546a3a3c1050e5a1caca4194868e8b1c9c39683df0e561c8439484df03b60ab4396872905d61cac39087270e461714766837b1e9a153453f8c5918d2312c5bd80a3042a370a346c74b1ead12be2e4858e892b15042e4441582e207621f6c1651c8d0de6291935c86ef13dc07a427ba9d21b64366816506c5092ea4480a8835f013c04441ab86f2153c3a38e6683231d241bb8a90829f3bc453c411b8fbe1eac2a680071b1e36646b3824306f6046c15c411d800e36a2060d5650515001e00380c104960472003c11d0182001c391830d069a0f1ca84872d0e4e053c1f19443286a1a74a798dc4829f0474060835d2a12053ca26943118d9030608e80070e421c8c0c8809b0182500c0d78035095e03cc27e83c7294a0f2413d40c18322026c0a780c701a2047406080070e421c8c72181ab1c8a0c241e382c9079200dc1f684ae8357030472182990e4206449d28491023a06ac36a86cd082a2b1431d949f28922b5ca1a8bcd1ca9105608e83112acd064608e80070e421c8c0c88097035e00cca3087210e46064404b8007035e007c0199403023a10545628495288650d4a87869c892b053c06081ab0ed619cc6db4415823a001ca0187210e460c441e394a507920ab413dc7210e46025c00381af0222506c0d89403029e09ec72b81f31cf909ee70a81e91c6d06460a780c701a20474060800700ce1c8c7218299032202649c3830905920b2c1e38239288d0646060811d18da0c446b486a4829f04740a781010322092e4ad80088323053c04d80070e421c8c12581af006a12bc07984e509fe09ec0c8424b829e1c849d2811d0182019c36a86cd1c86393c14c82f504962b1431d84ef0c1e547c49894d2829f040408e814f000e1c8c186834d078e54243968727082a1254a0d84ab84560f8a24ac0c105e6391220ac11d029e001c391830d069a0f1c03980670e5a1c843938495012e506c0d7811107c608bc07a84e50956035c0488093082912ae033879111621e840a4811d069a0304a774495823a053c1a680c11c8d053e08080070e421c8c0a782f1092a025c0d78033059252da24ac0c105ea390a0a7c14f023a03040d584950d1a2b1224ac14f09ca52ac08e414f829e04740c88309092a02440498eca892b03040d5811d029e06441848311158a019c06b878d11821ddc6b5867329cd06463908723012e001c0d781110066506c0d89403023a019c1e394a505920f24635809101ae1e343c888c111621f043d08219029238520a7c11d075a03047288e43029e13942758190829f0a640608e510126047403380d729a61e44a208e44823b030400380670e421c8c08e8e4929ea025ca0181af020200cc01a8111029e3bec9d284af1df203cc27284ff09e613f43a282c92a0e3c1404881f3143a035a0a7c0c1023a53d472487210e46025c00381af022204040d58093029e3aa4a848ec52a4219cc4128495089207cca188f048893019c22480d6892b13942738c7b1df1053e060811d29ea053c0f981e5287a3c120a7c11d018239243908723012e001c0d7811f1c020404a32877711821e3417a809300ce035c27284e90955047606080070e42053c3e695092a42256c08e8721274a026c06080070e46125472781af006a12bc2798f24892b1c8404d800700ce1c8c4cd8495035e040401a8111095e139427984fd143a37c406b4a1d80ce1e4445887a11c6251447a644958182001c03387211c2250ec72e810109de035c3c888b1105a125478b83e507e6392c22d84410a6e166472c499b8182019ca01943b1cba040427780d70f1a23043bb84951e2e0fcc63c495b89fe50823e6c721029e030400387cd023b50bc08e47cd85ee1c840a793a501821f347278eb10202500c14c8de68f9b053c36c86cd15e60bdc12584910182019c72e8e43293e13bc0808299092a3c5c1f98e4b08b651fc3af800f0509125606084f31ca9092e39093a50182001c03384ff2ac23c5c01a83f327c6392c7278e431c8a010c22d8101053202043bb88c10f9a53920a7c0c10356092c24a950918da500c50e824b092a542463687210e46025c00381af02220404a018e2300ce053c7158ecb0122112406b84e52a46166479f444980ce11220a7c24b092a542463687210e46025c00381af023e044401a81012806388c0a780670126256c06b84e509d213aca04495b818206aca8480670f2222c43d0895b0ce6532a4adc78d11821ddc03980671c1e3cc401f807d00fe0a9422b8f6d0c4a114224ac24b27f6053c54380c1000e39747288e4f1c86024c2758495291e047224ac299020203040d580670d121fb20a7c24b018206ac24a950918da500c0808a1d1c46053c390800716ee) (q (ReplayFast.packedGroup 6 0x16646d94191800e36446b3872d0e421ca439193f5023e35e417593e3059e2df45c3820316ea19d40c88db2843b500c71a41ab822605220cbc0071b29053e54380c08237014404b872d0e561c84391942681830304a84811b1ca2053c20a8e4f09ce161ca84943b1c9238fc0f384151c9e01b472282fd0206035c3c888b10f42001c6c186d90d9a065c1f68364832f1054727806d000e360c0b8816529b1046e0cb8ed9032e153c08d419782361b64366819703560dec08d80c1000e09ec10e8d9484f7001c3908db9056e09ea10ec007082a368418787210e460d4ca6b8d8126da35cc6d941ab82360304a84899b1d85065e0af817706c9046e060950900e6001c39687290236366477d8ec5032e209433981ab021a0874044805100a6013ca4082e71b8a3704536421d904a001c6cc84870fa106ae08d8efe832f0c3c76f8efe82371c9c39683df01825424391811b1ce23b2c1e5837b189e065ca18868b1e89046e393872d07be0304039811b092e12bc08681ab06f61d1c15680c10e4e1cb41ef811b092e12bc0d5837b0e8e0c9c04a811b06f61d1c086950900e61cb436287210daa1b34394936b0112121c24286310bf6087432082e7017e142c2c74641849a09da10ec6cd0e4e1b1438b837b0e5608742e186410ce60f2c74143278e5a542439482eb06f6043403986c50daa1b349b58089090e18c42fd81af1cde1cb439482eb0e463a0c6e2954c835f093413a41ab821a1c9c39683df2a1254840398ed71cc60f2c1938473035e398c6b7872d0e561c8439181db0356372a193d5091cc60f2c3a58ed1020613ac0f6943b0e423b2403680d70f1a23043e083270b1d1a362758f56895f0304393872d07be046ca8484971d9a0dec3a3868d095e1c843b5c0dd01c21662257d5090e4e1cb41ef868d00e61cac3908089095e1c842a0858e8d1b3b34346837b1cfa0f2c10e449781820c3c76f84968e8f1cac39087290e460144027948100aa37042708a7f1506124c53e44978182105418787270e5a0f7c08d81ed2a125484a1d942101c214143ca8ecd0f9a013c3b5878f0f22230c45887ab0fbe20b424b86a1082a1f3403986050e8e115c044474792b6110c792411baa121d1ca18811a92b7139c79247cd80da3c9220ac50318f5030620a80c10b0f540472344158182390c0358e510126392417b8a790e4638fc0f383cb02061f342c3814f1cba02642758e55082a50041658689058e08e46f5481181324d5a3e6c0c11c92390c17b8e3f0206079c72c945d000e360c72a84151022053c72e80990f9a1aac72d481180d613e4352869f06161814a8f4415800e360c086829305363904a2c8e5a8183030420a8ed90a9f001c0bb8d98882b030477d808f1cd2078c2a794dd10223b6473481031d5201ac17a80d70f1e230c3ef8825000e36640378eff021a121c20a80891d8a00743e6441585ea001c6cc872d0e56090c33982b505960b3c6e98415290d204641287d18d563c223e6c10d00de1cb43948723090e51640448021009e0bbc163454f9d52161c2a7474586161aa234dc06f00a602222c3c5052a72519a2a7ce6903c61c9c39683df011e3c14274854d1dfe557427c810300d60bd406b879111621f44762854f05ea01ac19494e48a9f3b140038d99021a0bd4035872d0e421ca43918c4b194a0aac5c3940105ce0a6ca2c8f0886271be446942b7a6d20472158c54f26b10586280863a81830584060427b800e0c4a060c0c10db21b34a9f827a843b1c843918c4b189e15343398f6881831c9c39683df01820bdc0f6808f0e420ac47598f451ce201ac1e58103056e51ac79f821d0b3213942c3421d9ce2040c047872d0e561c846ec81db056606d40798a8b0b2a1a6c2cd821c856f39c41e58f450e4e1cb41ef87231d960dec3458c4e85631c84158827b056e1d14a3885988e8b0bdc39087450b3213dc75b474582060f2c0f6808f0e424fe427585990b0f01ac04c872301e613dc16282cb05b250041498e98864f166c10f427b818209ec0038db906271d2c6d942b78e423c74159c0990e5a1ca4391943705890ac6393872d07be030418987cd023601bc1588095020a03d427b85011d9a0dec15942b18f9a1c8474780c10e4e1cb41ef872b03b60ac43e687210b320dec28082b38b0e3c92158c7210e463b5c6b78e631b960f2c0d5c1b5151229ec0d58a8a8237001c3918db91b22361c339837b056d0306060811b06164e22060c7290e5a046c04c830b0e460b14164824f05de0304083802905ee07b404782b101ea13e4281947305661c8c18580990592093c0038d8f2866362cab287ec8183046c391830b01320b2412782c505960bdc0f6808f01823acc74a8e7100d60a4c1e5810305625002060c11b06164e24394872d01320c2c39182c50592093c177823900520b2c17b81ed011e0ac4060850501ea041419340c185ee07b40478327020a03d427c850328e63adc04781ed05ee1dac3c888b10fa20302193c0071b1e361ca588d8b00d60f2ca00411baa76046a156c4730111046e003811b1b4a0ab40bb8ee0855b3b2c1bd872d0e421c9c1ef8e7107960ab40cbc7210e46312c6248f3e8237065c4ad874505660dec390936905ee07b404780070e46363c9b68db300d613a408d88c30f1e1f3c40880d7143a312c193940a943b07b41e4953c8e8b) (ReplayFast.packedGroup 6 0xa1a235c46b089d383e0da82189c0b01c410280f498db0174636889a9c03507c0534df98f3a50aa6fbc3c71bbb0e8c6ee4df38b3616426f8c4b1014d37ae07985129bcf16c411b4de386f607b40c94ddd86724e826e0c2091b8137661f384409baf018421246c5840a01c43624dd38436029ca5087c29b870fdc2144dc186224e126dcc50108a536dea3a84449b671e6c3c34dada966086a6d4c33306fd369608693789ad735ac3c34da1806e09da6cec4f5273535b62fb8d6c9b33052c6cad3970ed1364627a85129b1f21a42a84d8b85c60b843a14d878c0a19b26c1c803118936061f8939a9afb14dc0a54d79907250aa6b9c5a90a3135c60a59519032935be014827085d31ddca1f828285cb0ba439f82e49adb0fc423584289ad753341414d69a71e17a26b3c5f7085131ee10d8c798b36151a636c033028931ae3c394232989316608484cf017d313e1f8842898931c9441083cc87ef0fdc1fa86e096fb01f49fe8a7c96f71dd43a64b77919621e42ce47ef81fa011c16987ee96eb043c2894af39096232a1b4c7150cd90d861b086d306d12a461449475088510560fa84148017024c0054a8780464dfa3f7c08d0fdd092e046824a91ab01ac6f547ed80d61fb2468c0fb2915233e0499568919b0bd4ab6475f80da1d7a464c1e528a9231e0488e80918713a4a3448c1811a529a45cc723275106ae0f281aa916307949fb48ab83ca54aa40ac08d10292286003936c91370174138408180ce020203ec06700f9020e033808280ff019c03f408580ce02122f4c6e50bd1064e0478192850701ac14140a9811a02a215ac0910569065604781948333023c0cc444380da110a052c08d0149126e049849a888301b4220444780da111a222c06d08890a1e0358286851701ac145428580d60a12144c06b0511052e034814a829b01a40a644998126126224ec0930939029e04680a6868f1ba41a343458dd20d121a4c6e9069114c637385308a5f1b9c297452d8dce14b21a1c6e906850ae604882b8893f024c24f452b8dce14aa2f5c6e50bd5179637285e48bcf1b942f3488f9172223a42ec8b910b9220e45c88829127232446348479192211a3dbc8c90f6d1d96458876490f722c4449479b91621e6a41cc8c12aa11d76460875c9047230441c482190462082406c8231019200641188008fd7208c3f547db90461f6a3dfc8230f7d21e643d887890d321ec434485590f62152425c87b10951ef643d87bc912b22ac44d489191562242424c8ab109120de4558836910b22ac44246c191aa1b02445c8d5112921c646a888a90332064438486d914221b23e3c8a10f8d1d8646187608f97230c3e5472591a21c92465c8cf0e49231e4638724915b2334392476d91961c92360c8ad0d8100663b680188ed31da400c47658eca00623b0c76100311d763ae80188ceb03fc033867495070dec0f682fd077129fe0358f2894fb045c03494448b0b078c2c24a7b89ea35c253cc6e929bd287604c93b2933702649da495b8dd64e02437c099274d210e03a9364905b04349b14825821e4dda253c09b094d02fe04a80be8bfb1bb42fe44a9813612a2256c09b09590a4603982908593026416442c181320b02161c09905850b1604c82c4902f02649aa42c781320b1a1cbc723072d1c5e37587168acb1c842b245678e42159a2b4c7210ad1158e3908562889f01d422740bd812a02f205dc095017517ee37685fa8c071bb430145ff8dda17fa300c6ed0c01022603780888e331bac38c471d8dd61c7238dc6eb0e350e76391839c87331c8c1cc43958e460e523f4c097268906a604b81a8834f025c0d341ad812e06b22b5c7210ad5114603a845088a701d422947df800e52a23eac3f927151f4608694588f9b001c6dc47ab800e36ca3d4c0071b591e8e0038da48f43001c6d04795800e36723c9c0071b211e460038d8e8f1f001c6c3478d800e36023c2c0071af91dbe0038d788e8f001c6c146c5862252fa346c67f0e8519d6a7c807c8b0f0b2c1384585811e04540d981928a9f133c28a44af91561fa21ebc10128c9075e1eb87430cfe09d20eac1d70e82075224bc68305cd115617b810307960cba20ac5830b0a52f21f6c07508a90f86a11881287b316b4193c1fd0b2d0ade4378816855b54443ea427b87c21cd41ec421d83e250120c8c57f1761053e40c884281af23043d440c18182035c36c86cd28060d9208dc08d01fa0b4c02380a481af0304003811b02ee36946cc809303ee506c0e181b12886500c00387211b0253246bc8d7d05ee01a40f88045029e02943c288c30f1e035c6d484e926d236ca0a7c00705960b3ca6d8d908237001c08d8d9902fa3c0a08dc007023636940be8f3a8237053ca8495210e4e1cb41ef80c1032205c40be821d0236080c1568e7903e2040c1e5827a855b13a4a9a427b80d2024c04b87210e4609ec0d681b1285109ee0348093022205260a487a311421e4c08180d682370304393872d07be5424a908191023601cc04b872b2836077c0828089055a09ec73c42ad80e6139407a830f0d1a11cc3b7427b8182506c0d895092a4208740f880690126040c1e59428843b087406041918126500c00394b11b02361c03481f1079606446be811304f6080c6d984e9289509ee00394031b0201a40498721283606c410c87c711421e4c06b84e509d2))))) (q (q (q (ReplayFast.packedGroup 6 0x3b401584bd0ab6129a1dcc1e707711d7e3af8284aa930ce4a9fc3a1072d035622180d50509113e281844eaa7b1894a2e553985f203f4a3e535f87464d7aa9ac54d033154ce0f58117029554be20086e0aa5b157c9b9552b80be10aa6b8c1eb022e06cc6b85525820a02229aac1cb26a9548e45688950ced548644a8866a7130e7c9c4551f80e201bc11a8180aa3b01cc148802f01e9546e391839f0e854e763ac939caa33173c2f254b58d6e1ae4a5a551183f6504aa80c57d2a021aec35b86772a1f50543a65507958a0c4435055018afa4e8ca7d54ff8e7e1cf40ed81d900ae02faa72c5d729c93d162fe85fb00c23d1225cc8ad109212e2a7dc57d0aa12bce57984b4a9f31a242e88676a9eb0ea434180b905d553ce20b841f0071428e37490a2a9df3fcc944845b251553ae5208649127953a637e94e78eae1c62a72c6610bf5538e16990b8a9bf026c04b85710acd53766f8859ea9b336540d554d7846a0f8aa6ac50b0b91534e9a4874ea9a3215429551118aee137a884d111221206d482e54cf868a200445f93c29dab04c476a47fd910a1ff2a60c3a7012a025ca6054cb826207727abcf570e49428e3fd8a7892ff0b3c851492d92fe098c134892c92ff244c132897ea993173c2f354c38cb21c0aa60c5750466076a76ac6e311961db442a8ed4a97f19542f354b989261542a5bc5210a5952d629694b1868a215e4008856a95b195449e54a9807a01f230ac6150dc1529e45694a58ee61ab2a4fc8951011526645688850bc9525e44a86789cd7139c735548f803a00bc13b548b9d8e19e2a44c51909bd521e199938ca90715f42a95481807a01fca0f8814a8f708ac1ee5475812a025c2ba9471845a076aa37c095012e05740b181d49dc33b843b6546d9e8614aaa35c74107c51c163718704a8d30c1c12a8290a8cb4ff4a624b27966e2c9c2068b16a7d31a5c9f4546385562314401837ea8c3096c12e86e0a8bf1cd43978727067e1b8412e93a0a8bb093414854599e9a0ea405e54558b2e514606e8516a89f534424f544d80d608ec3ae446b87e211aaa24c09309d220e2a23c30103ea51f2a22c0fd02063dd2a21c20128830e440d3543d8dee1d3aa1dc1fb01e950de0fe80f4a867140c229542f89ea14526e1c5210aa517a62e785e893d301846e149dda82603d404b93a093ab27744ea840f13d12776208840b13b950aea758552a853043c0839066a84f153424c541b8f5e1e24053419383d6045c0c95417a83e02926f8c8791195379e07c803d1bce16c428981b11be1504e04c830901e9503e089811720a5502e09593e0a8131d843bc5403859e090c383540180c200e29fcc23d05a21c1a9fbc5dd27eb1c0437053e781e60384148802101113d8627d8f60a79707949dad44f02994ece1c8899aa75f167443a8877109e22dc298852d08b21adc38153a98cf24e9e1d682a907294e8e43488dd10ce2254345867727171ad43a6538987764e1619c8394a70315dc05c81dea6ff170c2e285410a294df69be8af10caa30fa9bec6590ca22baa754c3ad1d514de62e685e6a6ef21c443f53638a3e4d8a9b6c57f26d753842cf936590f223729b1d4e10a5a214446c53598a8615d42e153578eae1d0a9aac11f034d4d16345874e947b225478c49f78126024451e8f19112a27dc7b6c6e711593d9608485169ec30fe42274f578f7e06fa7a8c883113110b637488ac8847108c011842c9e9b042405f4f4587e610927a1c85511953cfe2be859e9e77213c44085e50d7614aa2acc5830ab13cde28f884f0a553cb61d883829e5306840ee4eff9dfe3c62792c6591d113c7e45688950cf93c7636d85fd0bf601841fa8424900f201c9dd94ec9e331a2c33d4f0d84660f72784c3ad072d3c162b88ef69e071ef44654eff9116211277dc84f0afe3be643a859c9def06842b24ef58bb600e2778c57d0aa93b86428852c9db31bc49e14ed786120f1a76ac8b70a5a1adc9e14ed18bb6176401c4ecd8a5a04c40ef8ecb8416168a40ec3a10e8508c637a93c3103a0f32112c231044a03d2764c139037d3b1e44a88ac9d8b0eb41e64ec3918a0ccc40183849d830ccc1c24ebf849e0b0a75dc093011a12da75bc09301223a82759c6e511593ac6a7e93c29d5b023c046821503793a8e75188649d53082c1ee4ea3916e4f0a750c5cf0cf93a762908556906321243dd42af80d620c4a3b82af1d3351f400782849d2b024c27588389d07007c1384e8183c6045c2a6800a9cfb15bc2b4446987e211a49cd4e7980b602f2738c05d04ed379e0878de69cdf0a94735c3eb08ba39a62218e678ece02021bbc1fd021e0dda731c0690a6e230c9cc814a9cc3011403480fb1cb206ac72dc79d0f0539660dc80a487730bdc1e583b89cab1bb413b4e4b80860404152845f01010fbe17b83cb07dd392607e84b3009202a2723c0fd096601241254e418086116c221876700fd38fe02780bc9c7b13e43514e3b83fe04940d34e378d0613822aec55d0fd138d607080df0d49171e2a085c18b8e1ccc2e04e318796079c33a4e2b83e25312714c1a7282204b42b14e2780a61224044436989060da2711c0410101387e2a485908c5713dc2cb46278c4e18ac37043fd87fa0fec3704e1d8b76144270dc3f70849385e27a844e9c2b13dc24285189c2315ec10d42e984760ba4aa04db79b6e) (ReplayFast.packedGroup 6 0x1d44559162a34b01d403891b8a2c74ca42d9924e9137433c44d916180de40fa816c16d0b913dde015801b0ae6109244dd0cf00de407422b80ed01b6226c28a493f8742069a44dc7850756433cab4893f1eee226a21cc2f504760b4c21c4fef81b6006cac34439849602a421c8787299a0a127bbc06f1b55226e44d84b10b6216bc2d3916308ae03ac03a807100de019401490331f663f747f7902d03ca013422c90491eee1d0c25f868309a640ec1618f8709ce458407d915904953dde39f83712b29226e8b18027003600a4ab2889b1caa3ddc9b8493f8f0a0eac867956922c6115c266914126e224fc013801b0052226c7bbc3a9028924fe1d58785219e55a426684572282458c9b88027003624fc1d18144927f133c7bb83ab08ae45042668785219e55a48b19371004e006c0a283a9127d458e07680e928cd4586039806f05ea0bcc7f84f7781d601bc01482cb0582250e8ac8f77059a3dea49fc949128624fc3739486a2b30b3c1698fe4a2a726e4192894aa28300ac00d86ed0851447e2668514a19f1e141d5806f219e447c2d49140a29b0b3c125514182ea407a88fd0cf00de447c1d549f38342278619c839693ab27544f0840d13e5447e0ba901aa19f1e141d5911f219d12fe07680db097e145288fc45b080a01d48a085a9223d450603a81752b11433e00387850756115c03a807300e20194015801b219e16a42d685a50b56450407f817525ba10a48a286ed0e86561497491a123e64a3c22e808f022e4bec6b39273008208ecaa087770f3a1d7421988b0a28b00ac00d84290cfe10928a0c1752465433e867817502de48da88fc17525d9433e22b911f0b6a16e4867817525c144be28a867f0cdd433e07f800700e200ac00d8429084a1bb433f84b1099e1d0c0ba958523ea4694867811703d6475a88fc17525f1445e96e85a925c11e16abf8784a21f115c2a34921852a49ca3c2c06f2b4218e4887845701da036c22e9117124203b406d80731ace1464955878524fd445e22d845701da036c28c931aa21f115c07680db00ea55fcacb4f9d80ea01cc95343ab875601d47ce9148a21b22d44278530a20b00ac00d84249f3b01d41d5914d109a16a48a5484d88ae156a1d5c45701da036c7ce845d075645848ad8d7322c50eae7ce863908ae0eac2ad845b22822134aa6911c909b01cc8938785852a24a21d5c4571f3a116cac8806f0f0a18e406d807300e200ac00d884d220a4404893914122ae16b42d285ab222a03fc0f28d672ade10a488e87430bc2010411d82952a821de43be87cb0f8e09ac10d821f059606c41e480bb0756419c0da82d1221a0e2c897510580e201bc2d485b103012136ac8806f0f0a01cc038915f22b244ac88291450b7616e488b80ff2b5e12c426684bb2b5a454c88784e707d621342a48499107a359c3bd9541223d56be07680db0a2956b608b81e501fe12c4267906b23af06d48eb424780de01cc17a8f8e848b091c12286c0ab57183c181947d28ee111c00a94bc9f3b01bc7c88f9d1f1a05ec7cd4f9d80de3e74038820b030255fc2d48f98ab471c0431d463988ae03b406d806f0b3618e4ad195a98a323e62ad3c82f28ee4e5ca3e800d0295568e2cd95a2ab4b116481555a38c72115c07680db00de568c28c901aab4705d431c806f2b4303b406d84570a3240faacfc5d70bf95666013801b0aee0512acac66f0cda175c300540785ea0194a03558d88720a12468c08f11a118e631c959502ea5632acad5950c7a566428d8e88ab3b0c04a025599ab32116caca863908ae552c07680db00e600a428c92ab2636566c93f82951271566e2fb8e70ab33115c07680db00ea565aacac6392b1a115c07680db00ea56540ba95978a324c8aacac45d0c72563422b80ed01b605d4490c519266d18e622b80ed01b6248431c845d2b2714648ad463988ae03b406d80752b2518d631c86cf0c69248622b80ed01b601d449095938a324522490c45708b6156c8a08073224e552c6b3911d052a2482ac8c02b00361bb42148e02ab1f4bac22e9300ab1b115c07680db2afe146497b558bab16117c22d92eeab174b6422e92e2ab134ba4aacc45b25b9359e015801b1acd4ebe14c9558924324e49d78920ab0f074c05d5585804e006c0e58144aa9b17dcaa651d7807a31ac0534db3837236ca844d08923ae06dc84a5089837206cc84455838de21d32ac0c6830172138aabfc4572afb552c2a3557b87d61262426c0e9004e06a49af93e08b0b1484295884d10c2200c2a981b30b0a08641d7837eaaf34f5c1a15577aaee3dd40db8fb8aaef06e40d98f72aae709a42f54db3814e36cc09f4e69802e001473455638746558a9e8c51f27a155c60f28838aadf00ac00d85f30851539e37f836f29cd499634087429c830f9c7204ff980ea01cc0378ff9053e4992933c07300de3ff414f9266aa970dc4aa5556da6f21ff63fe8342aad301bc823554baa964bfc07680e90b2d552eab4871501da03a42a285972a9555a61b89568aad71a9431c556981d603a4039807106c21bfc1b394e706720f1aab3c68f0e99559600d80290cfe1a0c13c538187524e02ab1c57103420762aafc43b124555762b88742aab301cc0378ff3053e498aaa9c07500e655462eb8636aa9f01d40379017052a49c2aa6c01b005209daaa5d2f90ab703b406d8518897b)) (q (ReplayFast.packedGroup 6 0x1cc816907d099e131c0099126a0fb01cc032906720b212ec83290498126252a816c4390e2a023429b81f309da115c33785f700e601944a59119053e248a21cc4b109da01c488084cf0b76414487b81e900e201bc7c580f9007a1174883807321f6019400d802905320bd421c824b209243e27ffc5a708ae0eac0388fff0a6e156c8804fff8756169c276845700e601c47ff845d205a156c880912703e641f483384c70027454404982f505320404a038013297941f622b855b096203e401e8073224e019400d802905320bd421c824b223a412616585f704e940b607680db2b253ffe03780ed01b656a2776c08d01263dbc2638f968b4f01d42d38eed22913e6e039807505ea4492776c3d5124f05d40eb45a787aa075c1d58457109a05d42da807500de1e848a0911f0b721d0c2dd802b0036444c2d38424921703a401393e111370e8c0d445a780de01d47ca807121fe03fc0f9859b0af203a425884bb099e451c831809309d200f42d3910b113638a40d88dd2913701bc03a8f9501fe01941ba838907de44f22d3c0ff0b4d0f5622b914103ae0eac07680db00ea01c4015801b07aa226c88f84250962133c4859135233a43240f989270a3137164008348924f01bc03a901701f201c48ce81970b7616e491887432b0a169c8f7490b9136115c015801b084a12ec88f83d500de065c8a081d7075615e4038890b1f223eac80c85370ab616e43a195851f7e159c2a68a0292170eac44d845703ae03b406d807108ba242c8d385371b8a1462485c90b08ba226c22b802b0036109425d911f07aa01bc0cb914103ae0eac2bc807300e2359c2ad85b91b8a1d0c29b9585233e46348b391850ace153414a89269b8b10142a189ef141e4434744490b9136115c03781d701da036c03885190b7605fa44dc06f03ae0eac22b807300e2226c89b901b23424a3c22e81f30a6e4bec6b3816f24e648cc020829501fe01f43bb879d0299226e03a92e887ab115c015801b084a15dc2658027028a44da0ebc1d708ae00ac013801b07aa15cc2ba8425028a242a1eac3d503ae115c07680db0a26132c44d890b80ea01bc7cd914b08b6450a44dc1d708ae0f5407680db2b32144a2d3c11723ad0f561d5807522ae4c8c3c2807300e200a48b0845b26364aac8df959b0a6e49fc14a892283af0eac03781d722ae40fcac3807300e200a427685a708b64c6c95591bf2b3607cc29b8101053249fc473823b280d075e1d5857908ae03b406d807100ca00a40eb800711362134776845b08ba4b0c6e283d5220646cc8e4890b02020a6488f959b0b6e462428a917f008212c426781e9087241f21eac3ab1dda14dc22b81d71136213422d845d07aa37162bc80ed01b601cc038912923264a7c959890b0a6e3712776c07500e64a9c03a80711dda46e26e2cdc50a293fbe16792c69ddb0bd40eb829902020eac0f994049297040414c82f5107252f43bb800300f9226e0eb8075075601cc03892eb23464a443d4c53707ab0a6449141d780de4074426889b075615e422b80ed01d6036c03a807100de006c014890b0f5236ac8198fb309da07cc29b8eed0a2a0f54398868309a6170c8a9894b0586075c7c343d580de36ac3d4863d11ce01cc7ff80711f6601d481980650e860f542db871113723f74507832d079656ac9a54eed875601d4037903300e23ecc29b80731ffe412414d892283af075c8ac4dc581da03ac07480292282447cacd84cf05de252c7f787431dda37127f7c759064a26e2485c73502da170a1eac7590e860f542e1489b80de3e6a3c2c5a722c118e698a845f265516f629b8a068b5f01d403790328b4f117499b43ab88ae1e14867889b0b7a116c1d58f77263e169c98d43ab91360eac3c290cf0b5e40b41d58785219e226c2de845b00e601c484c8639248a46cc455929e9193090c46a463987561e14867889b0b7a426422e807300e218e492f92b31156472231cc3ab0f0a433c44d85bd21ba42640398071005218e48bf91932b360a6417a918911923fbc83e82d3121523260388073232608ec07f80e900ca0e849aa916f011e078caa08777287e563441c463987561e14867889b213218e4039802902022324911959b03ca49a4020829f00fa1df43e3821b043e0f2c94c90e707420e247f791e3036a42ca873c0e900e64d545be91e2a13316c40b692fe9193226c2de90cf0756429c25884bb2132133c16588c92632024c873509991360a641d5909922c655ba853c4572b5d426614c890a91930bd414c8029096212ec98c909921ce566c27388c9214d4c6614c91f5820200f48fa50dd88ae116c96185af21ba40b2961d1411e29437622d800708ae03b407580db00e601c403280290e86447c98f91b3253e16c425f810105ea491428a931903ca12c434184d309ce0b0c86e957f258540b681692f68b7b433c2de958780ea4c8aa48c2fb292116f6867807100ea46e43c2889b0b7a16c4927807311564a9a88fc0ed01b6447aabfc03d229955be1928918aacb009c00d8144a8cf0b4c8fac815283e01f27fcc2991ff1458e013801b074e05122dec075265116be22b80ed01b601cc0388065005204048b1845b08ba47d414c85af263e4cd48e3933d2b3616f428a928324ba12c4267804103ca10e487a45af80e216cc2d79255115646fa8fad2b10b5e4aaa8b1cf9d234a) (q (ReplayFast.packedGroup 6 0x1cc03891b9254e4c3414c82f50439071e03a806f0f42115c039807102f63c9c8dc92a702260f5c3bb879d1c564c342ad85b7038e29f4900463988ae01d4991911f0c711f7699184cf0c71193e22f8f0e880f004c03a80711baa45ec0898073243e075c074802707ae0bd43bb87dd0f3a38ac91d84070362193c84a90892886069c91483752805193e00981d71baa01d420381b100e245ec0898073243e0f5c3bb879d1c561dfc3fa82f50532040406d801b01760b2c19783cd104201d47368724880f01d4038917b022601cc90f83d70eee1de432794a1020200fc22b8065027e49347cf92410816101c0538f8d212a48a4a869217289a024c47184c124953e7e03a802b0036109425884cf014e42526eacdd503ae03fc03a8071236e07940388075236e01cca6392a49f370f5c17a93fe9d5f004c0988e9380e201bc0bf493f81d2036c013801b039a24fc05d4dd59baa0794038807503d246ec009806f026221342d481809bab115c07680db1baa1462726d41f07ad37560eb801301fe00fc09880db003637543e2877b00fa393474994591d5e02ec1708ff89d5f006c014938104e23fe2749c77b00ea01bc3d0845700e63a4c7578f99254d3a4e07f807500de1e84098845700e2550474981811f3316d47cf4e9380ea006c0148e551d2539360eb801301fe00fc3e2877b0f86528422b80ed01b63e647269575014d35be00d8d6e9c9b01d40398e4c9f3301d403981b91c9b0f5c8564dd58b36075c00980ff01d201d4013821b043e06c40dc8e4d2112069c6ea8389079643526eac0e90362009c03a801303ae393484481a90ada06e486484571baa447c86c845f21c643942d487151f35375603a8dd500de1e843a185b921c539360d981b101d2036c013801b017a15cc26784c11f3239340d480db003602f4260857300ea01bc3d08fb70d923c9c2d485629f6f036c00d80bd0ae604c422b807100de3e7c0c04e4d80ea01bc3d084571c9a3e7c9004f9981b606c400d80bb036603fc01f80e900ea01cc0388065004e0b7417083a1034e47fc8ed91e723f6477c8b683e92a82044c7c687789ba706e46e94f8d8122090c3b04eed808a374e07d80a691771e6c3d641c781d2009c0e38389034d16be0dc8dd287ab006c0148d8b04e1075e0eb83d50b5e150c03a806f206a195c03a806f206a196c49c43d580de01d41ea903288c7011407d8db287ab18f40378075202e1c54231883711763a241b689390652273a0ebc06f00ea405c1b8806f00ea443c819401388ae03b406d80130a320f54037901b07aa075a493c06f1fb5091e03a806f2062569482141d7924e3e62009c3d503ae004c123806f1ffe16ec0ba8f8c875715e47cd424780260f540eb806f1fa216ec80d40139dda0f5400981d70756115c03a806f03d2091c0cb8d931f22405c80a84ed07ce406c2da8fb7209e3df47cf81d32ac9413e3c580ed01b601bc0328027011a03ec024879706020bec28a9013200a12c405381b1036a510c7df4fb780de01d480b80711f5614dc27680ed01d620cc22386050c1e1a9c811424787aa075c03a806f048e05d47ca4f9f8b721d0c7c9c0ed01b6134c28a4247875615e410581d700260f547db824708ae01bc4938f9308b23e7c2a18f9aa05b082c037806505ea51143cb4f8b89da082c2bc80ed01d601bc41984470c0a183c7c586a7209d3ede2da8ffe93ab01c40378fb09143115c4ea424780260f540eb8fb70756228412387430b723ffe0ba8f9980de3e62450c57901da03a4038806f0056009c390878d1e2e4f8c29b88a114053ede03781751af53e6e398873d1ffe17127c5c0ed01b61cc439e85c50a2a19fc3334edd88ae01c4037878d1afe3eb422c8fb11f6e16d42dc87151db9091e038806f1f36091c0ba8f8a9f3701bc22c81751f25091e29b84ed03d23e6c816806f00ca05d47b78247011a03ec9da5049a72e0532816c01b00520b841384f9b8e7e115c824806f02ea3e7a776c3d503ae01cc0378ff302ea3e3a6e4c06f00e636343c88edc87ab075c03a807307aa3724945817522493b767ff87429b933bb402183d5000e075c1d58075205a41f484c859b0b6a16ec2dc90b303d2372489a8edd0e86559407f801b005206c41d48dad04e2553a6e4c17500ea01c487f8f9b01fe3722859c075222605d49185099909a41f61ea81d700ea4ba40ba91489b5b36b403e50498e2a5652816ceed08be0f540eb8457205a249c03a9149229e1c547ff502d9dda010c1ea801303ae0eac22b80ed01d6036c03a807100ca00a4ac4919d097e3e5c0f9851525ce48c4258868309a613a407f82c321924ae417d914c9fff03b406d912e9f430b4c0544f978b76156a776c07500260f5496c81d702ea44fa2d3c5d70bf50f5622d83ab0026075c1ea85a700e61ea494445a78756075c009845b07aa01cc0ba87a922450f56038919b02ea43f2009c4570056006c21283d503ae05d4009443980e201bc0f481f31f49004e1d585a709da075c03980651ffe10e40f9853700263bb422e915b225a12ec82491549ddb07cc27680ed01d601cc03780651f323e3c7768f9f0976133c2dd860b1f2e3dbc7c688c301f651dca3e83030d4a3e82009c3ab0b4e075c1ea8fff087214dc202863d0e2a004c232883711763a24507401383ae0f541d585a71ffe10e429b81f309da) (ReplayFast.packedGroup 6 0x1bc7fe423f882a075c0bd81c70026115c22d854f047e10d403983d1243a044c1204435847e071c22e845b002600fc20a81d702f6115c0398435244e4874848954d220a03e490784b1053e519a21ac23f0a9e10540eb81c70026152c0808457220a12c40bd811301da036c1eb87770f3a101c21a8d73213510d61eb8779294200fc05482cb02260f5c3bb879d1c561de4a50845d007e01940138029086a029c16781b1036e161caa691d9247e4ecc9154587a42a4844a2191d08a9708fc2a781c708b6004c20a81d702f6044c22b824181da036c1eb87770f3a101c6b99246847f153c20a845701da036c11f85b50a3108fe0e3801300ca16940f280ff0a9e071c22e845b002600fc20a811308ae01cc2ad85a90b72150c11f8241080e0f4495042418b3603fc00380db00e6006ca1187c5043606c405e80bb09a6133c9518eab1b16565211fc4150b52166c0f280130226071c039823f21564a840dc8df9080d08fe20a85a90b3607940098113038e115c03980650056006c21284b10976161c2d58d670b5e371c85790b5213e139c1f58537080e283c3cf87a71d12528c3b08833116a1264120823f1186152c37988ae8b57044c85b92b71ba6396c2034587811a024c857454f838e117422d8013007e10540eb817b00e6153c2d580ff0b0e1e14957929d0f5201f4aa692668f53116c039929d0226115c07680e90eee1e744118407116244149568433086e12c426385912552152424c478580ca16960f280ff02260f5c14c82f50eee1dec3ce943f116210ec21b8e988b0f116c22e85a50b0e436caa690f08b0f06e407f803f00ca006c01481ab0f3e52842c380a48b4b03fc22e803f022601cc03287850b4a4abc21a92808f0b03fc07680e900e642c485295410eee1e74203859721dd10d604684348b57115c22d845d007e044c03980652486488492c85ab212e023407c954d243210d611d84352a8210cca0445ab8b56553490c45ab80e6488401f806504764414263925301260faca0483d6886b08ec14a808d01f255043bb879d287e51340a5843501a20a122d2c715221d153e22d817b08ae03b4074802b004e153c2b685731eee15d42d281a9094e490c98e91fd262e14dc2a68d708a9f117422d84570a9e01cc14c92af24ce359c94e454f88ba05ec039854f255e22ac92c454f820200fc03e877708b605ec03980650a9e553446f8923253a490c21b82f52ae1153e080803f00fa1ddca1f879d0226115c039854f228216aa2a7c45b253a490c93d82f50a9d16ae0898101007e01f43bb879d080e1de4a50859b000e115c039802b003610948a284b10f0a488495681e51b5a374c2d581b321621d0c49f91e08f0b040417a88ab05d248622a7c8b1047610ec1424415838e01cc2a7845b082a1e14955931b02020a6417a954d05d249fa20ac013026201c40378415030114e63bb943f0511105620a85390b62153c0e3845b00e64a7c3d4931e882b004c09885392a3e16c4105859b08ae071c2a7845d0226075c73683d10fba07cc2768537080e281c47389b90f4e20647448589117e20841e683b3020210523eec1c708ba004c01f8073267a4ac487a9333011a0fac1eb8777289a55349414539838e075c29c87dd140f14dc31c47dd8a72153caa5884d00e64aac14c89388a73115c07680db0a32071c2a7845b263601cc955878508ba115c3ee85370a721c0c45e88791ace49fc14a859d12511f76009854f038e1174098807100de281c7448181117a082c3d0c8790b4518e61b88a0e8b6f04e44f7454f802604c4038806f030201bc81f81c70026115c07680db0a32044c07480db00de009c00d859b0b62411c0f984ed0a6e101c3d3822d103223f42c4854903523f1c0db854d1f0e40ec26080bc83af01bc0eb85b720351316022811303ca31ac6e943d181da036c2a741d78202004c0eb81c708b601cc1e883d725110f46009803f03ae01f41e8954d275d0f460e3845d03ae004c03983d72529075e0e3845d002600fc22b80ed01d6036c03a807300e2019401487792942075cac5958f252a469c97d8eaf0b76044c28984b10976133c97a90d107d602a47c682cb05864afa0ebc7770f3a1de40e3801300e20f4475785b725ee46840898e2b25aa18e40eb85ad080e4be20ebc01308ae4504a50803f0056006c21280e9004e12c426284c3098e433405381b1036e4dec8f983d303ad18e600981c700e246840898073251e1ddc01f845725e6024c1f5944d1ace49ca2dbceaf08ae03b406d955500de004c09880710309101e0f98d7c87a31ddc3ce81c708b6004c03892df25ba466c08983d10b76445c917853711610f460e3845b109a4b720ebd51b034d071e0eb8075038e101c22b8f9725d108761d6836083af01d497581c79ad6115c0e39141080e004c0eb8075020208741e88f9d05320bd4aa682e924f90f4603a806f0f42115c07680db00361f7499186390a2651642db421da34a115c03a932321c639b408080ed01d2036c03a807300ca4a9c10e932105ea0f5c1e887770ef252846f38dd5265139b6015801b097610926eac1f3289135ae0bd840692a708ec17a8d6b12930b4c05241c783ae01d40098407038e05ec99141c780ea115c07680eb01b600a47cb81c71f26145433f8683058637544a98949081e4c526eac0751fde438a10ec10100ea)))) (q (q (ReplayFast.packedGroup 6 0x45c48b2917705320e240d381b112a510d622d803f0b5216ec038845700e6019421a917922e646041e884ed20e2023407c84bd85320bd4a2944398eee01f221ac45b0b52115c039807100ca03fc21a95af087246d48c7907709da24fc8b582f507ae023c9ff443980e201cc03283d1097641cc83f907909da024c7cd443581fe00fc2cd85af0962429a1c5c26b0b5216ec038806f00161e340eb81c70026115c6bf8fa51f6a10e421a8149097e0e2c25e8f70897f13b4038806f01b6006c1e89459127e3eb425884c11f460f9c7d781150366153424c942d032912f6038806f001609ac0e385bb0b523ed421c84ed1f4a004c02280fb037201bc03880731f52019417a950b294225240528fa7059635ba21ac4570e7e447c76e426b80e2002c037826b1f611056a1f955f050909ae22b81c700160f5403881d7002603ac039802b003600a401f845d238646440bd917d01fe10a46b385e1230e0a5411d95410ef21f2c13582cb059a0b0c8cb43d580e2275422d91b084831484295423f909e21d42d1413d808a16ba005c4150026075c0e3823f0016090409e42478e2a151a09ec17b08ae01bc015801b048e04f47ed84c50962109209ec24708ae10140bd9105096204f21c3cdf10b4504f6022808d022601cc0378065070e3f347fd81e5037203ec6e984e707d636cc3c387830f121e6ca11876501ae208c41c87c7027a101c19a849905e616121c3c09d08ae01bc2628fd9288a0bd4273838703e63f7c2d4957c870f019404681132895091e0bd811308ae03b4074807300de01941c383d1220a3e0c7ba8f790962024c27383eb03ca040c17a8763048e14dca518f89093216a470f438782f601bc7ed81e500de40e4273809300e63ff4089806502060e1a120c00b08ae00ac00d84250016131c22b8e6d047e01bc120808d1f0909060058457082a39b411f81d702f601bc7ed800b098e12c422b8e6d047e01bc1208f848757157c0d4424183ca08fc0098113038e01cc0378065037203ec77694a1048e0bd47fe400b847e10540eb8013038e0904005884d02f612f41d581130b3616a41ea804b214e079403784b1098210d406584ed0b5e3e2221ac1e5022601cc03781030b5e3de42c38f8887ab0794039806f1fee40bc17a81030a6e13b4a5e43ab8226115c06d807300de006c6c28fcd05ea0eac2ad85a91fbe07cc2768537297a51142609458875712fc01580ed1e2e036c160c519029316d421a400b838e105411f8241097a075c0bd8013022601cc037806500160b0427383eb07563fdc7ea82f503ca05221d5c11300e601bc032804b07563f347e982f503e238aca25879f288a1d847c6823b1f9e54347e543ab83ca1164089845700e601bc0328103075640047fa871507960bdc2a58c79043d0eae08181e5022601941c3c2f528950b0622b807300de01947ec8ffb204a079408182f50796152c10f859b0ab5002e0e38415047e090425e81d702f6004c08980eb00e601bc032802900163f647fd902903ca0f9c025810305ea091ca1c94a10ec23e3411d900b1fda0e1c9d982c11f860dd40d98192870f0b2c16c8e591f0508f61c3886e8017075c2a781c7082a08fc12084bd02f6004c08980db00de019400d84e707d60eac39a873b0e82169449f94590962002c02583d5047a1e7c0d58a7d1f7108f6039806f00ca1d843c287a9048608f47f147a980e601bc7f8823b1fc91e16075802905ba0b0a005c4e7022603b4074807300de01947fb8fd51f82079408182f50366002c2a58e810a92086c6f9902e8b4b1d0439f84bd02f6044c22b80ed01b601cc03784e10a2616a42d28ff7205e0bd429b8fd50ec7079408194bc8b4b1cfc3a084e101d2009c00d80291142169448583890ac6069c36d83a90b5709c430045a5826201bcabb81d511f6102c47b43ab838e075c2a78415047e090425e817b0026115c2d2855b0a9e12f40bd806f0b6a16a42dc8543075607940f98fde875716ac3a1845700de429c258876308b21e147f083ab1fbd1e16039806f0f0a3724800478587d6139c03784c5205a3e2429b8f8a8ec701bc7ea84c51efd16ae03787370dda366c27088a08b4b139c089845700e601bc42685a91f3236c46c28d8d0b0f07cc29b810305ea52f22a7c0eb01d21d8c06044bd81da01bc0158093097a3c5c3d144bd897a0e2c049845701da036c037854f0982368c7cc85188a9f0e2c22b80ed01b601bc28988e31f3223942058d9a897b0e2c0478093011a115c07680db00de35dc3b78f731f0612f425f8519086b16e43a1438b811e023404880eb01d201bc0138029086a3dcc7bd838b05820ea40d34435811e024c06d806f003624fca2c84c11f85091e3cf84352a1509060e3823f082a075c009824704820bd40bd89270206079408980e900de009c2a78e2b0f4a508c15b87c5077208641ba81b10366069c7e2454f80de40ac02583e702f6249c120902706da0794089806f00ca23842a5821f0432166c2d2854f201a3e34a85424780de08fc0e380ed01d6091c27786a52089091e11f81c7082a075c009817b124e0f2c12082f50206091c38a81e50226115c03780652056409c1f3804b0b0e152ca858f8d201a31ec2d2c06f004e06c40d994431f89161e19488de8a9f01bc07680e909da165c820454b8f8a1f04a118839086b10dc0a5424180e6) (q (ReplayFast.packedGroup 6 0x40fe10a8c489aff52d46bf503b827240e646587fb068a215435f852ea06b151c948503389e612a2758c6e91d6140c67a18530a05f1c8c19c93f6a05b15fca6e502b87f213ec25450298df25272813c5cf271e179a812c5cf2a4540361ff812d27263c4a40ec7231039402e2798518a0031bf431d4f9f81be03847cf4fff8b0615427fec6f90b0652727fdcf1309e6138a7fcc57f1a653fde1d28e6e9fdf1b8c3728c3e9fdb002c4ef49b1801626c27efd5950c053f6e37186e9130d3f660198035059203cc7894fd381de03c47cf4fcf861208041e34fcd90c63be27e5c13129d93b060c58ec09f8f196c3564fb78a1a03d2015c02b1f6d3f1637587550e853f0e11080f49f833a74098818b03b93ee60cd81da9f6f03b47894fb388023c4a766c5210aee3abc432886310a221d47664fa98dd2521a7d3c855110d3e9627f830b1f3d249e49386b10d6619f4a908556924f231478f8861124d3e8612e824f0bf93e7e16480371e253dde6098f7718353a8e3788ea31d5d3e7620d94e49f3707fc09281a89aff4f0c45a93d7109e35fa7ccc8570a593e5e9a193c127a53e4e08785189f1b3e1c6aa4f8b8ca20ba2787c65f0bae3c3a7c4c5831a71169e32f85a69f0f4d6c7574f85912e3e0e45286ac9eff1c547e84f7b8dee559a7bbcbd318293dd62e787dc9ee7275414986129eaf0f141b24f0f8dfa18c2659c68f19653bde3478d2a9ddb15f42bf8d069dbb4d0c6874ec78afa4cea757c52129f53aae2908e9d278214aa74ccd5f0afa3552740c02304ed39be37593569cdb3b049e28a789cd310ec3084e63849e180272fc57f076208549b54e5d82724f4a72dc40f2759396631d86330cc64e6a11fc139042a08fc9e94e518a1614fc2df4e4f80c2138a726c50d1c8b10742714e439e321a2c71fc89511b61d3a712c42104de180270fd13122761d2c89c4df38272147c5544df18dc61b9c60e4de78d1e50f26eac42109c5374e13083489b9301a49e543d58c160f526e3c36d06c136ce1d88e5e92d3002c4b44db1830611fc0bf49d78016275a6d6c6e51aed368e12a83070591361608f814498832ff46209327184935fe29686bf068935de2e78f1e9ae71b9c09c8f569ae31bc47584d6f8dea3ac26b5c63f2ad9359e2738e6e84d7040c135413d81f604f24bfc2cd12fd338e046953898f701aca234c7989ee5152635c1f31cc5011e0238fa097a71a2ca804a5f83de54d2525c22d26b128d60228e588ab3148c2ac48c785fa231a461c06d1185230601e88c0923f15c448f41c78406071a1d5c203075528760228dd2940f15dcac049d58c7e4de24c2c10928b106ae03481aa902b03e440a48e7811e1c840498e51274a393c0488e452a12390cab08e5d0daa1b34473496d8e421c8c0d68035282203c47898201018108f6184823c92b3013ca92455d8406157240bc307102d23de47b8949017d254ea4284a9006e0ffc77b82c6929300840118941858603cc254493f8c1e17a2493c6bb0aad247e0d0856692230684485c5650dbe4e8247dc08f01223b0247bc0df01c20b0c01b84a891cf183c31d89f691cb1404234482190421ea20dfc1bf027227ea418cebb10623ab2471c093141a4d0c50d48e184d20b52410c8210dd2024c04688df915a212425b48218dd2024c04888210cfe27ac458cec71e31208641086e9146a2286763886f8126024478c482190de208434189eb1d6e173c44c88830fba247a437c091011a09a416a87eb109b1ba4392482192b23adc2e7889911061f74486481986720d8a3eec267297d1f2e10583e28f531ea44b686830f951ea63ee897d0126023425b884511161ea23eec6810f97250419089108f533adc4c2479b8066007c13b478d820217a23c2c6df06cd1d869fe807e8ebf014ca4646a1859a115234fc4ff0e8917a6734875e8b5f01740a245a5882217a2262c65309890de62c183788b0f2194434888311ba179c35a87508b0b1a3c3458ce28ab71c042eb86308a9f04e49b1454b898a338432c8b1e898b196c32b8b5c897f10442078b1483af00f40eb444f820a38fa21ac24f04e9105637083f707af177c01c43d58de22f4c3a6438b8c3a113a16dc25514390b5e2fb806104ea19bc16b82db0e1e05243a184cb0a21075e07c941700f9071e27e855f0b29034606881c714be099c53441c784c6099453b40d1949229641348a4a80271a7c07986a08017034400581c7002601c403981d7232611748e4845b236655348c4823b05ea0a641eb84150eed075e038806f1f65034600581d701a20e2c22b80ed01b61464038817b22f90e2e06880710016071c009845700e60e2c01f843509620f542ad919120f639346e943d5886a115c07680db0a3212c407f807101da03a4039806507aa464426391bd0126139c1f582f507ae1ddc4118839093207a42a48595238110d622b80ed01b600ac00d8513084a0f521e8c57703bd0e2e037800b00e203444268fb085d353f4744426b83722522068c00b038e004c22b826b0716116c06882e9007e16d42d485b90b76166c038806f0f1a03b406d87431f32447c8bc91b520ee03fc0f495750b5d0ba603891411c49034622e845b007e16a42dd845700e601c421a80d1018e0f440f491cd236a4654aa6918b05320ba21e8c0c700e203a4039802722f245cc8c1918107a255340f781f520e2) (ReplayFast.packedGroup 6 0x25c04a81dc9fff1ba49c64ffb864a2f527e0cffb09c13e762708cad821214625e4cbc9064a32b23ccc13f0f32086a7c6c8c510c24d32784c3f309513b7624989f89d9b1bb4391833f0bb61b8267ec6e919fa33fa763c49317a53abe2bd8fcd2685373e0348dce9d4715fc6f9c6f90d161d326e9c5d10d2e4ea4a1e4d8f855242d26abc65f0e3934e62bf8c9499fb22b42498849096933e60c5839699eb0eec8804cef8d16124c9a984af0cee0aa41d686bb0732062c9a64cc38bf641f43014cb38262374a5c7d349219d2bce31b86330a064e6a55cc0ef04124ef2554c67f1f391dc63b88e88953f1bb433f90d895330eb432b49f9918a218445688950afa3bc4a7d818b0d761adc33e949d13bb0aa488945518a46160c9d1855093ab160c3a648df8a463ffa32bc6ff06720e8c89344af8d1619dc35a874e868f1ba43b688ad277612bc1a382d5013a532a261c65711be275455483ff1e0a130c24889f921ca104467c49d58aee0e8c4ea81a1122212842b286df072e44641848029015e0f144ee49d58922130c32b88df13f233f437490e50eda2314134840f110621844ea8eaf1aa2438c66a866306e22a2e2a2895a93f3130c2488cfd09221ba487288c504d221849c88eaf0caa2d324a9c6df1e12538246fc6e912a615c448888df1281254e2488edd1a31237e2bb89f9175a0e8c0d089110942159436f8397015e504c1df83251921195e2618d57225a357c32b8aa907fe10048814657979209a4374849115e615dc1d181a10a62159469c8d5b0dbe1be434789d5072e21fc1d694d28a631bf42bb81a11222128c250856505b6556c36d8e5889872a7c54584050dd2124426188df09221ba481d8a9889872a7c545867f0986106c32b86e90eda2144202907b1be614c232bc6e90e462eb466186571a5e0c944a946578cae0ba254fca8b07e62aa433f907f153e0fcc78984ff274a1bb433f90d9098e106c1d186e909222ae45c787571f1a3b34174865719a92e3e1f98f1309fe4e94376867f21b212ec248875b1e1e2e3c1928cfc971f32946598ec69573330c8a393b11a312a7e54583f315521ba454f4aa9895a15c44a08910953f34841d18405092219fc26184c720fe3524290876d118a21444308fc10a5d2a2e75186e909222ae46c788df208e1ba424888cb10962a2c54f909f19dd2a7e465887921122aa2545c6e91196212c3de876d10a21244545813927a633d454f49e1875a278254fcb8f153e321a67ac21503822edc0518cf499df2f546828a9f814612da545ca6d064a2a2a46fcbad19de2a7c05188de9b1f3a8c6c78ab90ade19fc82390990dd21c8c3b6885120e60e7c7378ac3027241c2839cab91d46411c84c86e9118a4d243b688510cfe41cc2d3914127a6326c1928bb6a28304e455f91411ef541ce561813920e5426633f86e91a5e169c4628d2b269242647bd495392a6324255ccea30dd2348455c81390eda2144296851f1a71363e7518d8f290a13fc8a29047228545163748d211a922ae429081391dc1363e33f8d8f0922411c374914d228a3e328a6d1451a5d3b7646288611db93a8e751914b8ae224444a0867f20fd3a8e6c790471d46521427f9142a28f1ba43ba9146a2874e9424886e9118a4d248a38f8d1e1e450a8a3cd2f1e1e44f2751cd8f07461bb4391867f0aee3a8c3a15127872a0b6c8934ea38922451c3ab8d2f1d4635528a3c4910eb645162d391438dd223149a48861227a3abc6a895031ef544f668c913d1a55363e374849115e7363c6a444158e4600e419f841495332bcc54c51418afe2aa2896cbc91aae09a432886f12259363e6c78d38a27f0fcc256513d8afa3dea898c85d10c9363e29188cb0b06363a897c6f51d6144b67449351116a1af4abc512980ae02ea7fcc57d1ff1449e1b88818a24b09a41338ad2a24709a41338adaa23f160c2be8d3aa23b441461d51178db61b4488b5119a7420e5c18482c2a22f0a3431d5113875a0e62887c6e31ae144361318b50903f1ef440f510b86720f0c1ca510783163c22882c69729f25054a1e51038dd61c8c19c86ff0dc1398e73182c2a2030db440c50ff8a462e9a87ed3431a2143ee19c839ca1f3148c6884887aa32534444350f78a4243d628f8d36958f09a41338ac6a1e31d0427150ef8aee4f6a873c6e711253e1e9c7951899fb1b9c5e08f87179133e63738cfd1f0e33e2872c6e71a9a3e1c6ab4e638bb6398a871c6e71ae23552751c6e71d463e3286ec41120f5436e207852aa1b31c8c9af50d580c210a2867c6970dee1d3285bc52120f542d60c58398a16709a481350b18d861b1c31850ad85523a82855d4b10a61429e84a88caa14b0aa49c4509f86724e241dd86ff06de0b6c1b1509b8afe1d327ccc51f1f313b161058ec4a13315fc6874ef58c0617f42108ef4a12f21eca3e509590f24222848c57f293942262bf859ca0ff0e8c2b784a1034224442b286db0dbe22e41cb86010612131c16181db015e00a4a88507d8dba22e283dc6e728d941de61c94e1184d02be057822903b541ce373876d10a241c69e98d44a09f4e9c3a750478de23ac2488c57107462442822c3ff2a5d37166e2872492a70e7c73749419282252447b82db12a60e8c0d081db094a4e4c2b281dd04b61b440ab816d06cd410e1cf833907760e5a4a0c033006a2502820c1391afd))) (q (ReplayFast.packedGroup 6 0xe8c33f8339229a062c06d91430dd230bc462888b19de34845d58cfc9a4317ec881840522c133ce1b8871c99df398c68b4c2f87460ce406d857d1196552c4348cfd0aa614748814bf78bfe23dc2d58bf7082b16ac37e85d707461bb43918339220610544a7819d19de30bc39887190cae14a41a683fd0c6d33be2eb91030dfa33cc78e4cab869a0e5220ac3a30672036c2eb867f228617ec20c841497ef1ba41d1894f0316224c46588d710d244f48a28ca5064a2f022ffc5ff0c7a1ba48974bad8dee33325d5d54b0afe280a585c6891f8d17fe2ff8b0b173f16ac1b883a3034235c42d5866506721bfc8aa87310be645bc38d816f17ed17fe2d583a30cfe17fc58581a1171341fc19c9103117214743008b4d880a41ea585c8f70b56197c2ff866507462c2c0c5907f07460ce488c9103006600dc2944b0b8dd2224c46588a510d245146a88b4d19aa1a3c7e345ff99220c945d6441f883e17fa47bc5ab213e23dc37485ab07462f2444988c511ae222c5698d710af21a2c3a687530d6a0eb46b74ad38746253e19c86ff223200dc766432386460c5c49849498b560e8c32f88931196231446b88691116253c6b88579219e25224a7cb0b173e33bc5dd494999560c945e342518aee19fc1d18cc308361084880825092172c2c5c4832915a523de2d5909f0342062c374890b119621a44a4894f175623da679c73119d30dc438c4c2f8b4e105c2944bab8a424d342a9858319e5253e6898ce9269a148c68449498dd2232c4348d211a921484617490b929219fc0d0914317921ba444988a5012e1a2c4858bab129e2c2e19283211615253e4a78cfd0bf6101485b4bab8c7a1ab24a4cbab064a323a485c1a111ef2eec1928c9e8b5716ac15f890b1be2252447b8c38929345ac1d182bf0342242c6f885711ae215e48b1894929b945be1d1912d29fe45b60708596a2c7458c60d516b921637c48a74ed58d162dea4a4c20b1daa0762485c6e922d6252247bc89310ea06842b883a3070e1674105857903b6242c47b8566a2d70afc6b889e18af22dda4a4c9490dd2224c46b82bf1abe06841d18d710af21a2c4f08752a2cf13f42545155a7420e5c1849154a297102c9d64949857e16ac6b88579129142d61d693d8929306842b883a327b20eb41cc83970dbe0cc42b489491ffe04c40834d71834215c48a585669adf0e641548678857f0afc6f88d71186235bc60f4d71857e35c460e85ab181e30e46f88521188a42d49ae4d71857e37c46b851638d1623149a49582a2b7062c9ad9144a29f35bc61050fd986e301c18cc8cb118a21a49a4888b19dd0afe2d582bf208e43f418c509784c62d3a18ccd4b178635543748457074622b43b988c51116232c43c8a21143e178419c8e630d160e1c2ce86ad03d2160408183210632425c32e514197aa0ce41cb83ad0ea21ae41a1826316c543f687e86e911962154290852d026242dc20288c511164d2443483a32282453c8a2818b06722fda8a7ccef19fd450646588791abe15f42ce50fd8dd2232c4348d231a5e33c424990fc9f13398c6514f7784c217fa77cc5d70bfd2fde1d18bf69cc74fa434b85d1275130be7c485528c971484205864b0482124c4278c2f1df1192e205852b096a212442942bf857e16ac6a98e631be20ce439188cb1126215443488b5185a192c6184c2d874614848a290b70a5a062c202813117ef41fc45c91190c02008439e81068c9730145fb840b0c9641ec8a78c2c9cc7301c5fc8c29081642da6a9cc0118260d0660d84931eed0afe2d5904722b61ba419c83a3119621541a08d5322c641fc45c9119004200dc15f84251cc617fc39e863d2282148408381310a59041e0ec81dd020e02fa8b1c8cb10d221540c5914519f6335c20593ad1a6d354e37488cb10d20ce439193a1072a062c1d6914519f6335c6a9840b228e458628e907a868333fc66f8d5f08160d028adc6e90746346c6918d2f1dba33c28acc68b0d59455673182c322a7008401b8424a29f14748a3514da0fe22e42fe51478dda175c9fa51458a42520a67ec5db0bb233f2128c3a320fe19fc2fd85fd0832094467e4dd58aee19fc05a8dd4a28715dc33f8023016a10847e051418dd23554897c68b294d354e3748d5527d2354a83fc6dd0bb644622d5c3a30b56068483f912d0aee19fc2cb80e701da12842808505224e39f420c841b08421b4436d86df0a4e00e49d082db1f4218ec336512d81c62ae2893c4f72227128426c507f8cfe41fc48f5101812a026c06c80e72911277e4b4800b13b244bc4ef50e58a3e41ea012c097004a41ca20acecd19fa009c29484149d9b00cc2948ecca0fb0cfc1ca497b8052097c15f80f4882b1bb47668415272601cc03a80eb0d4a18ea2d5c67f12f616ac20d842108320e8c19c938901b60b6c67a870120fa19b47d0507da0fa33f24bdc75b153d036e04b802f223100ae06d802a8b5719fc2d58a9f0eb615dc33f8fc1012a02d44bd9388805703b4015851909b125ee73180eb057e33f22d5c037004617642d5497992f625e467e4c2f8afa30ba7e6c7f90af63f325b6cb6d21c70c945f350b58af6309a84cc4fd0b2d42262bf857d183d15462498550a0fb03ac16142e98dc60ba2839c3970732026419f5071812e02641cc4cfd87460cfc01c819d22310d0667e8d4a867f0cfc1a08038a077) (q (ReplayFast.packedGroup 6 0x2314813888b059a2da255cc6e51f15122e2918b6d0aa5055e84f848b0056055c5e28ca9063e2d42436d4d31145055e84f848b02ae2f222c4c93110da16220abd09f02ad25e637c85230b0650ac3a841578916055c32b83ad0dca25e455c8ffd064a2eca55cc325177525e664f8ffd192d1fae05a83d082af15c40d083a3169a055c36d86df01b60e5c9d0911911720eb415482db015e1fac4bd84a1123e23862bc8be28fd706841d18b4d0dbe4e8416d82a9072e0eb406d857117da149436d86d1091603c41108ab912f2076c2b3809d09223a8444f87eb11c244145e34bed8342122c1d18b4d0dbe0e5c9d083ad0552308437c8b708917427c2454be38d162f025f0c18b03b12f065b494150ea50ac646288611126235c37c94e10ff20ac41d6818b06620e5a5d1c57d072a4e841d6818b293a1adc2a94a998afa1b9c4498a9911ae4e2a54cc57d1126231446b886111161d4c8a28679075a363a245cbc109162e8c0c58be100563fe45f18d3d18461a2c3748a9897c71be43fc886911ba232c3a686e90d1630f25f0c02b1ff235346998c2b0d161be43748b7a97832e8c0c5848b17c61b94192819117822f845db868b15331dd454c4bc183221b945d88bd117812f8e3728b8f17c6231443087f9228a322a5f1c77517c52a6654c875297c732546f98ca497c31fe443488dd153253825e8c6f91da92e8e24583a30dd62e8a0c8c57d03210d1e134834697470ce437f85aa973f1b944494b8f8afa34e25b8c68b1c7e2da62e7867892f3556c72c49538dd2527435c8ffe8a63173c261c68b0cf1122e24581578ae206841d18b4d0da21b7c88c93a100420b6c0838941225a165c0708371017e0d9c0ab81da8917122c2b881a100560e8c5c786d10dbe149488c93a100420b6c21484c3225a165c893837117460d9c0b1815d03b1130e1d181a1171e1b7c88c8571015e0e5c1d693a1055200a428e848b0056159c248853109421a7c28c951103b204c426189530ae206842b384911b59254e88e86e91dc2441469244c38faa130c620448b92a615c40d0802b07462d3436886df0a4a036c88c93a1072e008401482db06121514083842b128244b44bc859706e214041b38159091525062b881a11282159a5a6c57103420e8c7828569225a42624a9cb69074606845c786df072e0eb44a986e900562d345b88bb4969b254c2a28b8f17462da41d181a10dbe0e5c1d693a1061244640148571015e036c28e86e900562e7c5e894130a0e12845a684d897a306841d18b8f0dbe4e8416d82a901b61b4429286db0dd215c401580f11572556c2b38e590922130c78f86bd0ba20d1c1318b5897471b4439883710e352e7e6858b718df242425b4c3a303422e3c36f839727420c242a286d10ae202bc1d682a9223200a406d895316d2504c283837109421c7438d891f0c7a198c3988579224e137c202809d16e21ba47c38bd10dee52725b8c2692ae60b543f5888896d306841d18b8f0dbe4e8415480db12a61ba42b88ab90ace12446bb84c292a700ac5b48c170dce224c46b802b03420e8c6118953171d2da61d181a10ae2151419c86ff06e2036c88c93a1072e1c7438d802928be0c241e2863d0e6202bc28e850701ea128426c8405173e2dc44438b68973f0c945f6888717c52e3e0d083a31cfa3c14250912d0b2d1ff63fe94c8971322b42e7949696db44c429e45078a0e3eda25ac49309692b4e20790b692df103c5f84241892610441208eab10a6062c44a90ad2741252620890e491ef15ec2cf45ab8e4644649d080330b5517ae1fe83ec8b5700dc29494608b4b1b9481344159f4e17aa128c6e7271e1692015c9490056068420a85ab12de306c6b888f70af20944345863d0cbe1ab460c8b8f114525e67a6837703b5252601581a1074616ac4a4867f1711252601588f7973e23da2ffc0f10a250afe1948b80805700ac15f8415213e2db21a0c32506422c22015c02b082a0d042ff9143057e19fc20d86650bf6176c2ec89788bff0d0420a83a3182a1b9c87e4341805610541a0841b228619fc15f83a30cca330c2fd809719fa4224aa54341857e10546a986e722b62b4a015c02b057d0c6644b93491ba500ae84f802b0cbe10541a08a9f0e1e0c645b6857d0bfe2dc41928bec8bff004c345933f26de4ce21a0c02b0cbe10541d18341186e3054373894886832db41a08be11802303437385fe86332fa41928b6e8057539c20a802b16d20c945f1402ba9ce0c6433f8577220200ac2028415216e2db218cc319082a2e8c6034bab90c2154a5d1c319082a300418c8415180a1b9c46288cb10c2215419c8c2c863310541d183188c973bec9d643198c9630dc60a8c290dce0c62325cbab06830d043258ba317f92eae60986e71196425460f4ba389261b9c4fc4b938afe3dea20ac5ab213e1052585c32915a12b2e02d81dc8bff23144458893114a17fc24994f9064a0ca456b45ff864a2e4c5d18b0b159510562ff841511ef06841d185ab0ae235c42bc954b04a20ce437f9119229a0084398916f020e05b438c44158bfe105447b494f881641ea47bcbf711ee1ba42d58bab129d30bea7985fa929f231444588cb10d2224c46b83a30672253c0c58c2f1f12374c1928bbe985f27e42be91450926433c6764bab97ee17fc47b8bab0b5500ae8a185770cfe00ac67e85fa9757) (ReplayFast.packedGroup 6 0x53b2766c5430e353b0e02f84249d430aec1cc47058c8a1c12746c05b00be0752741c0950136138273ec097013615a2734c4e90a9a55ea731c15106cd00961d180970132038c0728df7004902fe08280be9ca31b7436783649c7f50e43bc462d8c5a1b826f9c7010c6d37c676b81fb0402076a6c7c5db04da17f26bbcfa1059135c60fb93e09adf067c0a081dc8d3b1a743b74d5386663482570cae315be102c5704d39855236a269ac09701324e82692d4e324d525fe4bf90bb05a649b267cc09b19f134861d883809a2718ac2b34685833e1a12687c7431d1a076a684c5970acd17fe06e85fe9a0701842fd469da70e1a74167879299fb00cc7414cf987e600e267ac113029533be18482c899ab00dc019872127c250740788f170181330e88f8d370afe352a654d01d05324a4264bc6e91be131661b18c4182d20daa61ec30d052125062b88940985b4b5c97f874b26052506293819f1282459c2b449418ae225042b284a9033e4e4a42fc85f21ea346a615c6d115e530a63808c050dc12f265e48fe70532498a610c33328c5304e1b381290dc1303606f80dd078d301619d8c0491c301cc07588e0980f016c62c4c05867a00e25fec4f70a252fde187829097db1d343a986f718fa0ec465a494b80d6252a55cceed15712f8e1d887512a0a0e0a5e4c29f05263fca5e3d02117830a6494a4bb782e607525d5c0b922212ea636f836297471ba47614b6da5ae0f2c91a437f87620dfa569c32915d12ae668485831a252a66653857d195d048e2ba8fc48243048409186e093f308a47e1499d83f60f1a4a4c5771c6d25062b88562923f26742bf899491c301c407483c706c1221e05681da8d0b149c2b2467185360a947f9465797de0ca457845ab8b9e19da06dcab901b5143e3808632892b104454c40db8672036a1dfc6891cd107164408f8281b7036c34281c4856300ac120c75904660e8c1dd94f0838b0e8c0e282b11292217c37283bf048227e21dfc67119ed0ac60e282b11a8a147c4fc42b1874606849d082a9072e0eb44708940838b1b941d18d11038a19c468d41c59a5e344437c83a303420e5c9d083ad05522dc206dc1c501b60efc37283a3056235143388d548563036c0158759046615d4158885f0a1e34445d1849519a1161e5d588c48a1f1b941d1867085630efc5f68bc282af1be4158874c81b7036c7fd8cb681b70e8c06d850f0d16161c37c81568b0f2ee41928c9c8a1f329c1928bc286271bf45b640db874606841cb83c3078a036a0e2d09f0626071437f83a30dca143c2a486eb0b56062c2c386e515a619c46674587805615d429087550a7e394438b85790cae18f42a983ad12f2161c5db82691849143e3388d0e838b0c4c37f850f0a422e8c2a486eb00560e8c2d5818b033607143458b4d19020c945ca41c58eaa15d429f850b1ca2247c38b8599038a18f427e8bc7110d2e8e2078653110d2db63aa853f0cc61c5a287c3a316da1bbc37e868b02ae2e9c2878d0c82af160c5a6874d0316235c0ab93a096db152401587550dd60e8c2d5818b0d162d345d38b6d0c7a194c38b853f19792d3637c85830a4650ac3a64313a13e0c4a48fc7550a7e53521dfc3a303420e5c1de83bf01b50c4e01585750eaa1b9448f8657075a0f0c1e280db169a0c4c69a86f90a3e527483d8579081e394466a43138dca0c945d8868b06252d366528b8717c62c2248fc65707860f1406d8ba9064a323206dc3a301b600ac0d09119277200a407a84a10b16247a54cc40f197527e669790dd1a09252669b894919f51a161d1802b0aea1c8c3428fc4892b142c24a497b8a4243fa42fc52121f1143e31f868916d91426287850901e919c62c186708057443c01543d78bba0f5a338c52311963ff443483ad19f2154a158c85f0a79055e154889716d102be32a8b4e80570ce405781570056356469486e71ac60e8c44988d712f6353c4fc8a990ce20ac469f497b874606841cb83ad29c234fa057c33912f6055c0578d5f0dca0e8c44988c511ae222c6e98d5d27121c0416d8cf492f7055c0578bcb064a32ba057c0af04a308ac1dd836d04f5041e0d09042815f055c37283a3015e041c5ea8bc30b9e27e41588bb8820f0ce40ab86e51792231443087251002224c46b80af0746041c6228d550afa45140c59140820f1b940ab8bc9118a222c430889311ae02bc1d18dd304a2041c67d8c0f1a062a648a28ba321661c04343818b05b618f4319825d2231041e0ab8bc9015e1b944628861020e062c8a28347864a329a083c157015e041a128c6e51dba09441348c30820f1b941d193a10552224c46b8397075a53842bb8d370afa527435c834720ed02be0ab86e5074606840838397015e0eb444988d729c22ee2083c6df169902be0ab80af196e0c7c5b140af83420e8c9d0911900420e5c1d681570dca2f243b688510ae202bc4a081070af204c49b18cf70822527435b852e815f055c1d180db03420e5c9d082a9223200a412e82db075a22e42b886e5015e0f144bd84a11cfa247c2bc8dc10a022f0488b86972052350a5f6cb4f17c71a2c32a8b6c9793055c69785cf1a461b941d18bc91a3627e41588d109793055c60e83a303422ebc69786e51126231485988d7111618f419c93a12232374c15482db04ba34b45b4870127d92f1e20284da9767208c3c14b6d8dca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e6608981e50f313f1e39e874105d502fe02780be9f8701647a64f99a75a147c9df4f598a0a52aa6b0cf991ac23d627ccc1b91eb12ea63688ba89523182c1808a90927f13bc49f4f8581f2020246dc30b05911d3e3a788950cee12bc35887748e9f236c45686af0e9d3dce27a84529ecb367401180889eb3424c0d990849ac306dc8e946458c8a35845ae863f16c13c265ae8af104d22b6a76cc26304ca30fa322c6590ca219145ac4d618caa19246b04a3f808228fa765c2a501091fce3e387f2814b00f40524e2b84a639c26f9c117032937b60f28fc29bcf15240d44dc78bee26026cad537065d35ae279851498830bdca124bc183ce45a251fc29f00f91d1e4b68746945b119c2264a2987d6139c2214a27807a01fa512c4f31e11283e1ae835304f5280e048808f210527f60f28ded298927be029827704e21a042fd49ab821a121c28c89590a2213cc27049958eaa17224c3c5d70cbe17f227dc4fb07f20fb246ac2af08861d36008801711a9160634985810e992606030827892e71cc42d3491f8dfe1c6247ec6e916ed23a69a288bd875a0f6a113c227078209ea43cc36d045609ea42dcf850ced20160308cf88f4313047b247178eaa14fc38b478d8dca2e223b4c0770ce22f02377c07120e6049401c46398a9a4772306c60f0c124bba2f5c2f50f1916f615d802a8b3f07dc04b810f27bd14ee0fb81a68a6b0fa402687688a37019caab446b81320254172890e887f1894235443d807e04540d980ff032a38fc03f43d586960d542f543d381320c1c07a43cf89ce0fac22043ab822a078c0ca4351824a0eaa122c3d3079e1d0a10ec485021a16a45fe42179302206a0e1c84f1069055e7cc94ec8233099c6b5406580ca04642de8135826a4d1a09dc0ff035600fc3b041358afe146a08cc065208e25ca032c06502ae283a032c0650b7a01cc0388119026205d409a954b06c20eb409d413580ca16f409a8a268233019408c85bd0386002c10b954b0a8a28a210bca2706da1be49e489cf00e60eb41d88c41067226aa0e1c5bd00e201bc0bf820b02ae289c03980710b3e21cc9a4821d29c1055e03285bd2a9604d62a28a2c80cb04d4032807100de0612032c0650b7a04d476c88bd10f201c40378ecb0301019609a80ed01d2165c31c85bd00ea01cc038806f00ca15fcaa5956926524ac48e3915f1eb223a401f81130302082c4fe85350df215fc2cf887510e6213c9a48245275a53841f38d951c5504d607680e90b2e16f40398071026a15fcab492b1238e4bfc0b688ab24b904ee9b189fc826b009c00d81450b7a04c407680e90b2e04644b989ef027604d46bf8a2706e215c4039807100de061c0e187850ac904ee5018135aa9635fc5074119923e1e8447e954b1fb61bbc08c89fd0a3e14ec449885a8233247c47e954b0f420f5440280ed01d2165c08c8701147e10fc0398071232a26544c388e90b7a01bc4fe813b075a0ecc1da836102f605d4912912b042e04d47c5413ba6da4d8c94d820b02620d440bf4119923e23f4aa587a1130e3f6c2de89fd0a3e23a437780650e0228fc21e860f0c1a1d340ab88d711ba213c457887927a6046419a859f027653624cac0ed01d2165caa58f730b79247e3d088fd2a96283a47ec6ff0f42289c2de48058b7a273c402954a8f430f543d0891f0b7a20162bf89b88f43247c5018a25123e16f43d08571100a41042bf89ee900b15fc47e47a18b7a289448f85790da215940c587a1042a16f42bc86ef278622d4402857f0da2371c1c089949b8f1b441d8899591fa3c144ca47a18dde16f49e187a11179289648f85bd0afe25ca48fc5bd0dde146c9e143d587aa379c85a891e930320141c0491f80e601c46e345b7831a1fe208cc119022614b21c0c33307010f561ea8de71302289448f83330dde01c403794cf026216dc6f988fc944b01cc03883bb1b8d26062bf85bc87ab16f44b980ed01d2165c2bf83d500ea0db497643d58b7a25cc2bf80ed01d2165c6f383d500e601c48ca897306da28921eac3d50e0226021eac60f07a93f0e07f8219296601fa7b9c07500e64ac499493c70dde1d343078701147d379e2de86ff144e379a6f9c22b06da05fa6f3d3c70dde01cc0388fc30ea1280e2de857f0afa280a516c00b145315fc4ec4a278afe283a512c07500e6276e94589bf8a6e4a4a494c07300e21b7436783668d830ccc36045bd8b7a24a2447c07500e601c43808df30dba0daa2dec0ed01d61a944df800b13b628a45168fc7144e1924aa5800b13b63f1c513868f00ea01c44478a250cca473c2de932e911f002c4ed8fc7144e1bdc34788811bce0eb4039807106de0d82440c5cd11ae2364440888f1ee53f1e03a80730cc618d2514c9bf1452289c37994c311664d2403980711bce3f0e1d68dc6945301d403995a30de2002c4ed807300ea18d43308a250cb201bc2e5935114521a2c14f8293200526fe19489be9f6f18bc5fb426b808a09aa4a4c0b9129138963418e24808f03f40234a4b8eaa292a51ac0fb14691a162b886849b1f1a046c74fa78dd23fba66ac72319a93e8637f875506e23b32798c7211e622b149d280c085af11ec16b4f8b80d2512a1f7c1e707dd137603495a689b7137439e84da9f13079467a4f878fa61df47c1c07d000a0a1277dc6e720613bb62ee939a9dbb25641724ed58272) (ReplayFast.packedGroup 6 0x41740b49068900f059482e461b900e0e0230ac61b0c2928ce6b09108946303fc10c4a138dda1902505c0f92901272602d86ed1391280602f814493930fcc84449c583d64e5c3d787c7029638440ca49a78a060fb24d1d4bd09ba0a8e00a8440852f0a5c93b9295052a408214bc2a3053a0a5c7f342a3a4c60a8c7f946718ce22f1a2cac59511de03d24c1c12b034d260656e8ac71619255e37c8bac92ab1bfc67449438712303249ec37106c124ce02a80889237150c2c749139e8a108a487c429006e26022a7c021006e10a20d7c1af0cb2411c48942ab82723ffa0ddc8cb0f7a06ea13cc2ab0136025404c8097014642fc8418493031a269a0d7c54f04f206bc04d80971402243c48d8933144615bc2b349338a9e28042a7827914621b9c509857b16ed246e52380e700620fb44f68a3101ce036404d8031012e145c48d8a230ad6159c9cd851d0e7a41ec202841129ca28ea48dc09b09264cc42bd8a12921f153c50082790af228c43738b7691df039c071809b012e34222a7c1af01ce00c41f680e7006206bc9cd86fd0c7a153a3bad3d30dce3d0a13cc1af01ce00c413c939b06260fb213cc77512c2291c13c83a52982241c04c9389135e1d640d7842f01ce039404a801d005e1a943458f3111de0bb472a87430ae615b450089ed14461b9c87b818d1f191dd604c8279271226bc52394c1120e039c07280950132025c155868b0d4a47ac86281b5046a48b213cc0e501c6274c13c83c712ce0c944b045538dca409213cc9d30132025c87d8279135d11ae341936084f3291c07380e50d4a1a2c1d88f0b0eea4d1437c8a12835f09e42a982a5124a18f40d783710dfe03940718719078e1cd44d041af924a246c37f80e701ca025400e8099005e025c31e90fb122e0dc438c87310e6a243c1d886a5052211ac1758f0f035d11ae4aa846a921f18f404a80990e621cd4175876912360c9448749258c7a539a477c681222d154e13c82a512790b46291855284f323bc13c94eb1f4218f449294e701ce0394351802f0522038c06c8095005a007404c893312fe3f1c2bb823704e205144a182d112ad25fe33f89a2926700bc072829101ce036428b897f12660ca44e4497f930625fc80149a3a202106c74149a1867234d24c1c6090c0e4a924bfc60b206d259e04c809706720e6a477c2790c7a43f42ad42d1812a026404b896711de182c8048feb05a23e52477c0950132025c7f88fe31f1e0b46168957711dd259e7c0860b1ef1250e04a80991285255604a809912fd24b62b6856884f309e431e9117124b1bfc06c801d0112153e2a28cf284f3153c07280e30c7a09e44928a411346539c1e389c90762039400e802f052224cc13b8ff5052e3fa2492c2790a9e43e431e860b124a190c49e80e501c600bca7383c70522245c4b38ff4924b0394071802f14762684a7383c7138a0ec41488ff484f3153c87c80e5003a0264017809706720e6c13c89250c16260c4aa892d05223f8a4c1d0f90c16007401782790a9e190c072802f0522244c48782691fc5249600e802f0132025c19c839b04f20394519898312ae09a4148893305363f8a2a7c54f21fe3d6430290f9013643f451b8f71207a14dc492865514153dc604b8f710ce641347f28fc89ee3026404b911d1f7928de49b8655146d153e7dd83ad0136025c31e8f711f5a159c2b594df0e661b4436d8637069a1c645098a311402241c2a7898a9f5b401c7b8c09b012e18f42b685690da21b6c87e86309eb33eec07380e30136025c31e8f7121fe165c2b685690da21b6c7ac86309f4706d410d4f719ee23eec07380e50c7a1c041ae956a9ee3181487c809b0062007404b863d1f463ed47d7854d09da0fac7b88499107a51dc221845708b210a47d64f719f6a026c7d780971f46153404a8f710062007425884b31f623eb48078427221a288a807c09b1f5e02547b880e701b200c400e84b109663eb421383130a2d3eee7dd9116a00f039c07185969fcb045c6354fbb8dfa039c07280e3012a007404c802f012e18f487d83710e321cc439a87550d4a165c17582752232401c807874b2021259e00e802f04ee026404b83b1138a259c48d82671f760dec7f251258132025c1d083988187230c0618a5ea23b045c635900ea233025404c82e52232195451b89550556268288cc93708d60aac48b5117a95a28ea886c09b012e159c07380d9006200742b6856f0a2e10ac24650ff81ce038c2cc50fd81ce039435250f9812a007404c802f04ee3fac17280951f02026480482d10542243a77ac67f1de941f633f85faa0e70e8483982bd20f941ce01c81a520e543d61c986e0866f0cdc099834492df25bc60450e582c60d9286ec55f270542de5748c3304ca2dba6d0c0611b4210a25e2d125221a2f1285ac6bd068542ce37686eb0cdd42b60dc80d0a13f1bb40298277049e09cc39d873712b20baa84cc767079d35ae26081091ad5424e11d8286a1231d9c0415089898e10aa73cc4cf1cf141fe2e6949895772aec09c8d22a0ef04e452b45918e721b240738e7d0b214106380836a870b0ccc1558384a0634d14a4d94c8a053048401c5027857a0e6a7fdc6810bf90efe32383be866b0cd41a24ff980ce040417989308fdf0f2c17b87ee805300dc017802900420e8c83e4fef849a39c26caca3f053e36527edc57d2b05)) (q (ReplayFast.packedGroup 6 0x51f2093c62d002a41bc18790590616416c12181550622417c079812520a604a409380c31b7e36f430286270c2a418c836829b15220ab414240159ef22b7401a801509de419c83183ed86022eb200ac155002a07bc0929053011e030c31680f3006a0fb4831860f0fd90fb61f6939b0c0a115ca3f41ef8c5a03cc06f812520a604a409380c3006a009c01680c703de078c0f6906b20aa417c6e08f0b061a41bc7b7905905321aa4831893f08ae3ebc28c90668d5336fc6de86ab20da4e541f6462d8c5a3eec82f462d824a414c093811100660eb431688d50f5e1aa428284ff134e41aa354c8d50f5e18b43f1812520a60eb468490590252049c0198dbf1b7a1aa430286270c2a418c836829b0ec22a460f680c3022200d41bd88c9149b066427385491e264192354c6a90c59269e8328a5f06f61d82484c9a720c52356093862d024a414c0f6808f0186342482c806b0fc624c401680270002139407a87d3075a00cc833810d1ede0a64351860529221d823f1c027005a000407b88d501e918b6013802d000241bc31680f701ea419c27b87e28ec30b0c82d462da0de049482981ed075a342482c806b011e049c0618111006a00cc161905b04860dec31682b90ce641943b089310f5e06642a489090fc71d2c8354761806a009c016800109ca13bc254906720c6141c6ce462d811e030c08887e3292a1ebca85819909de13ac2a49063274a4192161c2c92a7e0b0a061c761018640dc837414b8c5a052a061c0c311ab13e4833462da7320f3a061c76105e200cc06182c920b60bf47f240c3805a0bc40138761006a007c0198dbf1b7a0cfc06182910c5218b2061c03506ea1d841788111000204a4293812d20a23c4c82990650d521814317906301861664835476185ea416226ec1f303d241447a29054871707cc0fa8fbc860311c46ce42a3a8ba3fa2001c1e50222000ca078f8f0ce90a7614c8082852b0a4c14d90570fa241b212bc2a3080d0816355906e83ef137422040018002419a00bc4ed03ee418a000c001002b29047b740018002416403581e1002a41b400b905f03f60814100820920aa4144829940f20d603fc0478257052a418c0fb844d20c20bd414c804328a507de27884e920de07dc8324295802e417c1009053011e0824835820520a2000482c81e109da14dc4a5425788ae11ec238906120c6010c3b0840683ef0fe41c54017802e41440fc905501fe0054836800120b2078407880dd05320f2c0fb821f0b361464241906883ef005c82881f920aa03fc0ff9053011e081c835800120b20c0403581e10f821f1c41c8f8709da18140fb9062829b555482a40cb9156415200bc00120b20a64000905903c20404ace401580024164065801501fe41540fc905103fa41ac0fd905f002e418c07880dd2a8e41a200bc29d0c16117429b8a91002e36da00ac0cb0002416414e81e1002a418c305845d11aa0c0482f814d27fa021200ac29520ca000482c829d04ae41ac06580f120d20054a98846920c10056049800120b21ddc3bd879d18f6005482f4449a8c20b22065c00120b20a74065825720d613b483184e920ca0a56801906884af000482c81e1040e0824828959d20bd07de27484fb20c907062378f7282ab040c0808f3120a905360f0820504020824828940f1afa41aa074c101147d005610282011fe24142000cd09148241447b78015000241a200ad05503f6417c0fe906b03ee414c00a901120de13c418281010891005682a81fb20be07dc829801501e203bc07480e31b76095c12a905b073a0dec4fc8a4d1e060702000c00120de3fac80740019ede03fc0f09009029a000400182f91f15053600a80ff03c2053403e800d28c90536033801503c203fc5be945320a60c14100905e802b29040778f6f002a517414f9056802b40948368f6f0c0a187c312862320de418c277801520a207e482a80ff1c82418407480e31b7e36f4146829506b605547b89056802b4094836861f20de189483184ef1ede0054835820903fa372482a4015a0c614dc837860503c205343d38833088a111c03d8011002a3e2c81bc3051fc940961528f6ea02303bc148861f1fd641b2807d52920d9402627784eb20c6419c832900388de1f52222c53708893fd624195549b933fac8368f6f01fe417c0788dbf1b7a4174a94906f1b92418c31283d49b93078418284ef1b9214dc835820320a6503c0478f8a9b9313746e480910022416c223860528d13fc653e90529fd71aaca9d906e9fd328fc82b4449822e023c0f084489fcb33a482f4fe387d6110a7e4c3cb10721f04a7b82b706a60ee4541905106ea414c7c58a3102223e3a7e3c1e51f8d3ef67de90509f8f41440f38fbd86ba417a7ddc34f20b93ed623790689f6341244174fafa0ce3eb62d490689f2b0dd47c7c1b1034d3e360f382f710713e0604882fd28f910e627c843890870fe44214295852a3de682e835320b13dc61fb94009eb301cc6df8dbd147e01f482b803b049a010c01c83f720c13846708905c9e8b058c8344f319ede3c2e0bc90689c230d4c8284d0986a64172674c34d20b9232604888c8978f07840f4906b09ee10e62d4859685130a243f6943f000210e25d6c6ab20d92b7614d8293053241b482b8f6f0fa2419a520d06902fa4172512c4bb144928ee06381f120a2057c0428f6e946f) (q (ReplayFast.packedGroup 6 0x1d400b905905ea29047b7829902aa019c00084f50186049c0d780f50616416c048814d28fa23243bd86051c96164c830414d8186034c831807509ea000409381af01ea0c4482f830b20b629047b7801720b20a640fa81e708ae415453f93eb1475030e0a680d320c60a24061906520de034c83184f5000201d40a6824703ea504c82d8673002e4164121802d05ea29047b78299002a52443e7949529460ae41ba8515096212742a4818f03dd091e06190650126091c0699063029a0a263028f72848f00b400b905905ea29047b7829902aa1fb20fad05f03ea079c835882520a9053683780d320c611c45d640c3a0de034c83183f907d900b68348a3720a21394069906300ea29047b78001201241bc061906b09d2419c832846f28ae00b40a640c38186419a069c28901a628dc1234289802e416483382a314823dbc14c82f5051205542f4906908ae2f1c82a816320a207cc412906a8513005c82c906705460bd45208f6f0532055414442a38c1e182c093906e848f419c00b905905ea29047b7829902aa091c30282a320de049c21f84ed0c4d0a8e5208f6f002e4164828906705ea0a640aa893f09de0f8422b853720d241ac2d49374848f005c82c82f514823dbc14c8155048e41bc30784ef13ee1fb2123d067002e41645208f6f0532049c305845d13ee17ac4668626802f29047b78247060e416c186905f002e0aba123c07302aa29047b780670002419ca2b906501260df483182a309ce0fac152829f20da049c82b905d20de51741a6835305f2181482f905103e251f4a3b84431186115c83590691f5e091a1bed06700e6000427a80f5006206bc836862508e2385a151d06700e60004151906b09ee0f4c07a905b035e049c31642a3a0ce29047b7837d08ba049c837838b05f2139c049815514823dbc033947d28ee0a8c4618e1085470be40aa8a411ede019c74a87770c0a0a8a1bec4e70126419c039815514823dbc26e812720de0be41c5837d0a361814020945d20ad13765208f6f000206bc07a84f920de181c17c84dd119d18b68378673126d0f6628a83d90a321a0c9ce425984b20a4221fc45d0bd10da617c947c85fb0da40d3429588ee18949f38452802f0bf415480911f8e03fc0398067002a000400182a5053e417483690571f92093427282950c5a01fc00b906100c210fa316c4e500e6005401d804320c210fe67c843f20ca139c831429587961ddc14a880f06d30dd41dc401788ae116c00b906320d618946dc4295802a00043bb877d101e1f1c5418a311f1e414a001cfc702aa00540008ce920be0f2c1b4829520ba0d4c1aa834b20a23d64001946486d3417c82d809720a643ec1bd8916852b3f1c0aa801506ea0ce41dc8813056e1deca2d8f5906be4142141c61d0d45049e141810d1ede41b427c905d052a416414c82f502aa0da4302861d20c641a424187150cde049c2f4845b20c217dc82b823b050a50fc3bb8a3e824f049c313c0c320d50da6836905d06d241a214ac0df2a4d0a0e27c906d00021aa417a906d052a4174313905502aa13e483484830e2a146433685a90c0a18748359063024e07a4141853702d2414214ac4f9000218b482c8299052a3dba354d0590c5b0c3c30f951c8c4f41a430ac10f09f23fd21ecc5150ae61462157d05520d205ec82e41efa7c2414a0d2c1e92891049e276906308e2005a061cfad09ca00042cb402d861e22ac82c4015806a07bc831812720a6005427284ed09ce1854835401582aa00548289069034a41ac013802d0186079482a82af06ee419a157c0f307b1030e00a9051018604447c581a520d6049c82980350126419427e82ae8c2b4194157c55f1e250ab627e90dc834b0ab482c81a5061a005482881f303de418c29b812720a6030c08882af297a024482d83911b450abe01982ae834b05540d242af8c4e181414841a5a0be07bc8318111002a41442039423055a41640f9853700d2030ca5e8f8120b60c1c0d2874b20dd06960939053006a00cc048809320b6069483242ad802a41440f981ef20c614dc061811102aa0ab47b78f0b20aa185483794bd0066024482d82af11b518560aa801520a207cc0f790630a6e030c1f0c60f15ba0a0a157c12720a607bc831801520a204441ba839120be101c1f083b8855b055400a905103e607bc8318537024e414c061803500660a64141860f20de0ab4048809320b6419418581a589fe0b240d28f12855b005482880c303e607bc41d906285070abc3a68446824f049c0aa861520b20a0c00a9051004e00b400084e501ea032e833810d2852032c7b7412782aa0ab4837861520b2005482881eb03de418c0618111006a03cc188830b20be416c1bd8127149a0a0a156c15503de0ab4831462783de418c00a90510222009c016800101ee03d483384f709e641ac63590648c2b05540c5828303de418c00a8027005a000427284ef09da41bc835830f01ea0cf409785270ed50ab62778283802a414404781eb0222030c7c542058c5e08120f7c1ef09ea419a0f7c03520ce3ed49cd41278f620adc3f287ad299a090c4638283063e2a0a00ac035002a41bc09389090c5a0054837830f20b207bc185905b14fe0a644038f6e83df18b400a906f061e4164035812520a60c4482f830b20b60dec0aa81ef01e6023c0618111006a1f3ca669439149a) (ReplayFast.packedGroup 6 0x139473394c50f4e20cc72691491fc64542733ce751ccd16fe1b281831b8216fc0fd82368ab709342ad82769ceb12046e481af049a014c0378e74925b171c49685989ceb09dc0a894f29ccf11fc9f791be9c9b304c23f93ef1c9a4952609c35508fe4fbc1058bad262246fc90381b30796040c0d5c1ab043113fe1a692f686ab09340378dc9035e014c13b94f3025604b42f88c1309fe11fc9f78a1306aa39360bb92f686ab39d40c183550dc136c656d83251625304e10584ff1b9206bc23f805300de36c41d68a13049a09dc0c185f10bf2106c60994f306aa04b43708721227e03026d8c20b09fe11fc9f79311069a36c227fcdc9035e0934029806f024a3932253c4a709fe3c5a6e4c47f27de4cda253c09b09fe129c6098dc89cb3105c04b94f3025a30a272bc2cb0ebd3936a7982768c83014c3204e3f87424e12718c5af140218025c9d09511ba2e4a70bc05904ed0ad612182fb05692f061d58e3f00f91fce1e587f2975b2eb40f581e503e247525d6cbad03c607b48bb4bad97824592000c081175a00fc000439d8dd204e46e242af855e0e72708c8171aea0d8a6e4c07300720a4429391469b7f037407885189b7b01bc02890288c1b4c2430692949b771aac99c407d807e03fc03e4d7d88b635f26dbc09105e651f26becdd9008642426b6c091011a42f26b3c0b90d063f026b2c3a9074a009c5464d098d5218ea10bc18b042d1f6632a87d893574fbc4d5410b82161a6a1e6d27505264a4210bc217079933a604a82e498d70c441e340278652297200dc01b004e01bc6354cd3850a0c343c24c7b80c235b2635c14503091fce0f38103065e1fcc10f4c45a756280261bc0f9295130be07d80a88fdf1b743f74c2b86661ff613387fc984b04e47d44c1b961e433c5884c138dba0cf46174a7781fa092a369cc3314ee08545f544498da61b2c36c86df08912a2e0f18a8a9213043c484489b8dee226a21ec1e3087910e61048438888b13b42224bf18df2426a5f6c0911ff12f860808eca928300cc4a04b1f8db62c7a06dc5e101b52f1e273957a94f71b1c53d43d386e20f4a34ed4350d39289e07c8a268b23038c2c84bad807a3e123d0c4f30f412eae27f955a875706cc1d5422786da089a012c0310049280e0468a0296fb07fca064b75821239e216bc24f05ad2d66ac18bec96570cf46094b278dfa39624a0c01f12812c7e2928c2a95df04046b34025803a009256ec561201902ae0558e4c9523331c2bf8cd2889b1f5422684de951703ec7d14a8385220bc47c540a5859e029253fc20128250c2e1858ebe8f0b1b443c24a7b8d9e1b7436a83f8949b40743e892f6916f309445b8c3707da306a520c57f279128fe0158a3b8d0643620d5c7c5284606aa51bc68f294d20ee347883a9463198ca7445e9874e17a24d3c5d72aa250c4318425f851a097a4cac22d0aea265212ac36f04a9220634788811ef526562a1899492970e9c1f14587831a161a46ac13117c122de60d86e70eda22dc7d088d5188924de341881c922f1bb4932490989f2032a46acf2515dd233e3318a8a919b197ca7348c9a5820b3c86948c78d161a3c6b248c38ade19fc251841909c122ae27c85189137174434b861290db1b943738cbe838b1a2c0e29518907721b43564813812252ea407c5bb16e9201e02f84288fdf0d941b3830d04b11fb62f9866a8fc71b9c77047d984ce1f3e37488ad0e4a221440090b50bcd1ec6345950e8f4b11fc2114761890614423a6c1e5043506b60d381ad0406158a25fc4bf0bd62caa38ec09d059e3492354c3fd27351a8e019803722a63bd4214462d97f6189e5f8841117e517ae59384bf08162c7a25fc4bf164d17a61b6947a8aab0a7c718449d88b6127226ec4e9284d12f6078945080af076c02b81d8893b399c1e7443f80ce12f220fc5fb0bb23f020d4c11f0351100602b80bc87f30ff422843ef87de18fc3238b1e87df2c843298b5887db1b9c8534195809203ec0da941b03290f8620084ac87a7151437f871c8717054c19c8f5686fb1964a6187d9054d0da62eb8661083d0bf639984e285730ea40ec42af91360e52156c09b09fa50da151c39f07b90a263a083dc850b1b4436f836484ab1d641d38f0c848f0e9c1cf81a6840b1a0c28a41f589264e8c2aa402d80e600b20f7c6810c01063e2028491129105560a09380829b1a0c0154127821202ea069c6831755032e188943a8187040c1b4401783721fba002c3a707bd000e2608f4d004640ca000c00105ee417c17a8ce920b10006000800320b228dc82880cb002d000e0029063002e29047b780c320ae419ca149055053e000c12a8a7b20da1aac7db906e8187005c06f800520c654f4836824d040a0a42002c4ed0c4e419a000c00520b233a4000400595ba030c0028017146e41440f2942920a9001656e8a3720a2005c07b80e114823dbc033883928fa514c4a58777299a0014042828508ae10ec302845320c5030e51b9051002e03dc5208f6f019a5012000c00120bd00562d682ac8003030c0479053001a28dc82881f1002e29047b78015000250a482a83cb298a395c3d281b1056e0bf2061ca3720a207c400b80f714823dbc033883928fa1f04a118a3720a207c400b80f714823dbc0338015000250a482a8a7d07960fbc8298f95146100b61268f70802f419c01680d320c6)))) (q (q (ReplayFast.packedGroup 6 0x440c47040ed8d121ab2075c065137226c42a080eb139e1bc49e188b5109e11fc37888a70d0e03b223fc9b100ea01bc31e848f080a4eb44da40ed80e601bc48c80ed20960a6495a40ed8d16272a075c9b101da03ac03a807300e20c4c29f89c70d4e1bdc34789b9265a472c95a85370c164d0433289c311022462117c22f110d112602f8aca888b0c2422444178bb609342fe43d59ea216aa1bec3d10aee1cfc271435f978a42da1abcaad0b062a92195ce6124650b0e3168c170816302215bc2a71ddd0abe07e90cc854f0a9c328854a854f13142a58655164907de16690a0818710a4212867f2b3d0046029824d0022022406f80e128ba030c14a8d8108fd030e00880530112030c07094208187030c0fb805300220224086810b12b24384991924d02e6452472b8e60818707dc029801112b2093404480df28ba156c086810b056e030c0be925521da455c097c27105963982061c053002202244ac810d219a014c008808901be517403780d9049a156c509810b01ee04343808619018607dc15b808d025e445492d811309de3e2c0f982a7055e495a097c08d0022042c0298089021a03dc4ac82c309de395c09742c383ca3e2c0899136856f01dc0b8817314990abe1ab86290ed507de02980110112037ca2e855b055e05f40fb810d23410abe0fb80530022022408691be83ef01dc1a981671499030e3af805300220224086810b12b20b2c06182f9025f4ce492d90f302e639848ae40c385f20bdc061816702fa46a2061d1cb06ba4c4a008c053049a0adc00882f128325172043c1f30a6e3ec42224011856e014c1269419056e0a5404380c3090e04bc0b8832b02d6115c1268bf725fa4ba427881f30a6e004408192548023268c00881f6854f07940f8923c83330234049908a8297023c6e740c381860adc09781710656014c126841717ee4c0a088c2af27c1030e15b8053049a5064195812f02e2021c0a382b7052a09341488cd301e603bc0728c3d28d2121c0b582c300a604440a585c10b3215242af8bad240e01a4047811714fa1e7ca11943903320a9c27780c324a90a9e962837b2615052e2cb92f8822305c40a38e5102d6115c03784030072044408f8bad125a165c153932502964cc215bc12f02e2021c0a382c3049a129c61e82b686ab1a2c3a7432b82e604be0438147058609341be8291187a037c0978e2702fa0ada13ec3a1072904be3e4824d06fa2fdca348053052209dc07980ef01ca30f404381470586284c130807700de0cac1aa83d3056e05dc1a589ef0db61b5476883d5022204bc0c5827d26264b34996926103e2024408183cb150627f4276859b0b2e4cfa13ec27d06bd0cae3e4824d06fa2fdc0298277187a021c31e8487052a1994320857906562fdc99c432b987a51a446386f10e0622cc9a49323262213bc0f891572596044c0488a83065a0cac60d47c9849a0df45fb829101e603bc61e8087028e0b0c1b6827b056e05e411a84870b2e190699c93110e964cd22e3c41109710ee61f3815886fb09340299419094d0a9e99185372669021e161824d010e0a9c23f824d00a601bc148815104ee039476889ee854f021c15383d3049a2fdc61e82c304c209f403b82b702ee0db40be91cb06fa0ee48c183cb235d0ee61618087054e093461e82b702fa2fdc35591ca86fb0df465a8b0f0cb247221bec3b906fa1a2465b43b98d122c421bec6f306f90d7e46386f10d1e0df45878afd1b662bb215bce5113dd0a9e04384a682b301b42779478810f05640438e27090e46fa0acc159049a190414880f301de03945fb8c3d010e389c31e8053142601bc0af835306be0d6c507815104ee3b4433286290b322db415386f10e0622cc9a4885907720adc28f852319190ee664c8c950d1e3f6a15bcb8f0a790a9e2cd88c715324cfa0acc24d0c820a4407980ef01ca30f40438e27090e18f40298a1300de09dc33285ef02b2057c1a9835f06b6283c31485990b8e2db41748cae82b31904029824d02b209dc332829105e230f40438e27090e18f4130827d00ee2a6c105818306da09c41658c13235a040c0f387f3043e0a9c3e487d70fb60adc9eb88bf077229e4744865698270f2c8d54a9b890e46840bb917c82b309343208bf7187a51a414a848702d605640b8919d22ea01b454d91c5232e46ac27781030122079c6204a9b87964662320c053082d18a639086e109ff149c27f45bf845a15d415c44ff8a4a00e2253c2c3049a11fe02982770bae27ba20bc24d28310d561268c3d28d2014c71f8270858709342408dc905864fbc5fb847f1b750b0e126806f090237240d7864129e6106c161844f0282014c23f8e7504e20b641478355082e0d340c181fb045637da20bc24d00de12046e481af0c8253cc0298417180a106c161844f028239d41aa8e6703624fbc380846d0ab609c416c8111051e17e4253860508ae0d940bb8bad298a1e7c3d39439106613fc514924d1826452227fd205261e378c96442c38b7e014c126806f27de11fc2408dc9035e11b42ad8641082e301413885f90c52284c17595091cb20a3c12684ff05852a5654d93d5152916fe9f78053049a01bc23f84811b9206bc0438e750e0211b42ad8641082e53cc6028271074a1cd43a083a90c52284c3968dbd0b7e05dc20d8e59069a2eb414785f9094e044430284570d4a) (q (ReplayFast.packedGroup 6 0x10a24efc57f1545190609c8d0a8bbf0ea4320425f8bbe097a497d03b13bd171e011892e83d71b9c2e3414b83d6052a520c6f9148106560f1819499d73b546754df7855214c232cc6510cb22b526f1cea91e7d374e04b809b0acd373e1d38d7e970b0ea45c249cf8e2e273a6e4c0f327b912ae1d3836d09551fbe36d86d50fdd37060908e309213368c46d863a84bf0cec12f466186da24222e4c6610b9136f693a829f203936c671d817e9ad3080c07a48bf917e54fa655d4691955268e3ac89a2948f291c6d84d67a95e3652523c329148d22ce45994c89a032cec32a8d28948f0c845c84a23882241fa051cbb9014633da4f6c5771acd26be32985e492c31a24a4544959a021252483c6e51ad109e65238907135e25844f68279144536ee6738cbb0926335a6d9d4a510a536563a0873f09c613846df810d0fe508de11b8f929b1b402c27046118b9a18449bb85e69b031a2c77b44038dbe100a6bfc7212ab91a9e06f80e10d4d34066bf8d011a51221636e86df0faa22142284d018816103c6804d7f881a103c6784d439aba15fc6a14d718eaa1c6a4d1c721134534266af857f1a8933e6463930690771bdc41d4aa5812a026c06c80e7154932be27b8514991b00d42144c6b8afe2c72325c40f0c95310627a8518985315dc21143bf877e1e5a60dc8a907b5182660d86090c164bc260dd28b0c0e4a5a609c4cb1c3526d65a989b51671243e2fb890e8fe3040417a832f0fe21deca668f8287ab0f54a644c0581fe087a5fdc69d07b52216442856a97f34ba4aac901a88071b742014bf78cbe53a22a5d53b0a952f1608785169103231c4404415881e105472d48859b72100a2f2c6e7115a221420785e50d7641ea5d6cfe11efe3f725c2c7210ae2245a5b6d3f707ae1daa5b2c29f15912a664ac8ff286630cc454c4b1192b20bba582c5f7140d2bce1908b84959b120c3374acb940e1c5c0694ac7958e26041328b649103004c98146c18dd21b02037d4df00dd08be1d2822e8d471bdc44040a581f20292017c02f0d451c0e4fc87028037177c00d450f8ae2143a4a0c035128127e62ec89f88333023c0cc4445871a1112564c06728a510fe080843e938b045c4e248818caa220224ec043093915560208554883f19fc20f45eb896217aa351c0210d4524fe0818f8c8ddf04046ca4303860624fa29ac0930a69193683886ee85d3193417447c9a24a1f2211ac6fb046918a6368862880c702d40314aa58a32136a474c8d711d12a6e4e58ede95330aa41cd4a918e622a0e39a82e68b0f148c2c1858694ff2b341928b04949b147c4d847678ece28a2507c521297127f609c90aa93f3106483e49f3a8d20b9a129ccfd27e209c42948252825304a41b249ef80b201740ef49df8e9e077a4ecc5d72aa20fc457949d78aea1d649db49cf89fe158a4e3c3391ba5269e340939c8197032c1b545c99df2269c23c959f0e7a1cc477c85c9138e17124d3d59f0e7a1cc477c85c90b86119c4d349cb81be03cc28b49c791ca269a4e1c34b06b60612455ce35115526e61008c6a936b192c5a1410b830a042c0c1423781c203c411b485990b206024d8c1390fc524a64948072934715b43a14275806e008c13a4969850a096249cd077166924d606e916c878b3cdc46b43c387860f1407a492f895a107405b8fc0925b165c10185688c6b18d431985011dd924ae1738e1705d5082610480f492533b14ab142a387760a8a491c33d1cc503ae1b680ea923b054401c46418aee190248cca910afa160c6644911875208ce05c857703b500163ac8233000924263ac94d691c3518416348bf9f360daa45ac6e5293122ce43f888b16d1229e86692f309664b72032c06503b9223e56f82691591221e38283668b330ea42cc46298db61b7c684400b801618a227fc00b09fd21660058908900b002c53f42ad80160ab2351c00b0d450f5e00583d68fe7002ca2b47db80163dc23ebc00b1009032e00580ca8f93002c839476b801630a23afc00b1da1165600585948b3f002c2cf474f801627e238bc00b19f1142600585088e0b002c60245078016141a19fc00b067d1c0e0058ef4844b002c112437780160dda37ac00b1b8103d600580f48073002c01c46f397f21f6458e45538926154a378cccb0dea3ac45fd41578272055a320c00b01724e0450389490b3e0772316c2a929e917063418ff68b5709a43e745998d0602e4176455b874a0f8a2a5c5050b2d1256662849519c1143e1d18f28894f0c9456443bf829e127a037c00b12223c1415e84fe80cb35c40ef401b851a143a005c00b00de0dbc037801b00c908d62e883be830f1d6411a83dc81d71d641d3949280df01bc4ef407585263632037c06500de0db4005401b8a86006a039c3a313e501c637f87168017002c0c38371094e24e449786f30e09002e005870100e21984aa9407181d601c4194892a80e303ac194818706e224e4038865126961a2c49a40718e02061c1b8807500e601c41d69041111e1b7431e863b0d0e129c49c89230dea229a253c32901d5002e075800b0652247223fc3a901721a0c177423187521a0409140c7818e01fa0c3c065046201be2a0801b80e201bc00d8186846308c4749813108fe3fb44b48d7f13ad08c6038807306c20eb410580eb08fe3fb4005823113b1006e116801a88ff01cc03887851252) (ReplayFast.packedGroup 6 0x1064461894901ce3f4c9f040e780ca4e041d48233023e025c5f589f90e1202e446194f501ce066c140875a80cb02e42bb83a90d0201945039111012a106408581dd08fe2fac0ce819f1fb253d2085c68100ca281c20c8577012a05040aa4065845a04ac032850d00ca08b4095810b1de904ae2bb897e821701940c2822101ce02e42bb83a90d021bb40a081dd024a0674096819f02560bbc77c89ed26ce030420d85f10d1a1b841ec870b02150616032822d017215dc1d483d9030a05ac0ee857712fe02e4340847f13564fbc5f5819f083d0f66116857712fe02e41d4868102da077423f8beb07b2067c0ce89ed08363e4c0798d7729e906160328879045a15dc4bf80b907523bd40a081dd033e04944f681850836151a43cc22d0aee25fc032850d88fe0f6605c8577075217dc5f58d6f13d9019611680e7017215dc1d486ed006a27e420c85d9118625240f784f30fa2019434683d90eb50196391806502da065a1ecc6651f262c1423f415597d611fa073c22b08fe0ea40aa85f7140e1f4405c85770d02039c1b98ff70eae2fea073c0b908fe039c9c083a90466047c5f588c304de09b40aa85f71292281c27986ed0d020f6428683a9046653d4402887887b325241d4823315ba4e0408f8a0709e619b4a7a8b6107b2223c7cf4b618e463f4c9f1415582aa039e04d80d901ce53040698949083614620aac22b02a922064408cb506522d823fbc49306a918b63748c490e4a082c4009381196611fa10bc217026253b43fb88030c5a36a210bc57701720ea49c081dd0416085a5c5c6e72071141e34185071c7e2b2a560c50701a5220644087591886350c47e8d5c910312ac621888118fa2b0419982ab1a5922061b6888096e71ba4a4586bd1ffd22069c4946907760d8413d816311012d6e5a88b410afe4f1c7518b5a93ab1be434589d4964312ec2114b1981fe35e256ac6ed0c021ca43704a8f8bee108a4abc66f056d22ce2bf93c717e10c8e3c484e9012603ec51a8323043121c601e80f910e122261f484b310e313745d980a6841313dc10447718dca305a383c5490b1d1a5e42d8b728c2749e416990d28bcf3c242f38ed922462dca2f3cb5d1db22f3a1eacb2116390dd63aa8ecc85471bf46ab428185760af48a18509159509fe37f875706de0a8c9e642558dfa2b52118c68f19c904665fa811911122e5208cc37505021dc4666868f04fe320408c8ccb07aa08c4a83825487ab09fc64083750eae04646658281170a331c3b88ccd0d1e1bb466489190b1e0f5465c8ec7199d0f563ab846b00263da21bac771199a33441748b18850332f45478b190502334413f8c810eae4f341b786ff0546309462942818ee20ba4666427f86522c6208cc27f18a60ccc3b88ccd02322c6213fc3750ee2255c66685cd199e1a5c58c82670c86179c45983d50c2221fc15483cf10e220ac3099495050209fc9c48707063e3202444c32116311dc658c8329199e2e2c6408bf50d16222466588cd0ee23342444c2671eea22cc44482a910024e2453c8c5297170ca4640863d221e33441b794e885f70bec58683211715398664283b118ad2fae137826d00712b1e036809309ce51f217ec73105f92606563898117d6098c5c549a180c2016c177488f8e46268473042c580560b120e2c1c5111d025604a809b09bd3cc680c8f29a03e15347df4f259e4a116422f8fd69e2f1ba434583551126231446b88030ea615346a9494f8a3e253a6e2c6ed1e2d26163748dc485c701644c28fc305c64dc26dbc61d28651e7607e8db68cbb117432e44db821a041426d438f871e502a12bc79d105214dc276825697070ca41908b8294c30ca45304af395e62b3c1928b0695e70ca45794f25a48211747ea4c8d803e32326f5c0df1bd53c5e33f934e9ae31bfc6b84f0d80ce01b480b4f0b89e213bc9764cf98e6651aa661c0130b1e330c67c41618a0a0582782d28b09da4a4a121c06b048530863748c209df33b5c1754ad58cbe1c6217dc329064a2b5212fc2bd04bd090e12182fb10252c865908b1716321a3c1e2415593f2055477a4ef78d020bba4efc57d13bd3bd66c7803904de1c0a776c66529cd3b86390856f0b813b4634494a6825304a43704ecb8cca0f4a762c57d1d613afe37386e917e53ac62ce93651ef5221e0298167110d343e2bb867f1a1d1a362bb868c87bb4f343ab83dd02c624f2754c41908421c1260bc6e70dd2305a749c65514b93a2656181391a5d2d9e09c8b3a90b72ebc09c8a6e838b099c1328b66831f07140c7885a882b099c20a48b5a0f61aec45a4e838afe1be48168ea9293936366c6851095b322dc1348ad892d31bfc375896906c13a0682284ac9cf31cc439f83e29803103c6004a238dca288a73ac6f90b062dea151c3390776439415144958a22108c2a38494878b0f145f84e638df61a3c731412780b2049a733c7d5089a1382731c57f16f5125624a931a85131ccc1444e6186722db2563c5e1158d396e34588b69cb3026404a82ea923b1c043828c5906ca0a3448e4029857a00a272bc79b0b5d0d8e6778da306c5007600e803108523a0a727c5a5116d33a604c8ce89c9b01542144e458aee02d47274e3f8aee02d47224e35a04247d4868450d8a1a43ba70dc24f1ce1342e07a85072225235601b8e80870353b446a8380856b1f9415a4aa3816e))) (q (ReplayFast.packedGroup 6 0x4a240219035150e05748c681e5251e367494594ef00fe04643bb853701ae208c9498bfd096218ac48d82030a9247746f98bc7036a4a3426090a886174a3c94880a502e63fcc07f839323ba0d44185877710464dd428885190f424a4c27a928d251612c4734430b823e4a2494881731fe6010c185807e86a3047c944929102e63fcc02181b106a10e4e08f9289252205cc7f98043036207241a8d0a906a2029c3c3877b0616289a1a8c0a5096212cc2ff8deb0fe64a32185c11f014a53bc620928e823f4a4408f928b06a24a3c25d928d07d6133c85484cd099612c40ae918d02e63fcc2a3830b00be3a947538393252614dc08c845d252a1c3c3a181450362072c43891dc87274a3c052937486a3144494742b59fe6133c85484bb251a0ad422e929509ce0fac1a88d87088d0d467f980f9007a12c402f882b2942029c0d881b51b0a4772185cc8d0616047c94584051d4a3a9c948854702e63fcc1a881210bda17c494a829708ba0f521a8c70d252a11742c28013252d0c2e7528ea70615047e02f8ea51d4e313c08f8a0127e60c2e2eb81210dfa40d208fd29100be313c0d8811f23ba23940b9815d02de4a4c7f9918d243603fc4e2830b18f64fcc2a386fd13b10c2e3be830181d2498a08fc05f189e0fc4212867f012e047c3af8e3100be313c1f884250cfe15dc0e4844c85af02942798516859f13dc28b42c985a647d215ad099144d0ace516928a82d705ac90d428382f24a42140c485252109ae2dd929084871a4494b41efa50e1114942419f82e64a42092c43d23b9046e0ae929081ef1dec51340a5814a4a3a06ec1b91bf23e22054c1672319029607b8ea51d4e0424087810d2152486c7f9808d007a019c0929297014a03a403f8c3724c6115c0f78769195202a494594ef033e17dc16b94a1250a2c84179928d09ce542a054c125252e04347f981092152029461b8769007a03dc03f84571b6d02960929297021a3fcc087921b021242a407b80e101be1ddc3bc877b294203740f780a52242090c0548a2d2512117c14192948153115c7f98067007a023494594ef1e0a117402f893f0f3a4a5494392850152498c023811b096206c40da93ab28864772054ca8f0bee12c421a82cb0151090e7f99291007a16a4121928b29de117402f92950ec212c402380a924c60b2c16785f7086a4a12121d29108ae23949448db708be4a520f7c275252103769488243251a03740f74243821242a4087921b021a3fcc092929704ea0294890900304850376087921b024a4a5c13a80f7021242a40868ff3014a44843be87c70eee019c06e81a505ee0bcc9439285063a08640d881b523ba047ca2040a58ef252840dc826b146a029493182cb06164a1213ac1e903ce4a4c21c928684874a2c3be87c7024a4a5c0868ff300ce043c90d8109215203dc12184e71e0a4a342d48439038e4a1c8ee83cb1c1d090e3bb808d127e4a1c21c92930467095c0ae918c824b04347f98109215200f407b823304ea53bc03f8275251613bc121929305f204347f98067021242a4046810f243603dc3bb81251072078c8ee4275a522090c949823325120be40868ff300ce0424854803d021e486c07080dd08de4e6c57f87d507ca152494684eb0966234424c91dd029e04943c58c3706423922121c10f243607a408490a9021a3fcc27880f705f24a44119928900ce338c3bd8e4b252a120c13a94ef04860c043ea928d1c8e0b2c9f84275944e3fca092c77929421ddc119928905f204347f98067021242a401e808d021e486c07b8275127e20e494381e5231a049414084b3251a157c1a88b7d03620294156c39125090a0605480a7059e06c4a21928484eb037406f80d909de13ac945928d2a5a157c284939e84674a44516928b09de0be40868ff300ce0424854803d011a043c90d80f708f208cca8594a104862b240cfc061007a1da42fb819f04ea0b2c05484b1151d090e0468ff3007a2f245644233821e486c0f481efa52616a449a419f884e201c2588a1d2241063e37288c4830b382c704874282ab173c0c7411d8cbe0472069c2ad06ee034a0a0c1dd05523b02095c2070c55047633f86ff0dd61c842d38aa90bae108475486e10016105c58f410b87623c5a073c5d112c102c69a489d480131b547128681001217ec20d80b1099e256408e40b18e5a02c404480df05660baa058c0e70d3a0302004c72b0e421c8c03284b10d020b2c0048da3016209b42fb82d919de236c71b84e327f612449d287d10fbe51cc3ca87470ede1f3427780491d0e29da058c72d0db21b5436686d70d022b5420d8b1101620bba073c4bb023902c6267811c80131cb424b872d0d020bac2fb872100ca12c416580b101ce2f343e8936901821e543a387930f461eac9f2800907d213745628791108219cc15a40e78162039c008811c81cf1b64366811d02ee057c1b340b180ca02c416580e7023a389c7a440e7979a1f4406087470f261e3c3d193e503c6040c3e680090ce613ac121879080cb1bb41d480b900ca08cc0738a3b08d6343c66a80ef059253d2073d4f501ce1c9c0329381075208cc08f809701721bb423f8beb0832230c4a4904507263f4ca0540e78e4e01949c083a90466047c04b86ed0da21b3c71280e70e0607bc384841b08321dac33640e7a9ea01949c083a90466047c04b80b917d6) (q (ReplayFast.packedGroup 6 0x6a60ff8097014a0bc407a84f905f24a5a0c1c45d0565035e7f980ff00924484033819f002a4a3405484e903d2024c2a68bc107561ebc06b89310f820c6c10c416b833e4a440d491dd012e05ac0ff8183036f059c7f94183802a4a3405484e903d2012489080a500ce00fc07f807f0eee1df44148823034a1f1c178821b01ea13e427a929725160fac1e78a290af61a6424f416b81520124890918d02d63fcc01f80ff00fe1ddc12b82b282d706a494884790416005494681832152133c0b5811883534a440548015251a012489081150a9a10f41d58ff30f5a508c0b3918d080e0aca0cfc049224206c40dc8b7521510656259846281534a440549292832703ec07f8a99215102a6052928f09ee02a40c985188153072c05441938b524a3a054c457002a4a34054928b09ce01b4049804922420294944928f09ee12142418ff3252a03fc7209531035e18243bb827510720bc407a8203040e47748c681b3032502a605280a9251d0526496858e815314042d49544802b4a449479003032a42a400a921b009244840dc928f03524a240259291029212c40548ff329de0eba0cac19509824a3a0cad28f002a486c0a49290802b4a44052801521524a3c27984c10329017e2a48f12802b06a49488179002a115c3ea94ee802b012494881a9224200548ee81b702f23fcc944804b075e12c40cf4015811a4a44024912102c646340898015252607cc947859f05e2074c9458f050a6e52f407c805e83a7400c94841d1880e14dc3d388331bb106a6947929109e611e40d441cb88f24a3a0e4c5b10a2d0496024912103f207fc092921a836b426403f41a989760524407921a833f0294947929109e606562dd851683070124890918d03ca03740c184b1143a04f43c1859b10463f345e3882d2515060e8c680dd03ca0124890820b02d64a24259813d2522166c242811e82d746340248a2d03064a2c10e89be823f02946c88bfd13b503760f28049224201a40dc80fb014a3e2406e879f28464e5c2cd94a10f8a287425884b3251211f45fe8323252502a625884910976130408f928921521e1c3c494a1011a03eca1187c701524774421816a815301248908115151606547579533015105ae0b582030abe2bfa0b7cf89231905ae945806d0092448405292931e0a07a408b950b19ea0bc48c681ff0fe5052627980a502923fcc2428514829313cc0249121014a03fc0a4877d0f8e05ac0d881b9215202f401184a882d713cc05285170b3616a410d81e92525052607f8049224200fc27980a500fe115c28a411f8092448425884c1143a42a208dc4d70845045e29b80a781524a4202fc1791fe50126948811f022e046c05380492512017c1f88c4f1d8615cc33f8e668093047c0b98ff3023642a401e80f9011a019c2cd928f0b7616a490d929303d2052494684e907d212cc0b591dd033e3014024883d029e1dec3c5816f0f2d01269468049093215240d4820107964a1a0cfc0f9007a12cc0f480670f8a1f0c3e0877b294251240b7cc37062a30ba0b5c1b51111052608b80a70fa9046e052811f009205cc7f98ea51d4e44a420086830236498c020928f0b7616a4260814924364a4c94682dd01fe07a42748093250a0bcc5b2411b823e0294024840122521a0c7528ea705c205249474117a51e029c945811f009205cc2dd85a924364a4c08b928902ba150c8c68537056a311208bc11f0b76486c2d4929302e63fcc07f928b08b6010c03f82330eed029e2a0811e80934a3c0539289009242a40e8921b039247740f181d3023e06c42cd80a51d4a3a9c0cf8ff3008603fc10d87c50ef601fc22b94ef252213d428a84d30291029e02490a903a2486c0e491dd03c606c408f928f145a029c9f78ff2814f166c07f821b0f8a1f1c3bd8301180e133c7528ea705b20b8c9428f0517d9012694780a723ba072c08d921b033e3fcc07c80492512047c0d8859b014a3a94753929108f216a40a49293099a07a4516842304364a2c2f085f30bf21f1428a9295221e0a5c43d84f90c121972053c11b2436067c7f9803d01f20124944809d023e15d40d8859b014a062c54581db0f8a1f0c39a877b2846528451380a708ae12c49478117195e170a08bc11f0b523b0c949815d07e246349458117080d046e08f826b251d012602480f901f605ac7f94049823e4a4408d918d02e6012420281b10b3602947f9928f0b76486c3a687c50f861deca508a272a62029ca779295096213d45aa411f823e115c947830b251205bc1a881b105ae12c426090a900920e4c1d7ca2701f2380216bd28f05ae05ba1a8c16f251e02941a884c108010d461a88393833e3fca1a8c11f21524a3c0b784f306a2047c22b928f02de13cc05285170962282c1658c6c86a3115c8548a270ef2528405292630a2e12c4023416f82364a3c08f816f09064a420b7d18d251a4a441859289251e047c0b9846f1fe64a2c273816f0ce235f20b7d28f023e11bc94580690a6e05bc949419389ee010c94581af00d2029407f81e51bda54c472087770c12035c41c843905e24a1c07a83af0406064c8ee416fa51e047c237928b09ce0c2c94481731fe6010c94a809308ae0d443bb88291452182421c928702de24fc90d43519fe619c4041430ba51e047c23c9290823f4a4408f816f2435047e18580a5252205cc7f980ff023e) (ReplayFast.packedGroup 6 0x31949e6854518aa2bec1b980bf17b6074437584ab18ca3154639843b150204e46fe913522724fcc1fc85831306221463441d398ca4f342a28c5515f60dcc05f8bdb03a231cc21d87570bd225545408139226a36dc6dc8e1e83a31d5c12a94e918e218f420a40a381462aaa0e5cdb503933cbc22d8f1a800303e4a0b8000836f4944924845b1fc106d634588b28367099c5a741a99cb622ca0d2c3a1138d067e2eb959f02de094a0c9c1391715060e205811882df340c2fe416b867222fa0aaca7b0c010506802829f24d504fe2ec8600824b49e414f9022823f1824306411781a20d7c10a8980822b0aec28340c98d16055202bc1db00ae042406440ff8ac21fa207dc6ed134d03de1cf82bb077a0e6206ec1391569035e2bb83a9017205042cc40c78532408a05fcc15166a02f41948c8e817b02fc68e86e9017a539c466863d146e347a05fc7d9166902f68878d22817726041948325148e4f5456740a995ca09945b540a7a21e291a052ce93157901fe3e78e4e80fb2c4c5f787d91961012688d829f1f2100c63478b5e802b4a44018801508de4a3a018d28f009200c490d80a52aaa4a42024c01509ea4a3a00ac031243600540b19290802b01f400a4035872233ba00ad18d25160054946804922423fcc01f80a7006a01fc1e74035814e01248908ff3006a46340898015251a4a2c1f584e70062486c0498457251e117494892950c2a4a5c054929303e6101c3cf87a7294620cc24d84470d320404a5e40a98062209490d40a781523fcc01a918d251600c490d853725264a440538457104a4a3a053d28f251600c490d8015251a4da40538549099e2f1c85480f7107902a60249121231a044c00a928d2516139c018921b251253bc0e8929303fa4a442d6862b251d029e018921b0b5a02941674035809244848c68113002a4a3494584e70062486c05284b1251e00d4944807d29de074494984f7039102668878b5c80ff20bc41993970f02031c67a407d80620a0c90d4035a51e12c4018921b252211e470e4031a51e02a40f48015251a012489080d72512012c0189291006a115c242846f1fe64a2c07f807f0ef62b1a01ad2910062035c94480a903d200549468049224201f401a90a901f612cc50e81170f0e1e0c2bd9423034a3e2403381b7231900d6948803101ae02a40f48015251a012489080352516064c56380992846029a01ac0bd006a4a4204cc0310092448406b9289009602a40f48015251a064c56394770ef6026203ec0bd00fa4a440188015251a035c94483e90092448402580a909d207a405d90a9006a4a2c0c98ac7017e51dc3bd94a30932102c04cc07f079e02647f94035802a02947528ea7006902ee1f484b3143a2ecc24c40359b3a0fec011803509ea0324a1784d105821cd40e681ad103a02ea064c4d3040a3d3205fc031002a4a3405484e903d2024c03681932a1502f603e9291002a4a3406b928907d202a4024912123ba15341d587ad0f66508c0a784dd096212cc20590a9087a3fcc0b3844f017e46342df811f2a6501f6024912101ae4a2402580a9002a4a3405e91dd022a06cc2a6807d027d02f608180c9252202f48c6816701b9045e259813c81bb4a442da859b0062012489080d72512012c00a928d015213a40f4857901263fcc0338b1928fa06c43bd8f9b00fe158ca7785251b3902f694880c90b6a16e42cd80310092448406b92890096005494680a909d207a404980a51d4a044c3cc8195297a06c485485372516367401a802307f606b405e8937017503269488031002a4a3406b928907d20124890804b015213a40f48093014a144428c84b109ea4a2c036819328fa508c4138413014f53bc0b3811702dd01f645d83aa8063029403e80311fe60a0404c8f652515026608b80a880630324024912101ae4a2402580a90062115c03f877701ba4a2c12b8099231900c603b80d725123a94753803108be53bc94a84f508a6187431092970d520c1417f81ee8063035c03b82f100924a24054820b014a049494584f51b3a00c407a80a702fd049606482f1002a4a342748e410c0a38f412140a7802a4a340ff8639024901f606480492242035c944804b002a4a3403e918d014e3fcc0b58183251653bc0da418385e2029427a8d9d08a60464018845f1c0a4a54943861d060a4a5a0b5c0492242035c944804b002a4a3405484e908ae01fc3bb88291bb24a2c06ec46f2521029e03e80a68133029417b82f305f24a1c942929701321b1203ec015251a035c9448049224202a47c4807d1fe603748548959009244840898015251a13a422b847303a24a2a03ed3970efa508c3e280c90092448406b9289009602a40f480a500ee01fc03e94ef08ae13d428c859b0636087a06bc0a903d20124890819f01ae46340b58f8928464e5c3e2877d0306032410c93ef1fe60c6c03e41838152035c8c6816b009244840898015251a13a4049876282d714dc15940d782d6115c0cf8015251a02a427481e901263a949f78ff300ce03fc06b91dd03fe060c94a9291145a06a4945854907d63e6c5be81cb16322b1c2cd857b28ee111c302866d0e1e28fc28841cb812e029417880f509f24a5c18282ff055a4a1a0d4ca2d25164fbc06b91dd03520054946816b27de3fcc07f806708ae067c05484e903d2024c58c950b0b36528c5e384b10a21))))) (q (q (q (ReplayFast.packedGroup 6 0x48148f482df175635fc90586ab23e61c4490443bf8f4212f468943b7811e02444c68ba312c90e3e047809301220edc0d0838f138228ac0e88f19293e3cb21c7c1a101720e7c1c743bd811e279c51581f5142d0ede04783b71456285c3458b4d14110ede05c838f075f024c04684b70646211443088e287570e3c0d0839f811e024c0468091096e21144018323134a3cb44e6438f811e024c04889b313d63c645e9889f13ca20340d08f2d132106ae7e98fd927c1031606281ab067f150c9e6431b92da239a0d5c1ab063624120d5ca45131206ac19f8a391d6e227c40688fb077626b219fc2d5018a1d64047809301222e144938a2085ab257c522893b131202340488263067e1f9c16a433f812602444458f188357001406241839d3a27fa062c33f071e060c508838f067e060c1cf8093011e28844ff8e9d10c621d443587bf07920314066808d0df23e5c47b848b13123b240d5439f867e0e3c0c18a210af628420c1c18312ee28141b98757212a202c46e88fb29c226641d6839f07b5060e9e688210a8a0dcc3ab86eb011e024c04683ab10d61efc40683af11f60edc1de89f11d563b240c190d911fd0ef61b98757279a15141d5886b101a23ec1db839f10c621d40478de312f10ebe1d5886510ba21444ba896b12e2148c2bd90db27a20ebc4be43b78756219442e88511326265c4c785210af6436c9e8899f075f09544fb43ab811e024c74e934313e10e3e19f8a2f142e2824291808f0126155c0ff886b101a23ec13f81d0867f0e3c19f41838306278a1c7c27f0eae1bac1c7899312c6023c0468d731042373c479438f8eae1bac1c9838f03fd0e4e047809117450e3e3d489751b9e01b4478433f812602444c48a45067e26b447d8351947a202219fc31b020e2412191c093011a024477f84b6863726244ff808f011a35ca107c20f03fd0c5605c8d8d140d0c2ea8982ee860300e419f902685e71c947ff880106660d24580826316fd0bc6014802a85d337ec6fe874285c7093470b42e184ce169216ec0df2a2d0b3e13382631741084e2fa866a8153084c0548c228427099c10942c1899a144215fc8bd11a5074e0e98ab68427098c5da420fa9da0742101c6511101056614f92708297015c19082be826b248480d409f94f20742036c57f16ee04d425888b30d2a1a4c2cd86f90afe0b040ac858f18f2152404f8213041e01b42cb8203040e394c0a58e2c80db13f42808f331e42024c03683eb077d027e2cd81590b1e152409a84b118f21acc45986950d261be42bf82c10b4239cc43a887710e60c9c3db884710ba4d2427e85011d761d447998f21076e01b41f5849f107a053ca118797013e29f429e4159826a12c445986950d261a3c2cd86f90afe0b047a5851108ae056473d85a1178a21d427a84f310c63cac79e85b707d6513c51441598b36144422b8213041e0b3c27a84f31e563cf41f5809302b10b3e28884570a2e04340848daf1bc2019c513877b19c50b063458b7b058231e42a58f5285833d9c54d8f4a826b0b3c16e8135059e1dc42c383ed1a3104d617086e50afe1be45bd868b026a0b041f68d2e85830b843728725100215fc37c8b7b0d1652741d882c1116e0fb46488ee10fb22b6453c42e1859e0b74693851f136222da16ec57f0df21a2c3b88b7a85b31f6402b42cf858204d42bf8b93036a167443a93d7059e19fc45b8ed514f209844c38d2a859f4f5c45b8ed51a5d0b061678e5f05810b5e2a293cc859f15fc2ce887527ae2e7c6758c0885830b3c0d882c1036a321a160c8cd05810b3e09a83ed19e10b06160857f1726167443a93d718163b5467642c197262a5a15ac68b1ab506f64fc88d4813f027c10981bc85670dbc0cb42ad84c6428a14bc6e921461c94130880d1a720b9a0dbcf25036d0526282814885071cc417742758d9209d2140c3f5085109ae367826a840308041c742758dae18a2135c6c70fdd09966e989ce84af120476e4253869632aa0f7c2990fe102c6030890e80af094c58e811915be015c57a86e904ae090c63586f901622c0c1d8949c81631d5c1d383731d05015e12b82430e460e8c058857502462654525822d09ee015a058c24304fe07bc12b8adf0dd2046437c8c6b04ca2c541358b1b00ca086c0c780b11645099656f811918d61be4374825704ca2c6c135c073075a5272132c24306e2046463585490b1e12c428892f884af293c58b8119149a2b7a129cfa10487443c5924235990a08ce1928b9c843b1ba43b68b8b277610147bb834884371bc46708cbf1f4204641f68cd880af015c0d0819b1d1d07fe45b821b186607fc10e821f8ee6456210ec21b1d6630ca10dc21d0436233461c86e3229d086e10d821d074a30d4344821f18721d5c1b780130dee3bcc44988e8843f30d41748ae8843b2b4c5f4421b96de0c845744219935e02fa102d07b017d07fe32a8ae883fb1ba446541f98aba43d20f7c4a71605074688781d083c744dc38a915683a331dc0f18c4d03a24f320f1c32915f5074e09c80be83a331941b9854518aa07440e98c7310a6224411a8c7483a702fc28f852d0262074a0e8cbdb18aa02fc0e88afa83a731949e6854518aa2bec1b980bf17b60744639843b0df6074c1e081e30af224d46dc862b1f3244d4202840b081e04e45fc8c5b18e22a046ea808883c7074c1e086ff0eae) (q (ReplayFast.packedGroup 6 0x2274425889f101a000c18d80c5011e02440a689bd1e5a3aec4cc89e5074237120a6c0cd113a21a4445808f0126155c35988c4819b003c0498091019a3c64078c08f0126286c2ac8a0c819b218443780cd13f502ae0018093012202ac43388951e32240a055c00f0006240404780930ab223fa045c0030156240c001800f01162402055c00f011e024c0558ead0f6a1efc4308ef1109a25da055c00f018a023c049808d12ca26f4778886b0f7e00a2045c09317a500d6372872480533b244db400f801e000c0498091005200d44818351011500d60478093012200d475687bb0f6a22544018f191e5a269201ac0c5076d00a600780350051022e00180c5011e02444798f2d11e900d604980911e32227c4068035018a0eba01ac09301223c6444f880d001a023c7968fa103a100a6062800f0006023c0468091120626944e68f2d10161ef40df88b6801f0034001831b0742003c01a8029011628ac2b688211f89022e04980911e3222744258ebb001a3e844f3402981160c8c01488f88117240c41889ea8053024c0488ead0f761efc44a8028806b003c06289cd064626ca007c0c50126024400789cd1e3222542168964801f00342b7800306360e843418fc5001e1b6c292808b145628342bf86f90069022e04980911e32222c1aa8dad118a0eb437387c91c4a27d2007c3a1001e1ad4357800d0ade000c18d86831f8a024c0488f1f0115003e0078579001a15bc001831b07421a0c7e28003006b024c04880f10f623c62007c00d0ade000c18d83a10d063f142b18565034600d4055800f01e3240c51582151d5a1efc43e85a0815715bc001831b074200343418fc501221abc35a808b0d16522a045c003120628ac7818eac806b15bc001831b074200343418fc5012600d43a48355120628ac10a881f1d5900d62b785650346158c006800306360e843418fc5001e28ac2bf8a0c801f128c2b783a10d06022c04980911e32390c345888b075a1f2405b800f083a02ac68582bb05d5003e006800306360e843418fc5016e0314046800f09c610843b888c4801f08dc45583cb213900365228093012222c437489888007000c16a8003011e0234048800f006a0684522800d210606645d5868b211d0036001800f006a00340d88d65011602cc056806f0b161634067c0f50576442a01ac003144200d4433889510de2912007c003001e26b2066c6e7118900d6001808f0126060a006c003131228bc0068a210dd24d6c04787f914210036001809301222914006881b112e3c62006c003001e26b403983ad001a257c06289d1131224a4098814300de15e44a9400f80060e4c4c4400d8006023c0488989001a26b4736826312750036165802a800703147d08003001a00aa001c3b70006003c1b8808f012602448f892bb1f9e0ec4969400f801a003c4a24003800615e400683b7064a00d2007c31f1229000e0488003001e0dc495e4035811e02444a3894517c61be44a6400f801a003c4a8857f1299003e00781d10afe265a007c00f011e02441c18809112a203401a8325139900d60498091005319f43588724801f00341df857f0051000e001800d0dd6536c0d585610dfe2382001c00d006a20440068035102e023c04682c5058e03cc01b825d164e27dc27d80cd001e033c078860f00064202007cd75011e47e4007857f077d03c640b808f019e183c8f040cf9aea023c3a591f6819b48348f2860f240500d6047809114061e848f4402993820c944a8400f811e024c04889c103a228ac796949f0cf50036078838f029a06640468093012242fc014800d21ae3034402400d81260534046838f001a43ac01a83c0801b0e3c0468093029a00a40cc89b921ae03c41cf8b7d20f200d487483bf0a6e437c006808d012602443a290be801b0234049800f001a033406786050c5e42bc14587d3272e5312078c39f00520e3c0a681990126023404890bf01e603c4124414d806a00a41cf838f029a066c501808d012226e485d94f5012202345018b7d20ea430c9b98d6d0a6e0efa0cdc38f140602340488dcb073e1bac0cd820129ea1bfc740419b811a0e3c04890c5006a430c3a590ba829b00a41cf8fa5029a3b5c0d58035071e023c046908d211e1d2c843414d80520e7c7e94035873e163a014c38f07560ea42bb802912220774047808d02da4212014c3ab0dd628fc1c7808d012200a41c890b90e264302014c029033a0e3c1cf83ab006a01942bb814d0336037c2de85990fae09dc2e38314833706741c7839f07560ea43758a3f029a066c5658e450505066e01a84bb09e6177c23f805d1f662b748814035829a022c049808d0122444485f8199057a0aec0cd80351dbe2b0486b90eb26de0f063a590e887570e3c049808d07560dc486543ab873e0f8425683ff22050e7e1c783a90116023c04680910ae20e7c0d0850f0332076c84182bd05760eac4a0874f028612949c943ab8ae20ea40d081db09421d3a1cfc39f00ca1dc4450808f012226945d188b6873f15c41c783a9011e023404883b70756420c6f89087073e0f3a1d5c3b70756023c04881d1017e3cb43738d82877f26ec1d88996877b21a437288ca875f263447d8964871f0e3c05c83af142e0ef42c18a08875f024c1d789e517a627aa1c7c38f017215c41df83c0879f0ec44c843c187521bac04780930122) (ReplayFast.packedGroup 6 0x21a08cc60b1101032e3768118810f0714043847108de3d72043c1c508ae086c39c873b0e5e1cdc1198087091e05d40c280cb02d238e2065c13b02f639fa043c1c508ae1bb437584830cd2056c0a386050dda09cca47821b0e761cdc0b6818101960934495830706ee3c9c0438f5a8197051c0c0810f0d8e1b0c365863b09f2032a0b6c6ed0f3609cca4787390d8e1b0c365873b0e5e1cdc7f78e710b5e05b431d830b049e53d427c81090a2e4dfc0f7c6f506d5056e37586ed043619a4302827305961e6ca4787390d8e1b0c39d872f0e6e08d47f78e710b5e056c0b6863b1c320c2c12794f51c2613e40f781090a2e4dfc1e586f51c4108d637586ed043619a430281c508ae08d47018de900860d4c10e8df4846b1bac376821b0cd218140e2848308ae38cc01fc03f06a6087475c4233838a36d42418daa838b001485981c50dda13d446a939a8437086c76d823180c21bb439d873704e6235472a842b099e0c2a10dc2610dda1bac1398d9304363bbc33784831dd1087614c82f50a720a7210dc2cb0dda1bac1528e4b26fa1de4a50910f16ba2cec208839d165e205452e80b91b99085e7ae817d1ddd07263378f4e837301dc0dc81c88397010c0208e90838b072c0dcc1b90c9e367a0dcc45908ba366a0d2c6ed0dd60a9a0a5c7390e761cbc39b8db51cfe379477788c102ea06e40c241498c6e1912052c6ed0dd6029208ec68b18fd0466375864480df0ec4624405782e605e44ac8a32800b00147d0805704361bcc02b806f02322fca037c2d90435015e0a58005023a1bfc03785a7130e197c02b8371011e246c4ec891900224c14152901e823b00141b88005034a01bc0a585a7130e197c2eb825500c21ccc477811d22a6550c9d58f1d12263c3c0a482648297052c66d8cc102330fb408c41a5834a086c16c8230834b069410d800504fe015c3ec81ff04662f5a0d2c21b00ae01bc00286eb0fb229c410b87571b9d052e75f814b0dee06940e283a5000a1d5c449836f11d107160a581a5074a00143ab86f70c0a22dc3748585043906960d281c51905069602b814b04621ba444988d7118a222c0d2888d0c92226c19482932146311a119c06d023108761b782be81571c8c055802a829708741e4814a843b087402b8321000a4f342a1811917262e5a10ec21d170108c65ef81c58652015a037c057038a01bc10bc32917bd071639e873f0e520b6410d806f0e62245c0a5406f80ae01bc340886d04361cfc002836f0dfe1cc40e28217063e337210bc00529ce18f413f8217185607fc0da8118842f0b845eb41c586ea0012037c00506de1cfc398805700de09542c280131de60c8415f86f7173101be02b800529ce18f41b7873f0e62086c0e2811907b60eb437c903106422e6a002d10f17fe0cbc1218a93000a08c41d4868100de315c730829680df1ba410b8cbb19ce01bc66b8379023101be1218a93046200145c2875b04862a4c11881a119ce1ba408c8bd10af201bc0a185be842f090c5498005042e019411a4217800a08d410d86e904862a4c0028c85115a225410b8c570c5a0eb419c8ce71bee09f210bc2431526001464283b1042e08ca1c1c89911b2413c298424384860cbe197821a8487090c1c18b9d0d023f7c202819319890e0e00283251909090e130839d198900160028231973a08761908056800b001410d832f17fd0016002824319be0e0c62b872315262ffc07d82d50ada087421685cb0bae22541188ce71b7619da1c1cbff000a2a4c3748cc50ff63b52121cce717fe1ba444988d71d460462002c0050486315c1c1821b19ce00ac1c782a701910e3e00284950707339c1218c57000a00ac032824318ae041c0028cdf19763b1c66b424397fe015c67382418d1600a2002cbff0482315c3ac8ce704862e741c18b8505aa36ec00283ad06a90e0e02b833304360a9c3fe42438642090a193c4fd064d0cbe3ec824281fb03f4169832e812b15cc00e850b012907de692871d03ed027e1af809e86af277c1ab43518e56304a01cc5d91b1e1a045f580391342180a1a0c17d110d027e04f81fe8647256477b421f843e32641948b42843f0c6c492821e863f1f2c1c3421f9a1a350410f8f6c8637443c440431585d6443c64942eb9f4202fc64881b5191509b67ff86bf0fc5097e136825e85ab15cc00480fa80170ce44b387c9006e002a10eccc517fe04e47b6821d0ee618f48ac8ce6858b1bb46e040038006366215dc0031af10a2e00183b88507000c21f425d80062b22124c0030b110806001883e83af000c28d41bf80061d8a0d5c0030eb9068e00187968337000ca854019800600620ccc0030ec9060e96e85f724e500a63748028829b19a416b866a8247189c2068c0081e310141e240d784aa1cc44c340cda12e428a062c34116162e1a055c3a30245024e0f481b903ae0114192867481232d9c578408f8dfe33ca046c4f71ad1022e3458ac28053428c15094a6801f0aac35f89b0801b04c406b4003a21e003400780c5001a000c3dc885112ca26dc72e89ba801b003419283291219000e00180c511ea0034476831f11d5003e00180c5011e023447a802912c90036045800d0156003c05f8a17011e024c0468e9d10d61efc76481fe801b003c04780930122033444e886901e20034493800f012602446d68a18801b003c0068755019a))) (q (ReplayFast.packedGroup 6 0x402980411caa093c39b81770e761bb413981710e72076418581050f36523c36586c90ac654ec07a831102210266000808100221b0c363902b0c6d0206020800102fa020404280011eba02562438f468103443c02080010dd618f404a8e9b011a0a841a6817706da02045894095810a00042398f46811b3ae47ae86c70d861bac7938637023101d603a8000810b000439d8737011a2c44042408da13e0002042c001008205f474d910f0dda1bac2f340819e020f2c73b407582fa381c0b8800080833b940008041090a3ba2020c6ed0dd6255a01fc6eb0dda0ada000c6eb012a01d4046860501020004376873b0e6e0104139892b047200fc0808eb5050e50fc3bb808508ae13140e4407580ea02560408001007e0a6475a407580825434000824f1caa018401d808d0102369c39b873909c618143768eb51e2212fc22b821c808300046d3808100023ad404686eb010201d404a80410c0a1bb4849943f0eee0a742628098812b000474b407580ea362414c8e8480eb0a7c03a408d80021bb4375808c8103000437686eb0102023633480838c8a3d3a040c0011b4e020405d8099011a000404180948133000437686eb08ae0722041c0990dd61bb405383c904e618147aa8f231d2e0be414f804101061ddc3bf88290fea28a407e8f351392376a04ac6eb0dda02ec040860500023d3c30f866f08ae025479140bb810200043128f4e811b00046d380011e460204000808d0133187c7a7408d8c0a000437686c70d861bac318866f08ae023404ac1011eaa3c4417c828b1dca0d341a98efd03e238ba046c73b0e6e023417789c91d2e3cd402087670105020631e8605000200fc3558f550c5e3c8c22e8005091a0204046c0611425020615281010dda1cec37587371d2e01047358f351392376c17782d30cb2179a01fcda7000300fc0008daa802f18fc1014001800200fc74d801701023c542f182a50dda1bac04c4081807e289479c808d007e36ac0008e9b0082119c793801715de1814040408d834a005a01fc0170dda1bac153846f007e02341878ede811b11bc00b863d010f1bb436386c30dd618c432240818196005a01fc0170c7a1bb436386c30dd6052200bc08708ae02042418db5000211e401f8e9f01061ddc414829f020211bc7978017011a16a421c85911ed60c0c75e830d06ee0824084814b05a63792046c46f09063cbc23c8f1b07ce115c7b184ed088214dc71c81691ddd020604380010dda1bac7ae8e9b08e202043344083853e020a043c6ed0dd60254002801700021ce437686eb0e6e021c033866f1d3e0a7c080808d03723c6c25f85eb03820074074860509ea1ddc3bc943f2942424c0238ebd1bca0c3431781091ad63dac07a8f4105f2078474a408d853e1bb421184cf09620b246f240878dda1bac3378db4802f021c00b8db5090642ca00bc087002e181436386c301aa02ec22b846f08f2120c31b8f2f21623c6c18783e7053e040471187770efe20a43fa8443145213b47a08f6301360ddc0468e7e8177035404390b31dde3c1c17b86ed0e761cbc375817b07be39fc05d83cb05961bba06ac08700021bb43758acd1d3d021e0008e9b01b2021c00b808188ae18147ae8dab1e4e11ec020829f02023c5404083e70eee20a4a1f844309de3d7c30f8eb90476035206cc6ed0dd602563378f5c810f3d7437686eb08e219ba00bc0170dda1bac00986691e0e3dac3a58f62802f000439c86ed0d961cec37587370d9213dc00b80d901c6039473e8ce91a6a165404a9475221e09e200bc4f70af2000400b803f010e3c6c6da8e9f1e0e040414f82f70276043c41285b10a2e115c25880810eee1de43bd8829104652840238de50f423d047ae846f1e5e2b1c24e8a29178e07c40f686fb091504ee0438db500023a7c14f81011e0e005c01f873b0e5e1bac73f83df0276056c3bf87f508aa0b2c053415b8102115c6dc408d9e0e0f2c17b86cb0e761a8422a80fd1da60b2c6f28307102e042404683968277079c17b829f02023cbc0dc808103ae1dfc27784e70fea3dac7a086a10d3e3b4a043c6ed0dd619a201fc1cb1b3601346c440178dda1bac2c9801708f6199a00bc0011b6a3a7c7838f2f02020a7c0208017104a0ddc2d884571396020425884cf0ef23794a508046802f36d4020829f05ee1ce4376873b0e5e1cdc73f81e7007e139c7a089c907e612ec6f2952b002e061201fcdb502020972000c231027600041d6815b010e18f40e2845704361bb436386c30dd6191431b846f0dd61bb432286050d861b2c1b5803f1b5504ee0ad8131010e18f40e2821b0e721bb439d86eb0e6e0934509827305c64df44958307221e340409c80a513de24bc0bd84f5091d00060ad8131010e071422b821b0dda1bac09d834d142609cc1718d9700760b2c6e882a50002024688780908277056c04381c504361bb4375813b02da19140b484570c0a00fa0b6c34f1b2d04ee36186cb06d6056c0988087035e18f40e286c70d8604ec31b863308de21620adc0870dda1bac322821b038a021c0ad846f1b56086c0e28457010e056c237816d02ea181437682a517c21ddca1f81811c363b3a0c0d4911d7105d63028d7b1c0637d4021821c82db1bb43178fef0d5638320adc63d0dda1b1c36186eb091e18dc0ba817b069a443c1b68def1bfe0f2c03e413b8196) (q (ReplayFast.packedGroup 6 0x406000846a81fb000412240f180022caa072c0010241038e000902e81b3000440e40d580024e72066c00107f9032e0008d8a818b00041fb40bd80021d0a05dc0010dc1026673384f51959021e2b78034810b13c415d40518a6e4ba2020cbf9000900d602080510456010401a805106de020e3ab894a80a3021401a8fa1193e01446518b93192901460428051000a00d40418ca10cbe2c2432d8fa106e2023c64f891b171e4c12041c085006a020c7d08c9e810701440028035010a325432582ea80a300d40418eed010a32540288c9f116602143458ca480a300d40288083806a026429f93cd010a32540438b09006a14fc9e6808517ce0c4c65185cd0df2010413386430d1e1a8c19087dd0c222e1c43f88830a660ea436080828133021c042803505ae0dc464a8c9f119e2c242bf86a31945021e042803505ae3282042c085010e00d404c863d0ca602be1e98004813300d404380410fb20c943e7826116662b442f2847f000a2ca41e986630131029632380048133288c5a54087806a3e84043409587620a5a043c325012a0264043800500820194288803506e2010403286e9006a029431e865f225e004c6a8868f25f9029697d865b16662ca44a78b3c8133026400087270e6200d41b88bbb0dfe163c5d8819117264bfc5df870f033d026601a8371177609545d88b93177d02566a386e9118a4d246a68ea31a65021e7658034810732846528c4b0d160ce41c14035a21e00d203ad4a1033500d661880751a9e06cc618808319f601d46a7803510020d0c35e89070822346a03ac00100ea01040438d550d021c8c04a89d71a9602648ac88a326923a8c69b409980022d3c03a8041010e355434586810e4602544eb8d4b0c92196c440800529ca34dc0788d1a812b329c1948b4e810f31bc6aa8b4f048230c2041c001010e353c33f804100ca2f0c04187230056275c1a3408398de01040438d4f00ca020a043c0af0082021c5e185ab186102361d182231f71021e0648d5481072f0c0668c308083443c0208ab3010e346c42f89b080833e840204071881e0012028c66500e1010604a8083008201446258a8900da3252041c09500a2023453a808317b102360288095011a1ba410a806f06522be204ac1ff00a207441998aad055602fa028c05100822a24046c32914a90146020910f00a2021c374808d194e2e1c04a83ad194a1ba4020868b11a61be464a40958672010413e80a5194a0aa4650868b171102368878051067202346a58bbb0dfe0264a9f8f9b012902660468087075a352450a86e90d16224c624835511a6235c108820d063a1be43a984e90491023604386e9221e014419c8215011a026481f83ad076a0ecca9f827d03160aa40528a1f1aaa1a2c449948b0376235c35a85d30baa04dc099832d0b020802052c001067209f415e953f1f361a044b383a10e461bfc0b5836504a6261c8a385a7025a1f6a04cc041018902360468bbd0fb22b42046c2150dd20ce4046818f1892222c1d6953f04fa3e6c15485311aaa1bfc04ac37106c902361948b48810f01045f3808586522b9a028c04121c601041a383250082003c17540418082443c028404184fe3e840208a7517b207fc041c06d183d01063748fa105ae0014a73863d04fe020c0208085155a07440ab8d30810b0b5c0028fa104fe539c31e86e901060104897808510ea4f5c0438eb1011a2ac44668aae811b213c9eb81391daa4f4c631408786ae15fc76a8c62810b3e84a8a859c8083010405e40839126179410c887515721672028cc3100a231bc1998ab30556346a028c075077635546188ab3067209f4154868b00a22dca03acb4f06422f0a028c1391a3501061b98d151a0e2fdc5c98d16807f032406d40018dda1bac028866f00a200fc02080010dda1b1c36186eb091211dc334863b06a63ba2028c04100ea014400084851e9e01040008475010d01d601f800102ce1bb43758084807f1bb4375803f00ea020c042c2a71eb9020e8598075807e000404a803f008201467af86ab1eb900fe01f804100021bb4375805100ea42c40418081821a16a470a4075800212248594051807e000436186cb08ea36e40be817300a20a541b34051807e010400086c30c6a00444ac808c807f00fc020872f0102000439c817d02ee01d47af8e331eb639dc2e1811305f213c441681bf0a6e3c9a01fc04100a2020400086ed0dd600fc242847301323d7201fc03f00a30004040810d090e1f4400087390dda1cec39b895901120bbc028808d02fa05dc03a8e9b1bbe021473b408d8e6e1cec17780010e721bb43978ee91d160ba46e681791cca02160ef90ac8103000437686eb010a3d1c040808d0082000437686eb08ea3cbc04cd0b10c890216020842f010a42c404c8f5f1c663d6c7ae85370c0e087a04cc00102fa3b92046c0010e721cbc375854702f21712042c0010dda1bac7a38081891219ba020c001008202140be80950102085c000408180020104040808502fa0044887863d013211cc04640998c7a000402080810dda09cc0b881770022021488786c70d861bac3228d0126fa18dc281846d017602649c080a5027201d205dc0cb0e6e1bb4040800104e61cec0298e5506161ce426c80bb089d032e00080410e6e1cec04086ed04e6014c72a830b02ca0414a4780110d861b2c0f740bb8102) (ReplayFast.packedGroup 6 0x2374000868b0a624e9c3a940b989263bc446f82a6811b15dc05c808d0342244407b822f01a603d411d83748137026c000806507461a2c07d868102de124c374876d118a4eec445867726a61af4154834304c20b9a04dc251004a0e8c39181a1033e026c48b875b046208cc2d981db015a033a0e5c2590652072a184c34725e5026e0cf81a107460dd40dd803501361b6c1ff8308844b2da40b886790ba20c6c33d84910b960e8c0d0819f06ee097c36f821103da34d411283098d020c045f584490c0108961d181a10dbe4e841cb83091a6a1b4401588b905b608cc11286a50b9209d21bbc375092219ea1bac1a1033e0b421b5c68f157d0bde0b882f70caa0da610e83ed030d05be145816f04c90d5e0c582d086a74b9418f92f086a33e4418f9134869f03ac19f8091069e0c84185434f874a19820d5c1ab0f05093e0be907a812302441274347a5f215348f9400588c200121a0c46500090cf62198004865f10dc002432d8862001218fc45b000901e603c800480f701ec002431d88ba001218cc45900090c4e22f8004860710ec00242f18cb60012176c5490a510ba62a4941085b315249f040358aca00d2168c5670069097e2b48034849315ac01a423b894200d211ac4a3006908ce2c580348463163401a41a1834200d2108c525006907b62938034833f15c401a40698526424a001c069000505be3738e7482530cf4094414b86da0f7207dc0fb00023e9c9be912e81f70b64340821104f203ec0a585d70002396c0f6825f0482067c01a84ff04de05bc1b4829d0c7a00146d9914a833f154414e414b81f60e84000814b063619248ac88a511460ce418c40fb833e1c840f0856d01f60ba20cfc241192e084413c803504863db4465889510d2067a111c3290295067e0008e5b0fee067c1bd93528423078416a82e883db175c38081b883c309040ff800121ce235c751829c83a7130c9d3934483930c840a341b79d4600020c6c653000905de0e981fe822b1d0426a8da105d902169188715249d01ce0db800480df07fc0e8835f2145000611a8001116e0c0c136400180de22dc000823b04220ec40e4406f800201bc01a81b1046a08ec1188073075a04542cd82230df21b9c624949d11a6040c18e81e90109045611a823307da088a037c23500de15240f6406f83c201bc1088339074208d437388b702ee218411185831ffa441c168406f846a1b9c000823b0762045412482f10aea2314392806f100620041058381116d045611a800104760ec40c68115116d0c368878aba82eb443c0ba4171a21e05c208ed10f0239022e887808a85e7443c17940a3a21e028a185d10f0d2d01f6887807c860f443c42d4303a21e3a2217bd10f1a01009e887802685e3443c6b242eba21e231a174d10f0cad0b86887911e85b3443c4c542c9a21e257215fd10f13a50aee8878d10856f443c63342a7a21e34ea14ed10f184d0a5e8878c508517443c6784287a21e2e9213cd10f181d09968878cf684b3443c6444253a21e33fa127d10f14b909368878a6e8493443c5614245a21e2fba121d10f17b909068878c1c8477443c65b4235a21e34ba119d10f1abd08c68878a428447443c6a2421da21e2d5a10dd10f175d08668878bca842f443c5c84211a21e31fa106d10f18b9080e8878b7e83f3443c63041f1a21e26a20f7d10f151907ae8878a8483bf443c58041cba21e2cba0ccd10f1771061e8878b4682d3443c56d414ba21e2bc20a3d10f1625041e8878aaa813b443c59d4029a21e2a82000d10f1a5e443c0148c7f00022b0c373876d27760662000c8b7221e00040758d5f1d3223f2014d10f2086062c1dd8339000200d40f083a506da061c6a28d0919861be43808365028e122a000c8b7221e072c0148107221e07841d28681029600a4390809d0bae22dc9c4904307761c040008169058a3a2413783691a12151c8af409da21e2d8c44088c70c921ab43b9842d116d00a68878029116e3a247d48c7e8053443c69786e718fe00a40f088b7001b1db446293bb10060032014d10f03c215c469786e718fe341411588b70eda4eec0ef809d097207ac202817102fa443c34088b729ca2d8c463802883bf07841d28fcb03bd072e0e5817083db443c3738d5f1d322dda06dd10f01b62a7c0b841e1a21e2f541908b6283af3a8407a41cb8fb22d8a0e4d10f18fe1ba41928c4902ee1c945ea820b100620041d482970e7a0e0209fc67f083204fa0e2c011068106ee342803483731c8c19c80ba8367190455341a586420ca45c6419f8d16124c9a686bb0ced066676a88b683231a0c26f8aa309b1063e2b18034830b06643f0417d881600120bacc611f5230720b8c175030a05c40be4185957a30fc0078d28830308ac488417582ea35620bec0eb196105eeab1803482ef1ba446241759ac606d469f417186522d7208ac1390c3503562bb80b9011a1c8c06a83a1072a0bc408a40d58d0615cc06a416d8c32188c05d40afa5c24b6c2a691ec8017002c64d8be50dd22c1c897863d0cb602ba006ca7929da0984006400ba21e3272000c001001505ae000835082d300040fc41658002223a094c0010251056e00089e882af000412c414b8002268a0a4c001208904ee0009394826f00045b641338002275a090c001147d0466000893682230004354402d800200b2082c0011c55)))) (q (q (ReplayFast.packedGroup 6 0xe4015800d03961a2c04a88c52692200c445807d076212bc46987f70ea6124435c857906ae348203ec0ad00b70ca40ef4039805602b400682bf062a085c12c82970dce3db4449884911ae0914851826100021a2c03e94a70d021a2c1d4863d1ff6180cacf8039080a2d6425a80aa80570c9418a86e70056002c37c80c080570c94122805b052d003664b802b014e003407d402b805602e4101802b064a0a5a05cc06502e200ac12187d903bd00ae05c802a81830004345802b01720e8c12c800b1eda154446988950342277411240ab8af206ea04fc52d10ae083a002d3ad03860012049ce2905a1001618180a5000901be0c688b480b70ab40a3402d8faa026426c401d80de108c341801d0dfa153c646809f1b4200b402d80930c761b741b182e4813f1bf438c86310e6a26841eb40939b46108c3418da101262a0c48f40939b463684016805b05c901be21187d5145a0fc40c8402d9f4210a41fa84230d061bfc2a785dd01c6242408a8c8d0e2e36842cc81ad1402095c31e877100de1bfc800802d069a0d2c06080c4805b0fd412f86830e0e00b42678308811f4bb48f7854d25cd00f601e93ef003500f621184cf09763e8426582c1191a10141b8863d135602c40cb803d1f4236fc3b8876d2776023c13f8e6f048e027c31582d10afa2dda047c08f170500f631e8fa106e21dc437f876d277600f413f8a7f011f22d417d403d8ee2033c04f81f7214e2b3a016cfa107e6137c37f8371032e031419c83f107ea177400d865f0ee2101431e802d0e1e02f4047820b104a185401e818f0c760e9416d81f712f60e1c102408f8bba0dc40bf835b200201be34394a6807b197c3b8820b046e11fc1c3806e805b0dc47d089c30312400427c8f9280370dc40cb8fa10dfe255439887330036408401e92ef063e031c971851109624404267808f015649dc0498ea90be2004c016811f0ce226d2016c02d115204a2055d0d101564082047c3710036408401e92ef018e0c7c9718fa10a22133c86884b1011e024c93b80ab853e0b4c71a4093837a4352047c6ff1e1e039caa8403d92aa1ccc39883711f42026497d401b86e2065c01e80c7203606bc4aa87330e620dc404794e70dfe0c4c96e92e908d20fc422887d50a06006c04984df00b6313c3829393123a030c2eb80bb025a3724a86839b19f9024e6eb8987084500f64aa87330e623e841b894e71b7e18ac0558099202e4bb401e84f90d564bc201ec51106264b6425d92e709d2133c86480f9007a12c47c9923103d20a9412e809323ea0c5c77d83148133026428840ab9f42255428884b106e236fc31587330e62023c18c831d202a407c26784bb1efa406405580f5043e03b429b8bc71f56053c0ae81630f163e4450e8fd081eb181c3059023002a0c3c71e40ed8b06087a055c511097640646df81970dfe03b436d86dd0bae063c0ad8c8d1e520b646f3847f015503b621786370c62039e1478ede818f4bec18e901a80ff0d44899403f85e206345ad401784fe01fc01f827f002d01fe1b6827f07764e241758013013651a41b0801502a2005c2d7827b2276057c0638090807f009c380938904c2009415e83bb20860ce41d08661044e0db41b281511bce00fc137817105ee01fa01fc64d0422059200bc33901f600043458017007e05c43458027214a1e3201fc6e90d02567c31e94a6802f00041d0801702e21a0437482e7055200fa00bc31b0ba21bdc073801701d9039e45288a3112e4d240e9402781f60094073802703dd039e00080970dd2224c46b88c511160ce41d082ab0d7a1ae40e940db85522dca06ac57905a1034e967831f25a1033e708825b058d03260f5813903f102560cf8c97118a2184067809501a6025464b80cf0e7a00ac0cf81f9062a0ec406440d3941e000204acc97118a200c39e802b0aee09e4106825921460ccc3a0873d06fe025416682868193527435b80c8819f15d4170819e81934d7400040b98e62009406d40b3a7e204fa056c0250136085c194816881370094158403f8636039c000402b80561c8c0998025014d00ae0158025800203ec01f809b075a00940d0818b12f100fe04d83ad004a068401f80eb00161fdc316826481370ce413e82a9013605c4000868b0f19025e18a832901390096aa4803f045a00fc2ba82b902620eb4012809b02e20ce41cd8001055214c45b888990df22144a5b82ba804b00fc2ba83a3004a51c2046c6f9030d009601f80eb004a15d41d180b3015a023411980970462075a04bc03f0aea03ac01280b3011a08cc05683c2811b06ec01a8211060100fe1d1803f012e1a0c090875b1cb2023204bc03f0342410c01f819f03420e8c3ad80d9012e0e641cb82df0dbe076c12f83270069025e01f819f03420e8c39183ad012e0af416f838d03b607740fd80c906ea097c2cb821103da02e2064c0010922441418d87010292459c25481bb0173050c9c940978342377201fc03f012e04840c0875a812f00fc04d817100021a2c04b855304a5025e000809b02e2173c3728ec704ca148c37c81b711ae225c4578331098500fe01f821d013605c432a80970192000204bc18b007e094c17081f5000100fe04d8171077a00fc0c580b9000100fe19c819d0316025c04d81710746033c090875b00020eec06a818d007d033e19c857d0516370c4338869112a) (q (ReplayFast.packedGroup 6 0x416b827f001e539c37f806d00be00d404193cd03c63b9c0ae805b04d61fb4162406f80121afc4fe8405226e016e00082d7006a020c9e68a8702e6016a036c00100be0cfc16b803501061d5c03683a504fe022c10f81770df215fc9e4806f075a306c0a5408b8002017c16b82f100da09fc1d280350eae01bc60d814b075a20ea037c3a5001e1a0401a8323026a27cc00a406d8002002413f806d02720c84037406d810601b41908a6280db000419f80bf06422e9c0368b7880df000419f8035010629ac5328b9314cd017e01a814d011500d60008a3100121ba401a805f00de00648538b3080df000401a8021067e2cfc3ba80be80bf00040048083006a2fdc52c8b3702721dd45a0403580022fdc51880830122003c02f806f013a00d4051927300022fdc00486e90eae09cc1d28e8281470d3c00480a181ba02fa04ec7d9001101be000805f14620244007800129d22fdc04192731cae078a02fc00114620244007826100be0004a748bf71462020c9e681e3150e05cc40381350082189400a405f80020024133809117ee020c1a7803500be04e405f806d18bd017e00080830012099c5fb834f006a1ba48538ab4806b06cc0044021869e020c49c8008801f00049e6800f0106002401085bb04161ba41c380bf167e293452b402180024f34007802102f2065c00093cd001e16ec0878083104a14642888dbf09ea13cc2e084cb010e0ba4014402180024f3400785bb021e020c01a8bf7104a1464288817901e613d4279867f004233f4093945d0a7619c405884e10052021a010c001279a16ec0bc81970a2219fc087851901e6058c5fb8bc905221bfc135896900420cec300816b01f900d600093cd001e16ec087820b00121ba413981790a3213d401e8097070e0d7a007c001067e0004288800f0582132c88084cf1b7e020c37f94e7006a0acc2e0827b00be17b475480bb1aea01bc09681a680bf09ec0418c8d0a9e069c4cd805e80df000431e808300121ba402f85f70bda07dc1628a33146e2fdc535405f8c7a10140418c8d0a9e28046e38a3303ee29a445a8a62806b4fbc007c0010a22020c3ab800f021a146407983e3074a359a007c001006a2fdc04180090eae156c13d8273075a017c04b835f01a22904054800f1661017e73c8cf9013100d601a84f51ec233e473c806e806b000437f800119f202746df851101061d5c38c866b0cfe13846c6849109e61a9c2ad80b3019e017c05086010db609ac71d862b00690286000827b075a020c3ab855b18da33f403f81a71ac201f41aa8a6c80fb01f4464409d9b7e144404184d109a61e84084806f26ea13d4714809b80520b4204bd27124de0c7c7f340838456020a04ac423097e4b72048c27f0001020e0418000811b25645db400980020b5c000833f03fe0dcc004809717ee0234048809502fa2e4c6054095800202340488097067e07fc1b98bf7012902460048c1102fa300a046c00106e6025c048833f001214445fb808d25f63b8c0c18893106a0a7c1a0409780020cfc1b980090846025c28892dc812300040488ae315ca0dcc5fb800515d9025e00481230585024657080098012024404b8c23013606a40ff409b867e000204bc8cd0001002600080970136002416a85c103fe021c0d48ec5043d026e00080911846026c61d40978002025c6088c1901372e4c19f81fe812f1b9c04b8aed15ca147c73187e3069e07fa04bc001012e0cfc1f681fe812f0c845b5409180020b5c00086e5067e07fc00c8090812b2e4c60c4091a14e3042047c3411e7620d2046c0a505e22bb2045d4e7000101f6345836a80df3e742884029805202ba02dc4510081013600086fd0cbe09544ec897280730c5410a8a508057000437e80cd05da04ea014cf31063e023a013c597031d009680e92df063e4baa00bc30325d1003607793ce8003000414e8241001a005c1a78774802f0784000c027002e0004064802a802f003400b80290dd23d0c012402980520c8404e4029800207f442a802906420242014c98504c64f4c0c340278dd20ccc013872510020d14000800d069e0c32013c0010666009c1f682ab020d009e014806d05750096000821b06164f4c0cc40018072009485186e900020a848974025801a009c075802503a20adc08e88b2807300340758369013900ae1368174804f003404d802700021ba409888c5100600ac374800d069e224c46b832104323a8c0cc402b801a0e9c0b481df070a30840c583ad04560db414481d8804f325c179401980e201ba006c097007200340158097004e088c37380010e4a203444988d700b61a2c3738725100204e41a488ad112a1efc03e83b1076607c41558193066e0cd45b986bd009a19dc1f4853500321ebc3f293f90d723b2452f8b7a80fb1b9c46986b90555016e00081eb01162a541d88d5302160d543a9818b010e124406a4027804e029a015c097005600e402d80390dce0004013889311ae01f49a286f9064a066203ec03900021a2c373876d10a24eec01583b30446009c258800d00fa062c046851f014635cc083408d864a0034164824d060e35cc4c2852f066e0cd45b980a127f210240c2407d875a00340138325060e036c87d403980560a5c01381c9042d00ae00686e70eda4eec01581ef1daa0912015c0011126235c1d88329011a4d12006c001192e) (ReplayFast.packedGroup 6 0x92c33990ca805f007c0128091018500a60428e3b05b215dc0c7401f80260094048800502ce05e44ac817304d6007c3918339071602741b3836519a64f9ca348c3d2a3a00cc01b82ed05ca07dc0bd8023010e00a4726802f0cfe016c05e838900ae03045244029821a136c02280ff2741008e012809100bd007e01281670122001400f83650db2022c055401f80260094048809f0166008c28c8025012225640b3826b1266007c17e866b0175008e0128091013e02cc2898002803f009404886010cfe017a009c02501220014009801f02ce0224008826b015a0d840dc809e803f0094048801f1ee6000a00fc0250122006c10980c90bde17dc02d8197000a01042888dbf05ba2a94315945d01e2007c011815d007e0ce454f809d00522fac093807c8053065c00281490422379c014403f81920094048801b0bee065c2f780411b7e0b74011815d00fe517400f8021000a03c471e8511154a12c4009806f18b2013c19d870503ce09c4201823500ca12443d08de7014a28cc757803f14a5008e00280ad015606e4037401f800a007c0124013804a0244002802300a60184228809505ba5174009801f82c602a2009c0c9004a0244030802308a2014c04a82dd28ba38f46df801b0ec212c410985ef00b6017403f826f032e016400f802100fa01bc009804f03ce029485380b0814b04f401e90d280fb009404882dd1c7a001454f809d10320bb404380bd1b1a029411e8a3300fa29b453381b514c90326012809111aa0014a4781c5018719ac00d40ad99a651743c24099a46248dc29b9174812b00940488040810b0c24124401380261b9c6c08ef2805b313c016406985ba14440bc895902e64fbc6ca83d080bf1444001401795ca2bac28f8016809f034c809400b9f56407c80b83cb0a6e002a01ec68f056900d60728144804b00d40278085015a025402f80690e621ccc39a80031b7e14444d580990c56009497f84cf007a3684177404f9dd6013c97f92f7126a0034803862b0412081c055408b81be03cc28c8002809f004c064821f019a15e4068804f1b7a22a4616404f8192087c0689469019a030c00882e51522013c067808a81a3033400a8ca9079a0a6c0299301019f369497b40cd8afe2d4a064c013019100f6058857f00790326347930281530d9c1b083390151007637386e9003900e633f866a8013002401c403d8012242a000c03d0001006e00d8000818f002408b40c380120692060c00914c102ee48f80008173035c00040b380123722058c00915e502be0048236815b0a8c00040ab92d20002054c0091339029e00486d2814b00244a140a3927a000204fc009181902768818000812b256c00040918a8a0002046c5430001022e38f8000810b1bf4000408380122c32039c009062901be00483c680db197c00040698cc6000202fc71b0001016e3878000801f003c54e4055801e2942028c3710001002e004800a808b1cfc878404380020dc4001401d801e29ca00bc07120f5001637f800080070004001854525ed000e001804525d1000e0008017002a001400180e109ca140434d92f92036006c63d92dd00860a0c97b81f303d20072022c0050006038434d901b04c210bc063831f0082060c6d04003802e0014028804d08a64ba400180410bee031a001d2f7002e0144026845325d20054035816702e625640bc91a1226e43341579233022601140f282f500aa000c196833d037d015697b8167234205e49198173226e2564866800500a608e4097400384020cbc0014051802e0054035800525ee368446a827325ba4e6c16592e900820f9c0b3817312b205e402991a1226e433491982770226012c51a8239035500768d081632465005e00280170002004400d865f0c4a368402040178002004400d945d01e6114c33585f700810016000800900a2001400e80d724e60a84149829f00aa4bec00a901b034a0a5400b40558002001400e80d724e60a4c14f8015203651a476e4051800a00fe004832900150016000801d01ae3b8c002821f014a3b445a240058002007406b803f0d024bdc2a18051017e2d4c181800525d210140aa4051801200fc5c98aed161e2ce411f851f14b601941278b2c807f000400492f70a862bcc4858b9315ae0c94587401d800249cc97b8543003a0d7c01f805115ca2d041348ace80a33b8c4f0857f25f100fe939801d007e0a7c80d403f8002002497b854302ce05cc4ac8179234244dc9198113022e023401f87a5012a02a402a81c70faa014497c4055a5ba433497988a7032a0b3c4b7403f86fa0f4402a8c8d0a9e1cfc38b9110803b49cc97b82cb003a433401f805b203500fe14f805e803b256480d80e9053e1ddc04a943f00da181401f801d00d2005200ec00125ee1c3c341861f0c4a010426a801c807f000497b8543007e4bea036c66b07de4bea00ec0d90039017e04a84b123e9016e0b3817302f246841959136806b35c40004021800201cc31e8715010a2eb418f922e801f003c0008009062a3e8405f82150dd20e1a007c009062a0ca4571400980020dbc000805b067e003c0048021017e147c13f809e8013003c02d803500122e4c59c40098002016c02f827f006a020c0048b9314b63b5457e405f90022134004400f8002016c16b80830012294c598813904fe003c57b94ed0ffe2154037852c80b7))) (q (ReplayFast.packedGroup 5 0x9404880090036065c1ad816d0c4a187c1ae815102a601ec033806d00b6002c288812b096200041a9804f03ce0c140d1819b029e528450e8029000e0b8c0ac400d8026009404880090036065c1ad816d0c4a187c1ae815300ce01b402d800b0b2e000c2888519096204240008353009e00a478581e7060a01d450e400182a2054c00284cb0002031425d811905da024a005c009004a024400d805b0016000c28882dd1b7e0484037400b804a003c006815d00260244004801b00da06c40cb800501460a14312810500220084020804f012e36fc31585550015004601280910012006c009806d00b6065c21181010002010a007c013004a0244004801b00da016c0cb800502c60884114800f01460a1472881290c4a0a3c04e801d08460404008401d8082209428887f30aee063c16c809a801f008c11080250122002400d805b0242022c037400d804a0244004801b032e004c002817f02a200341ac800f003a1444020802b022205ec059401d801e00240bf800d06ba00941ac946f02a2054c0098091003601b402d819727020484139806f0166018c1888275026d003e00480250026024400d806d00390036004817f02a2054c00980250122006c036805b001a07540078e8d1852108c263828104be0484267801e801f004c01280910012006c03680030a221e840958577016a134c016809a801b00240bf815102a6004c0128091003601b402d8197000a003c0e781cd017a046c013851100821f54312861710322ea416c818f001a24d40b08594804f009404880130012006c036800f039e065c02d81cd017a046c0bf946f02a2054c3f5812109a6132448e82d90082112c1088026801f002400980250122006c036800f003b108c9c080118002000a007c023004a05fca37815102a6024400d806d00b615dc9c083d1024209cc39f82d900c6138411a891c80130094004800f00d2000a007c091004900260128091002600940088003105a020408680af0a3213e4004800f005e029c136801d0142429c0d9402f804a48e43458167013234f2004c0770dca063401780bf070e01cc05f8329001100be038808e802302e4008804c8053431c18f90c8800f12c40038077063e431c6b584d109a64b6c04d80bd178e07346f3401f8e0e00a2009c0250122004c00f8003038200bc28882dd1b7e38f4315803300624bc481184b1004a024401b831f099e4b9201bd0d30c2647d2019c02501220b7471e801b0a2200e42588f0d0c7a065c0028bc9024a51a414881571e16050411c85db0a3a00f46c082ff0c02101425d84cf0a5607dc429884f106e21d41a0859d0b4601ec03c81e91026) (q (ReplayFast.packedGroup 3 0x54491806b000614446df862b179212c480f88d504e636842d7810305ea07a46ce82cb202a3e4480b804b09da092c7be84d1019500360018009004a024400d80130c3e408c312901709de3c3430c828d00da002c2888dbf0c5612c480f810305f207a40cd94a1001a3f9c171827304ee3df4165803b0495003625880250122006c02d8197000a031c0238f7d099e1e8405b84d1006a026c08c8db08003004c01280910012006c036800b032e001400386190c4a00045438807006a017414f80968003009404880090036004c03680070c4a05fc000807f1b420122003c29900290006012809100f6003427280030026) (ReplayFast.packedGroup 2 0x144000808d0049000601280130012002c048801b00da000402a8019002e2d0452c8083047e2d42000c0250122002c00080af0005000600980250122002400d806d00023f4400386250042368414f92128003004c01280910012006c036805b0016065c0028001001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39543 : (runProg 6 (evenMask 217) (s39543,get4 s39543 0) p39543).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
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
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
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
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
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
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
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
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h24 h28 h30 h40 h44 h46 h54 h56 h63 h64 h76 h84 h90 h91 h106 h107 h117 h120 h127
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u88 := (R u24 Z1182 24)
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s39543 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3570,Z6816,(R u1 Z4 1)⟩,⟨(R u71 Z745 71),(R Z4584 u106 106),(R Z7379 u44 44),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),(R (R Z5363 u90 90) u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2611,Z6136,Z2611,Z2611⟩⟩,⟨⟨Z164,Z3776,Z6919,Z164⟩,⟨Z924,Z4972,(R Z7559 u40 40),Z924⟩,⟨Z1860,(R Z5589 u107 107),Z1860,Z1860⟩,⟨(R u126 Z2816 126),Z6344,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u24 (R u7 Z340 7) 24),Z4091,(R Z7048 u40 40),(R u24 (R u7 Z340 7) 24)⟩,⟨(R u7 Z1146 7),(R Z5113 u84 84),(R (R Z7764 u28 28) u44 44),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),Z5741,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z6586 u44 44),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4294 u90 90),Z7199,(R u76 Z594 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5235,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u63 Z2409 63),Z5964,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3359,Z6724,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3619,(R Z6846 u28 28),(R u65 Z22 65)⟩,⟨(R u76 Z785 76),Z4643,(R Z7418 u40 40),(R u76 Z785 76)⟩,⟨Z1757,(R (R Z5383 u90 90) u107 107),Z1757,Z1757⟩,⟨Z2647,Z6198,Z2647,Z2647⟩⟩,⟨⟨Z265,Z3823,(R Z6949 u28 28),Z265⟩,⟨(R u24 Z983 24),(R Z5019 u106 106),Z7609,(R u24 Z983 24)⟩,⟨Z1899,Z5626,Z1899,Z1899⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6400,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4150 u84 84) u106 106),(R Z7097 u28 28),(R u65 Z421 65)⟩,⟨(R u56 (R u24 Z1195 24) 56),(R Z5133 u84 84),(R Z7819 u44 44),(R u56 (R u24 Z1195 24) 56)⟩,⟨(R u57 Z2089 57),(R (R Z5770 u106 106) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6633 u40 40),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z635,Z4400,(R (R Z7252 u28 28) u40 40),Z635⟩,⟨(R u126 Z1535 126),Z5262,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6004,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3425,Z6747,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3668,(R Z6875 u40 40),(R u1 Z38 1)⟩,⟨(R u1 Z821 1),Z4704,Z7461,(R u1 Z821 1)⟩,⟨Z1787,(R (R Z5408 u90 90) u117 117),Z1787,Z1787⟩,⟨Z2668,Z6240,Z2668,Z2668⟩⟩,⟨⟨Z297,Z3866,(R Z6978 u44 44),Z297⟩,⟨Z1070,Z5049,(R Z7651 u28 28),Z1070⟩,⟨Z1954,(R Z5667 u106 106),Z1954,Z1954⟩,⟨(R (R u57 Z2948 57) u61 61),Z6448,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4191 u90 90),(R Z7147 u40 40),(R u76 Z467 76)⟩,⟨(R u121 Z1280 121),(R (R Z5159 u84 84) u107 107),(R Z7851 u44 44),(R u121 Z1280 121)⟩,⟨(R u76 Z2286 76),(R (R Z5807 u107 107) u117 117),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 Z3209 126),Z6666,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4443,(R Z7284 u40 40),(R (R Z678 u30 30) u46 46)⟩,⟨(R u91 Z1585 91),(R Z5288 u117 117),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2502,Z6040,Z2502,Z2502⟩,⟨Z3469,Z6771,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3733,Z6893,(R u65 Z71 65)⟩,⟨Z864,Z4924,(R Z7485 u44 44),Z864⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5549 u106 106),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2695,Z6300,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z322 71),Z3923,(R Z7017 u40 40),(R u71 Z322 71)⟩,⟨Z1119,(R (R Z5077 u84 84) u90 90),(R Z7745 u28 28),Z1119⟩,⟨Z1975,Z5696,Z1975,Z1975⟩,⟨(R u121 Z2964 121),(R Z6548 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u76 Z578 76),Z4248,(R Z7168 u44 44),(R u76 Z578 76)⟩,⟨(R u91 Z1388 91),(R Z5185 u84 84),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2339,Z5855,Z2339,Z2339⟩,⟨Z3319,(R Z6700 u44 44),Z3319,Z3319⟩⟩,⟨⟨Z705,(R Z4514 u106 106),(R Z7327 u40 40),Z705⟩,⟨(R Z1657 u88 88),(R Z5341 u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2560,Z6089,Z2560,Z2560⟩,⟨Z3521,Z6791,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3594,Z6822,(R u1 Z10 1)⟩,⟨(R u71 Z751 71),(R Z4595 u107 107),(R Z7390 u40 40),(R u71 Z751 71)⟩,⟨Z1717,(R Z5367 u90 90),Z1717,Z1717⟩,⟨Z2620,Z6162,Z2620,Z2620⟩⟩,⟨⟨(R Z190 u84 84),Z3783,Z6925,(R Z190 u84 84)⟩,⟨(R Z942 u27 27),Z4983,(R Z7589 u28 28),(R Z942 u27 27)⟩,⟨Z1864,Z5606,Z1864,Z1864⟩,⟨(R u56 Z2826 56),Z6356,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4121 u84 84),(R Z7058 u28 28),(R u71 Z364 71)⟩,⟨(R u71 Z1169 71),(R Z5119 u84 84),(R Z7768 u28 28),(R u71 Z1169 71)⟩,⟨Z2058,(R (R Z5754 u106 106) u107 107),Z2058,Z2058⟩,⟨Z3102,Z6596,Z3102,Z3102⟩⟩,⟨⟨(R u76 Z598 76),(R Z4307 u90 90),(R Z7211 u44 44),(R u76 Z598 76)⟩,⟨Z1476,Z5240,Z1476,Z1476⟩,⟨Z2423,Z5974,Z2423,Z2423⟩,⟨Z3376,Z6728,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3642,Z6857,(R u65 Z26 65)⟩,⟨(R u76 Z795 76),(R Z4658 u117 117),Z7427,(R u76 Z795 76)⟩,⟨(R Z1762 u106 106),(R Z5390 u90 90),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2652,Z6208,Z2652,Z2652⟩⟩,⟨⟨Z270,Z3829,(R Z6961 u28 28),Z270⟩,⟨Z1023,(R (R Z5025 u107 107) u117 117),(R Z7618 u40 40),Z1023⟩,⟨(R Z1920 u117 117),Z5632,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6416,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4162 u84 84),(R Z7103 u44 44),(R u65 Z428 65)⟩,⟨(R u56 (R u24 Z1200 24) 56),(R Z5140 u84 84),(R Z7827 u44 44),(R u56 (R u24 Z1200 24) 56)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5777 u106 106),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3197 126),(R Z6640 u44 44),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z647,Z4413,(R Z7256 u28 28),Z647⟩,⟨(R u126 Z1546 126),(R Z5269 u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2485,(R Z6012 u40 40),Z2485,Z2485⟩,⟨Z3441,Z6751,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3675,(R Z6879 u44 44),(R u1 Z42 1)⟩,⟨(R u1 Z828 1),(R Z4904 u84 84),Z7466,(R u1 Z828 1)⟩,⟨Z1797,(R Z5512 u107 107),Z1797,Z1797⟩,⟨(R u56 Z2673 56),Z6260,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u7 Z305 7),Z3875,(R Z6994 u28 28),(R u7 Z305 7)⟩,⟨(R Z1075 u117 117),(R Z5061 u84 84),(R Z7673 u40 40),(R Z1075 u117 117)⟩,⟨Z1960,(R Z5673 u107 107),Z1960,Z1960⟩,⟨(R u121 Z2952 121),Z6468,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z4214 u106 106),(R Z7153 u40 40),(R (R Z514 u12 12) u27 27)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5166 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2295,(R Z5819 u117 117),Z2295,Z2295⟩,⟨(R u63 Z3230 63),(R (R Z6676 u40 40) u44 44),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z683,Z4452,(R Z7288 u44 44),Z683⟩,⟨Z1606,(R Z5294 u117 117),Z1606,Z1606⟩,⟨Z2506,Z6052,Z2506,Z2506⟩,⟨Z3473,Z6778,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3739,(R Z6897 u44 44),(R u7 (R u1 Z99 1) 7)⟩,⟨Z882,Z4931,(R Z7497 u44 44),Z882⟩,⟨Z1846,Z5559,Z1846,Z1846⟩,⟨(R (R Z2714 u84 84) u120 120),Z6316,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z327 71),Z3967,Z7024,(R u71 Z327 71)⟩,⟨(R Z1125 u88 88),(R (R Z5081 u84 84) u90 90),(R (R Z7749 u28 28) u40 40),(R Z1125 u88 88)⟩,⟨(R u7 Z1992 7),(R Z5710 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z6554 u28 28) u44 44),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4266 u90 90),Z7179,(R u76 Z582 76)⟩,⟨(R u91 Z1392 91),(R (R Z5198 u90 90) u106 106),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2346,Z5878,Z2346,Z2346⟩,⟨Z3323,Z6708,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z714 7),Z4530,(R Z7338 u40 40),(R u7 Z714 7)⟩,⟨(R u1 Z1666 1),(R Z5345 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2585 u54 54),Z6102,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3531,Z6797,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3608,Z6828,(R u1 Z14 1)⟩,⟨Z772,(R Z4615 u107 107),Z7399,Z772⟩,⟨Z1729,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1729,Z1729⟩,⟨Z2634,Z6172,Z2634,Z2634⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3789,Z6933,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z966 u84 84),Z4994,(R (R Z7593 u28 28) u44 44),(R Z966 u84 84)⟩,⟨Z1871,(R (R Z5613 u106 106) u117 117),Z1871,Z1871⟩,⟨(R u56 Z2832 56),Z6370,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z387,(R (R Z4127 u84 84) u90 90),(R Z7072 u28 28),Z387⟩,⟨(R u71 Z1175 71),(R (R Z5123 u84 84) u117 117),(R (R Z7787 u40 40) u44 44),(R u71 Z1175 71)⟩,⟨(R Z2077 u120 120),(R (R Z5759 u106 106) u107 107),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3115,(R Z6610 u40 40),Z3115,Z3115⟩⟩,⟨⟨Z618,Z4379,(R Z7222 u40 40),Z618⟩,⟨Z1487,Z5245,Z1487,Z1487⟩,⟨(R Z2449 u107 107),Z5984,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3385,(R Z6738 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3649,(R Z6864 u40 40),(R u65 Z30 65)⟩,⟨Z799,Z4668,(R Z7446 u28 28),Z799⟩,⟨Z1766,(R Z5395 u90 90),Z1766,Z1766⟩,⟨Z2660,(R Z6216 u40 40),Z2660,Z2660⟩⟩,⟨⟨Z289,Z3854,(R Z6966 u40 40),Z289⟩,⟨Z1041,Z5031,(R Z7627 u44 44),Z1041⟩,⟨Z1924,Z5641,Z1924,Z1924⟩,⟨(R u57 Z2935 57),Z6424,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z440,(R Z4171 u84 84),(R Z7128 u28 28),Z440⟩,⟨Z1235,(R (R (R Z5148 u84 84) u106 106) u107 107),(R Z7834 u40 40),Z1235⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5789 u107 107),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u126 Z3201 126),Z6652,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z652,Z4422,(R Z7267 u40 40),Z652⟩,⟨(R u63 Z1557 63),(R Z5277 u107 107),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2489,Z6018,Z2489,Z2489⟩,⟨Z3447,(R Z6759 u40 40),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3710,Z6884,(R u65 Z63 65)⟩,⟨(R u65 Z845 65),(R (R Z4911 u84 84) u106 106),Z7472,(R u65 Z845 65)⟩,⟨(R Z1815 u107 107),Z5519,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u56 Z2677 56),Z6272,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u7 Z314 7),Z3879,(R Z6999 u28 28),(R u7 Z314 7)⟩,⟨Z1082,(R Z5065 u84 84),(R Z7734 u28 28),Z1082⟩,⟨Z1965,(R Z5678 u107 107),Z1965,Z1965⟩,⟨(R u121 Z2956 121),Z6484,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),Z4227,(R Z7158 u40 40),(R u91 (R u76 Z522 76) 91)⟩,⟨(R u91 Z1374 91),(R Z5172 u84 84),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5828 u117 117),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6684 u40 40),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z689,Z4463,Z7293,Z689⟩,⟨Z1638,(R Z5303 u117 117),Z1638,Z1638⟩,⟨(R u57 Z2518 57),Z6066,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3501,(R Z6783 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3757,Z6902,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4940 u90 90),(R Z7524 u28 28),(R (R Z911 u84 84) u90 90)⟩,⟨Z1850,Z5566,Z1850,Z1850⟩,⟨Z2731,Z6328,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z331 71),(R Z4059 u90 90),(R Z7029 u40 40),(R u71 Z331 71)⟩,⟨Z1129,(R (R Z5086 u84 84) u90 90),(R Z7753 u28 28),Z1129⟩,⟨(R u7 Z1997 7),(R Z5715 u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6564 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4275 u90 90) u106 106),Z7188,(R u76 Z586 76)⟩,⟨(R u91 (R u76 Z1430 76) 91),(R (R Z5204 u90 90) u117 117),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨(R u126 Z2384 126),Z5918,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3333,Z6714,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4555 u106 106) u107 107),(R Z7356 u28 28),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),(R Z5352 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2596,Z6112,Z2596,Z2596⟩,⟨Z3547,Z6806,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R Z6842 u28 28),(R u1 Z18 1)⟩,⟨(R Z779 u12 12),Z4627,(R Z7406 u40 40),(R Z779 u12 12)⟩,⟨Z1744,(R (R Z5377 u90 90) u106 106),Z1744,Z1744⟩,⟨Z2643,Z6182,Z2643,Z2643⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3805,(R Z6942 u44 44),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u24 Z976 24),(R Z5008 u117 117),(R Z7601 u44 44),(R u24 Z976 24)⟩,⟨Z1893,(R Z5620 u107 107),Z1893,Z1893⟩,⟨Z2838,(R Z6384 u40 40),Z2838,Z2838⟩⟩,⟨⟨(R u1 Z402 1),(R Z4138 u84 84),Z7082,(R u1 Z402 1)⟩,⟨(R u56 (R u24 Z1186 24) 56),(R (R Z5129 u84 84) u107 107),(R Z7804 u44 44),(R u56 (R u24 Z1186 24) 56)⟩,⟨(R Z2081 u120 120),(R (R Z5764 u106 106) u117 117),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3119,Z6620,Z3119,Z3119⟩⟩,⟨⟨Z625,Z4391,(R Z7248 u28 28),Z625⟩,⟨Z1497,Z5253,Z1497,Z1497⟩,⟨(R (R Z2453 u107 107) u127 127),Z5996,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3413,(R Z6743 u40 40),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3661,(R Z6869 u40 40),(R u65 Z34 65)⟩,⟨Z811,Z4687,(R Z7452 u28 28),Z811⟩,⟨Z1771,(R Z5401 u90 90),Z1771,Z1771⟩,⟨Z2664,Z6226,Z2664,Z2664⟩⟩,⟨⟨Z293,Z3861,(R Z6972 u28 28),Z293⟩,⟨Z1049,(R Z5038 u117 117),(R Z7645 u28 28),Z1049⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5654 u107 107),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2941 57),(R Z6434 u44 44),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z459,(R Z4182 u84 84),(R Z7134 u28 28),Z459⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5152 u84 84) u106 106),(R (R Z7845 u40 40) u44 44),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2209,(R (R Z5798 u107 107) u117 117),Z2209,Z2209⟩,⟨(R u126 Z3205 126),(R Z6658 u44 44),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z663,(R Z4434 u107 107),(R Z7274 u44 44),Z663⟩,⟨(R Z1574 u27 27),(R Z5283 u107 107),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2497,Z6028,Z2497,Z2497⟩,⟨Z3454,Z6764,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3716,Z6888,(R u65 Z67 65)⟩,⟨(R u65 Z853 65),(R Z4915 u84 84),(R Z7481 u40 40),(R u65 Z853 65)⟩,⟨Z1821,Z5534,Z1821,Z1821⟩,⟨(R u56 Z2684 56),Z6284,(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R u71 Z318 71),Z3883,Z7009,(R u71 Z318 71)⟩,⟨Z1108,(R (R Z5069 u84 84) u117 117),(R Z7741 u28 28),Z1108⟩,⟨Z1971,Z5687,Z1971,Z1971⟩,⟨(R u121 Z2960 121),(R Z6536 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4239 u117 117),(R Z7164 u40 40),(R u76 Z574 76)⟩,⟨(R u91 Z1379 91),(R Z5178 u84 84),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2321 u61 61),Z5841,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u126 Z3306 126),(R Z6689 u44 44),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z701,(R Z4478 u107 107),Z7305,Z701⟩,⟨(R Z1653 u88 88),(R Z5332 u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u121 Z2541 121),Z6080,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3512,Z6787,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z157,Z3762,Z6911,Z157⟩,⟨(R Z915 u90 90),(R (R Z4948 u90 90) u117 117),(R Z7530 u28 28),(R Z915 u90 90)⟩,⟨Z1855,(R Z5573 u117 117),Z1855,Z1855⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6336 u44 44),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),Z4079,Z7039,(R u7 Z335 7)⟩,⟨(R u24 (R u7 Z1139 7) 24),(R Z5107 u84 84),(R (R Z7760 u28 28) u40 40),(R u24 (R u7 Z1139 7) 24)⟩,⟨(R u71 Z2013 71),(R Z5728 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6576,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4286 u90 90),Z7194,(R u76 Z590 76)⟩,⟨Z1459,(R Z5225 u106 106),Z1459,Z1459⟩,⟨Z2401,Z5956,Z2401,Z2401⟩,⟨Z3352,Z6718,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4574 u106 106) u117 117),Z7369,(R u71 Z736 71)⟩,⟨(R u65 Z1698 65),(R Z5356 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2605,Z6124,Z2605,Z2605⟩,⟨Z3564,Z6811,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,Z6817,(R u1 Z5 1)⟩,⟨(R u71 Z746 71),(R Z4590 u107 107),Z7380,(R u71 Z746 71)⟩,⟨Z1706,(R (R Z5364 u90 90) u107 107),Z1706,Z1706⟩,⟨Z2612,Z6138,Z2612,Z2612⟩⟩,⟨⟨(R Z165 u12 12),Z3778,Z6920,(R Z165 u12 12)⟩,⟨(R Z938 u27 27),(R Z4975 u117 117),(R Z7561 u44 44),(R Z938 u27 27)⟩,⟨Z1861,(R Z5594 u117 117),Z1861,Z1861⟩,⟨(R u126 Z2818 126),Z6348,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u24 (R u7 Z342 7) 24),(R Z4107 u117 117),(R Z7049 u44 44),(R u24 (R u7 Z342 7) 24)⟩,⟨(R u7 Z1148 7),(R Z5115 u84 84),(R (R Z7765 u28 28) u44 44),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),Z5745,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z6588 u44 44),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4296 u90 90),Z7200,(R u76 Z595 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5237 u106 106),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u63 Z2413 63),Z5968,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3372,Z6725,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3620,(R Z6847 u28 28),(R u65 Z23 65)⟩,⟨Z787,Z4644,(R Z7419 u44 44),Z787⟩,⟨(R Z1759 u106 106),(R (R Z5384 u90 90) u107 107),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2648,Z6200,Z2648,Z2648⟩⟩,⟨⟨Z267,Z3826,Z6950,Z267⟩,⟨Z986,(R Z5021 u107 107),Z7610,Z986⟩,⟨Z1902,Z5627,Z1902,Z1902⟩,⟨(R (R Z2874 u117 117) u120 120),Z6404,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4154 u84 84) u107 107),Z7099,(R u65 Z422 65)⟩,⟨(R u24 Z1196 24),(R (R Z5134 u84 84) u117 117),(R (R Z7823 u40 40) u44 44),(R u24 Z1196 24)⟩,⟨(R u57 Z2095 57),(R Z5772 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6634 u40 40),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z641,Z4404,(R (R Z7253 u28 28) u44 44),Z641⟩,⟨(R u126 Z1536 126),Z5263,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),Z6006,(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3427,Z6748,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3670,(R Z6876 u40 40),(R u1 Z39 1)⟩,⟨(R u1 Z823 1),(R Z4713 u117 117),(R Z7463 u40 40),(R u1 Z823 1)⟩,⟨Z1788,(R Z5410 u90 90),Z1788,Z1788⟩,⟨Z2670,Z6244,Z2670,Z2670⟩⟩,⟨⟨Z298,Z3868,Z6979,Z298⟩,⟨(R Z1072 u117 117),(R Z5052 u117 117),(R Z7663 u44 44),(R Z1072 u117 117)⟩,⟨Z1955,(R (R Z5668 u106 106) u117 117),Z1955,Z1955⟩,⟨(R u121 Z2949 121),(R Z6456 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z477 76),Z4198,(R Z7148 u44 44),(R u76 Z477 76)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5160 u84 84) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u76 Z2287 76),(R Z5809 u107 107),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3210 126),Z6668,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z679,Z4446,(R Z7285 u40 40),Z679⟩,⟨(R u91 Z1590 91),Z5290,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2503,Z6044,Z2503,Z2503⟩,⟨Z3470,Z6773,Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z87,Z3735,Z6894,Z87⟩,⟨Z875,(R Z4927 u106 106),(R Z7491 u28 28),Z875⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5551 u107 107),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2700,Z6304,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z324 71),Z3931,(R Z7018 u44 44),(R u71 Z324 71)⟩,⟨Z1121,(R (R (R Z5078 u84 84) u90 90) u106 106),(R Z7746 u28 28),Z1121⟩,⟨Z1976,(R Z5698 u117 117),Z1976,Z1976⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6549 u28 28) u40 40),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4259 u90 90),Z7170,(R u76 Z579 76)⟩,⟨(R u91 Z1389 91),(R (R Z5188 u84 84) u117 117),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2342,(R Z5858 u117 117),Z2342,Z2342⟩,⟨Z3320,Z6702,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z707 7),(R Z4519 u107 107),(R Z7328 u44 44),(R u7 Z707 7)⟩,⟨(R Z1658 u88 88),(R (R Z5342 u90 90) u106 106),(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2576,Z6092,Z2576,Z2576⟩,⟨Z3522,Z6793,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3595,Z6823,(R u1 Z11 1)⟩,⟨Z758,(R Z4600 u107 107),(R Z7391 u40 40),Z758⟩,⟨Z1723,(R Z5368 u90 90),Z1723,Z1723⟩,⟨Z2623,Z6164,Z2623,Z2623⟩⟩,⟨⟨Z194,Z3784,Z6926,Z194⟩,⟨(R Z943 u27 27),(R Z4987 u117 117),(R Z7590 u28 28),(R Z943 u27 27)⟩,⟨Z1866,(R (R Z5608 u106 106) u107 107),Z1866,Z1866⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z6362 u28 28),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4122 u84 84),Z7061,(R u71 Z365 71)⟩,⟨(R u71 Z1171 71),(R Z5120 u84 84),(R Z7777 u40 40),(R u71 Z1171 71)⟩,⟨Z2067,(R (R Z5755 u106 106) u107 107),Z2067,Z2067⟩,⟨Z3103,Z6597,Z3103,Z3103⟩⟩,⟨⟨Z599,(R Z4308 u90 90),Z7212,Z599⟩,⟨Z1481,Z5241,Z1481,Z1481⟩,⟨Z2429,Z5976,Z2429,Z2429⟩,⟨Z3380,Z6731,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3644,(R Z6858 u40 40),(R u65 Z27 65)⟩,⟨(R u76 Z796 76),(R Z4659 u117 117),Z7432,(R u76 Z796 76)⟩,⟨(R Z1763 u106 106),(R Z5391 u90 90),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2656,Z6212,Z2656,Z2656⟩⟩,⟨⟨Z286,Z3830,Z6963,Z286⟩,⟨Z1032,(R Z5027 u107 107),(R (R Z7623 u40 40) u44 44),Z1032⟩,⟨(R Z1921 u117 117),Z5633,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u56 (R u24 Z2885 24) 56),Z6418,(R u56 (R u24 Z2885 24) 56),(R u56 (R u24 Z2885 24) 56)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4166 u84 84),Z7104,(R u65 Z430 65)⟩,⟨(R u56 (R u24 Z1201 24) 56),(R Z5142 u84 84),(R Z7828 u44 44),(R u56 (R u24 Z1201 24) 56)⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R Z5779 u106 106) u117 117),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u126 Z3198 126),Z6641,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z649,Z4414,(R Z7260 u40 40),Z649⟩,⟨(R Z1547 u90 90),(R Z5270 u106 106),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2486,(R Z6014 u44 44),Z2486,Z2486⟩,⟨Z3443,(R Z6754 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3677,(R Z6880 u44 44),(R u1 Z44 1)⟩,⟨(R u1 Z830 1),(R (R Z4905 u84 84) u90 90),Z7468,(R u1 Z830 1)⟩,⟨Z1803,Z5513,Z1803,Z1803⟩,⟨Z2674,Z6264,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z306 7),Z3876,(R Z6995 u28 28),(R u7 Z306 7)⟩,⟨Z1076,(R Z5062 u84 84),(R (R Z7678 u40 40) u44 44),Z1076⟩,⟨Z1961,(R Z5674 u107 107),Z1961,Z1961⟩,⟨(R u121 Z2953 121),Z6472,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4218 u107 107),(R Z7154 u44 44),(R Z515 u12 12)⟩,⟨(R u91 Z1369 91),(R Z5167 u84 84),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2306,Z5821,Z2306,Z2306⟩,⟨(R u63 Z3231 63),(R Z6677 u40 40),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z684,(R Z4454 u117 117),(R Z7289 u44 44),Z684⟩,⟨(R u24 Z1614 24),Z5296,(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨Z2507,Z6056,Z2507,Z2507⟩,⟨Z3489,Z6779,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3741,Z6898,(R u7 (R u1 Z100 1) 7)⟩,⟨Z887,Z4932,(R Z7502 u28 28),Z887⟩,⟨Z1847,Z5561,Z1847,Z1847⟩,⟨(R (R Z2715 u84 84) u120 120),Z6320,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4051 u84 84),Z7026,(R u71 Z328 71)⟩,⟨(R Z1126 u88 88),(R (R Z5082 u84 84) u90 90),(R (R Z7750 u28 28) u44 44),(R Z1126 u88 88)⟩,⟨(R u7 Z1993 7),(R Z5711 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6556 u28 28) u44 44),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4267 u90 90),Z7180,(R u76 Z583 76)⟩,⟨(R u91 Z1393 91),(R (R Z5199 u90 90) u107 107),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2347,Z5886,Z2347,Z2347⟩,⟨Z3324,Z6710,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z716 7),(R Z4539 u117 117),Z7342,(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),(R Z5346 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2586 u54 54),Z6104,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3534,Z6799,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3609,(R Z6839 u28 28),(R u1 Z15 1)⟩,⟨Z773,(R Z4616 u107 107),(R Z7401 u28 28),Z773⟩,⟨Z1734,(R (R Z5374 u90 90) u106 106),Z1734,Z1734⟩,⟨Z2635,Z6174,Z2635,Z2635⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3795,(R Z6936 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u24 Z971 24),Z5000,(R Z7594 u28 28),(R u24 Z971 24)⟩,⟨Z1879,(R Z5615 u106 106),Z1879,Z1879⟩,⟨(R u63 (R u56 Z2833 56) 63),Z6374,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4128 u84 84) u90 90),Z7075,(R u1 Z389 1)⟩,⟨(R Z1177 u88 88),(R Z5125 u84 84),(R Z7793 u44 44),(R Z1177 u88 88)⟩,⟨Z2078,(R Z5761 u106 106),Z2078,Z2078⟩,⟨Z3116,(R Z6612 u40 40),Z3116,Z3116⟩⟩,⟨⟨Z620,(R Z4383 u106 106),(R Z7223 u44 44),Z620⟩,⟨Z1490,Z5247,Z1490,Z1490⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z5990 u28 28),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3386,Z6740,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,(R Z6865 u44 44),(R u65 Z31 65)⟩,⟨Z800,Z4676,(R (R Z7448 u28 28) u40 40),Z800⟩,⟨Z1767,(R Z5397 u90 90),Z1767,Z1767⟩,⟨Z2661,(R Z6218 u44 44),Z2661,Z2661⟩⟩,⟨⟨Z290,Z3858,(R Z6967 u44 44),Z290⟩,⟨Z1044,Z5034,(R Z7628 u44 44),Z1044⟩,⟨Z1931,(R Z5643 u117 117),Z1931,Z1931⟩,⟨(R u57 Z2936 57),Z6428,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z446,(R Z4172 u84 84),(R Z7129 u28 28),Z446⟩,⟨(R u57 Z1242 57),(R (R Z5149 u84 84) u106 106),(R Z7837 u44 44),(R u57 Z1242 57)⟩,⟨Z2200,(R Z5790 u107 107),Z2200,Z2200⟩,⟨(R u126 Z3202 126),(R Z6653 u40 40),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z653,Z4427,(R Z7268 u44 44),Z653⟩,⟨(R u63 Z1562 63),(R Z5278 u107 107),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2490,Z6020,Z2490,Z2490⟩,⟨Z3449,(R Z6760 u44 44),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3712,Z6885,(R u65 Z64 65)⟩,⟨(R u65 Z847 65),(R (R Z4912 u84 84) u107 107),(R Z7474 u40 40),(R u65 Z847 65)⟩,⟨(R Z1816 u107 107),(R Z5523 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u56 Z2678 56),(R Z6273 u40 40),(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u7 Z315 7),Z3880,(R Z7000 u28 28),(R u7 Z315 7)⟩,⟨(R u24 Z1088 24),(R Z5066 u84 84),(R Z7735 u28 28),(R u24 Z1088 24)⟩,⟨Z1966,Z5680,Z1966,Z1966⟩,⟨(R u121 Z2957 121),Z6486,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),Z4230,Z7160,(R u91 (R u76 Z525 76) 91)⟩,⟨(R u91 Z1375 91),(R Z5173 u84 84),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5830,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6685 u40 40),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z695,Z4464,(R Z7297 u28 28),Z695⟩,⟨Z1642,Z5305,Z1642,Z1642⟩,⟨(R u57 Z2524 57),Z6068,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3503,Z6784,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3758,Z6904,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4942 u90 90) u106 106),(R (R Z7526 u28 28) u40 40),(R (R Z912 u84 84) u90 90)⟩,⟨Z1851,Z5567,Z1851,Z1851⟩,⟨Z2735,(R Z6329 u40 40),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z332 71),Z4067,(R Z7030 u40 40),(R u71 Z332 71)⟩,⟨(R u24 (R u7 Z1132 7) 24),(R Z5102 u84 84),(R (R Z7754 u28 28) u40 40),(R u24 (R u7 Z1132 7) 24)⟩,⟨(R u71 Z2007 71),(R Z5718 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3020 57),(R Z6565 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4278 u90 90) u107 107),Z7189,(R u76 Z587 76)⟩,⟨(R u76 Z1439 76),(R Z5206 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2388 126),Z5942,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3335,Z6715,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z723 7),(R Z4566 u106 106),(R (R Z7357 u28 28) u40 40),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),(R (R Z5353 u90 90) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2598,Z6116,Z2598,Z2598⟩,⟨Z3548,(R Z6808 u28 28),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,(R (R Z6843 u28 28) u40 40),(R u65 Z19 65)⟩,⟨(R Z780 u12 12),(R Z4635 u117 117),(R Z7413 u28 28),(R Z780 u12 12)⟩,⟨Z1750,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1750,Z1750⟩,⟨Z2644,Z6184,Z2644,Z2644⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3806,Z6943,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u24 Z977 24),Z5010,Z7602,(R u24 Z977 24)⟩,⟨Z1894,(R (R Z5621 u107 107) u117 117),Z1894,Z1894⟩,⟨(R u63 Z2839 63),(R Z6386 u44 44),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4140 u84 84),(R Z7085 u28 28),(R u1 Z404 1)⟩,⟨(R u24 Z1187 24),(R Z5130 u84 84),(R (R Z7808 u40 40) u44 44),(R u24 Z1187 24)⟩,⟨(R Z2082 u120 120),(R Z5766 u106 106),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3120,Z6622,Z3120,Z3120⟩⟩,⟨⟨Z628,Z4392,(R Z7249 u28 28),Z628⟩,⟨Z1498,(R Z5254 u117 117),Z1498,Z1498⟩,⟨Z2454,Z5998,Z2454,Z2454⟩,⟨Z3415,(R Z6744 u44 44),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z35,Z3663,(R Z6870 u44 44),Z35⟩,⟨(R u1 Z814 1),Z4688,Z7454,(R u1 Z814 1)⟩,⟨Z1773,(R Z5403 u90 90),Z1773,Z1773⟩,⟨Z2665,Z6228,Z2665,Z2665⟩⟩,⟨⟨Z294,Z3862,Z6973,Z294⟩,⟨Z1051,Z5040,(R Z7646 u28 28),Z1051⟩,⟨Z1951,Z5661,Z1951,Z1951⟩,⟨(R u57 Z2945 57),Z6440,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z460,(R Z4183 u84 84),(R Z7136 u28 28),Z460⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5155 u84 84) u106 106),(R Z7847 u40 40),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2210 u44 44),(R Z5800 u107 107),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3206 126),(R Z6660 u44 44),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4435 u107 107),Z7275,(R (R Z675 u30 30) u46 46)⟩,⟨(R u91 Z1580 91),Z5285,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2498,Z6029,Z2498,Z2498⟩,⟨Z3455,Z6765,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3718,Z6889,(R u65 Z68 65)⟩,⟨(R u65 Z854 65),(R Z4916 u84 84),(R Z7482 u40 40),(R u65 Z854 65)⟩,⟨Z1822,Z5535,Z1822,Z1822⟩,⟨(R u56 Z2685 56),Z6288,(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨(R u71 Z319 71),Z3884,(R Z7011 u40 40),(R u71 Z319 71)⟩,⟨Z1109,(R Z5071 u84 84),(R Z7742 u28 28),Z1109⟩,⟨Z1972,Z5688,Z1972,Z1972⟩,⟨(R u121 Z2961 121),(R Z6538 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4240 u117 117),(R Z7165 u40 40),(R u76 Z575 76)⟩,⟨(R u91 Z1381 91),(R (R Z5179 u84 84) u117 117),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2330,(R Z5843 u117 117),Z2330,Z2330⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6690 u44 44),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z702,Z4486,Z7313,Z702⟩,⟨(R Z1654 u88 88),(R Z5333 u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u121 Z2542 121),(R Z6082 u40 40),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3515,(R Z6788 u40 40),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z160,Z3763,(R Z6912 u40 40),Z160⟩,⟨(R (R Z916 u84 84) u90 90),Z4966,(R Z7541 u40 40),(R (R Z916 u84 84) u90 90)⟩,⟨Z1856,(R Z5577 u117 117),Z1856,Z1856⟩,⟨(R (R Z2743 u54 54) u61 61),Z6337,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4082 u106 106),Z7040,(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),(R Z5108 u84 84),(R (R Z7761 u28 28) u40 40),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),Z5730,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3032 57),Z6580,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4288 u90 90),Z7195,(R u76 Z591 76)⟩,⟨Z1461,Z5227,Z1461,Z1461⟩,⟨Z2402,Z5958,Z2402,Z2402⟩,⟨Z3353,Z6719,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4575 u106 106) u117 117),Z7370,(R u71 Z739 71)⟩,⟨(R u65 Z1700 65),(R Z5357 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2607,(R Z6130 u28 28),Z2607,Z2607⟩,⟨Z3566,Z6812,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3591,(R Z6819 u28 28),(R u1 Z6 1)⟩,⟨(R u71 Z748 71),(R Z4591 u107 107),(R Z7383 u40 40),(R u71 Z748 71)⟩,⟨Z1712,(R Z5365 u90 90),Z1712,Z1712⟩,⟨Z2613,(R Z6152 u40 40),Z2613,Z2613⟩⟩,⟨⟨(R Z166 u12 12),Z3780,(R Z6922 u28 28),(R Z166 u12 12)⟩,⟨Z940,Z4977,(R Z7568 u28 28),Z940⟩,⟨Z1862,Z5596,Z1862,Z1862⟩,⟨(R (R Z2821 u117 117) u120 120),Z6350,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z361 71),Z4115,Z7050,(R u71 Z361 71)⟩,⟨(R u7 Z1149 7),(R (R Z5117 u84 84) u106 106),(R Z7766 u28 28),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),(R Z5748 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6592,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4299 u90 90) u117 117),(R Z7205 u28 28),(R u76 Z596 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5238 u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u63 Z2415 63),Z5970,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3373,(R Z6726 u40 40),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3632,Z6850,(R u65 Z24 65)⟩,⟨Z788,Z4650,Z7420,Z788⟩,⟨(R Z1760 u106 106),(R (R (R Z5386 u90 90) u107 107) u117 117),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2649,Z6202,Z2649,Z2649⟩⟩,⟨⟨Z268,Z3827,(R Z6954 u40 40),Z268⟩,⟨(R u24 Z989 24),(R Z5022 u107 107),(R Z7613 u40 40),(R u24 Z989 24)⟩,⟨Z1908,(R Z5628 u117 117),Z1908,Z1908⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6410 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4156 u84 84) u107 107),Z7100,(R u65 Z424 65)⟩,⟨(R u56 (R u24 Z1197 24) 56),(R Z5136 u84 84),(R Z7824 u40 40),(R u56 (R u24 Z1197 24) 56)⟩,⟨(R u121 Z2126 121),(R Z5774 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z6636 u40 40),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z644,(R Z4407 u117 117),(R Z7254 u28 28),Z644⟩,⟨(R u126 Z1541 126),Z5266,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2481,Z6008,Z2481,Z2481⟩,⟨Z3428,Z6749,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3671,(R Z6877 u40 40),(R u1 Z40 1)⟩,⟨(R u1 Z825 1),(R Z4715 u117 117),(R Z7464 u44 44),(R u1 Z825 1)⟩,⟨Z1790,(R (R Z5413 u90 90) u117 117),Z1790,Z1790⟩,⟨(R u56 Z2671 56),Z6248,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u7 Z302 7),Z3873,Z6981,(R u7 Z302 7)⟩,⟨(R Z1073 u117 117),(R Z5059 u84 84),(R Z7668 u40 40),(R Z1073 u117 117)⟩,⟨Z1956,(R Z5670 u106 106),Z1956,Z1956⟩,⟨(R u121 Z2950 121),Z6460,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4199,Z7149,(R (R Z491 u90 90) u106 106)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5161 u84 84) u107 107) u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u76 Z2288 76),(R (R Z5812 u107 107) u117 117),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u63 Z3228 63),Z6672,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z680,Z4448,(R Z7286 u40 40),Z680⟩,⟨(R u91 Z1591 91),Z5292,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2504,Z6048,Z2504,Z2504⟩,⟨Z3471,(R Z6774 u40 40),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z88,Z3737,Z6895,Z88⟩,⟨Z877,(R Z4928 u107 107),Z7494,Z877⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5552 u107 107),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2706,(R Z6310 u28 28),Z2706,Z2706⟩⟩,⟨⟨(R u71 Z325 71),(R Z3935 u106 106),Z7020,(R u71 Z325 71)⟩,⟨(R Z1123 u88 88),(R (R (R Z5079 u84 84) u90 90) u107 107),(R Z7747 u28 28),(R Z1123 u88 88)⟩,⟨Z1977,Z5700,Z1977,Z1977⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6550 u28 28) u40 40),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4263 u90 90),Z7173,(R u76 Z580 76)⟩,⟨(R u91 Z1390 91),(R Z5195 u90 90),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2344,(R Z5864 u117 117),Z2344,Z2344⟩,⟨Z3321,Z6704,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z710 7),Z4523,Z7329,(R u7 Z710 7)⟩,⟨Z1659,(R (R Z5343 u90 90) u107 107),Z1659,Z1659⟩,⟨(R Z2581 u54 54),Z6094,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3524,Z6794,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3596,(R Z6824 u40 40),(R u1 Z12 1)⟩,⟨Z761,(R (R Z4607 u107 107) u117 117),Z7396,Z761⟩,⟨Z1724,(R (R Z5369 u90 90) u117 117),Z1724,Z1724⟩,⟨Z2629,Z6166,Z2629,Z2629⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3786,Z6929,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u91 Z958 91),Z4989,(R Z7591 u28 28),(R u91 Z958 91)⟩,⟨Z1867,(R Z5609 u106 106),Z1867,Z1867⟩,⟨(R u56 Z2828 56),(R Z6364 u28 28),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4123 u84 84),(R Z7063 u40 40),(R u71 Z367 71)⟩,⟨(R u71 Z1172 71),(R Z5121 u84 84),(R Z7778 u44 44),(R u71 Z1172 71)⟩,⟨Z2069,(R (R Z5756 u106 106) u107 107),Z2069,Z2069⟩,⟨Z3105,Z6600,Z3105,Z3105⟩⟩,⟨⟨Z609,Z4371,(R Z7217 u28 28),Z609⟩,⟨Z1484,Z5242,Z1484,Z1484⟩,⟨Z2431,Z5978,Z2431,Z2431⟩,⟨Z3382,Z6733,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3645,(R Z6859 u44 44),(R u65 Z28 65)⟩,⟨(R u76 Z797 76),Z4666,Z7433,(R u76 Z797 76)⟩,⟨(R Z1764 u106 106),(R Z5392 u90 90),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2657,(R Z6213 u40 40),Z2657,Z2657⟩⟩,⟨⟨Z287,Z3833,Z6964,Z287⟩,⟨Z1034,Z5029,(R Z7624 u40 40),Z1034⟩,⟨(R Z1922 u117 117),(R Z5634 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64),Z6420,(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4168 u84 84),Z7105,(R u65 Z431 65)⟩,⟨(R u56 (R u24 Z1202 24) 56),(R Z5143 u84 84),(R Z7829 u44 44),(R u56 (R u24 Z1202 24) 56)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5781 u106 106),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u126 Z3199 126),Z6644,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z650,Z4415,(R Z7261 u44 44),Z650⟩,⟨Z1553,(R (R Z5273 u106 106) u117 117),Z1553,Z1553⟩,⟨Z2487,(R Z6016 u44 44),Z2487,Z2487⟩,⟨Z3445,Z6756,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3707,Z6882,(R u1 Z45 1)⟩,⟨(R u65 Z840 65),(R Z4907 u84 84),(R Z7469 u40 40),(R u65 Z840 65)⟩,⟨(R Z1813 u107 107),Z5514,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2675,Z6266,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z308 7),Z3877,(R (R Z6996 u28 28) u40 40),(R u7 Z308 7)⟩,⟨(R u24 Z1077 24),(R (R Z5063 u84 84) u106 106),(R Z7684 u44 44),(R u24 Z1077 24)⟩,⟨Z1962,(R Z5675 u107 107),Z1962,Z1962⟩,⟨(R u121 Z2954 121),(R Z6476 u40 40),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R Z4219 u107 107),Z7155,(R (R Z518 u12 12) u27 27)⟩,⟨(R u91 Z1372 91),(R (R Z5168 u84 84) u117 117),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2310,(R Z5824 u117 117),Z2310,Z2310⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6680 u40 40),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z686,(R Z4455 u117 117),Z7290,Z686⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5298,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),(R Z6062 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3498,Z6780,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3754,Z6899,(R u7 (R u1 Z101 1) 7)⟩,⟨Z897,(R Z4933 u117 117),Z7503,Z897⟩,⟨Z1848,(R Z5562 u117 117),Z1848,Z1848⟩,⟨(R (R Z2717 u84 84) u120 120),Z6321,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z329 71),Z4055,(R (R Z7027 u40 40) u44 44),(R u71 Z329 71)⟩,⟨Z1127,(R (R Z5083 u84 84) u90 90),(R Z7751 u28 28),Z1127⟩,⟨(R u7 Z1995 7),(R Z5712 u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6560 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4271 u90 90),Z7181,(R u76 Z584 76)⟩,⟨(R u91 (R u76 Z1426 76) 91),(R Z5200 u90 90),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨(R u126 Z2377 126),Z5898,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3325,Z6712,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z719 7),Z4548,(R Z7354 u28 28),(R u7 Z719 7)⟩,⟨(R u1 Z1677 1),(R (R Z5348 u90 90) u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2589,Z6108,Z2589,Z2589⟩,⟨Z3545,Z6800,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3610,(R Z6840 u28 28),(R u1 Z16 1)⟩,⟨Z774,Z4621,Z7402,Z774⟩,⟨Z1735,(R (R Z5375 u90 90) u106 106),Z1735,Z1735⟩,⟨Z2640,Z6176,Z2640,Z2640⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3801,Z6939,(R u71 (R u65 Z221 65) 71)⟩,⟨Z973,(R Z5003 u107 107),(R Z7595 u28 28),Z973⟩,⟨Z1885,(R Z5617 u107 107),Z1885,Z1885⟩,⟨(R u63 (R u56 Z2834 56) 63),Z6380,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4135 u84 84),(R Z7077 u40 40),(R u1 Z392 1)⟩,⟨(R u24 Z1183 24),(R Z5127 u84 84),(R Z7799 u44 44),(R u24 Z1183 24)⟩,⟨(R Z2079 u120 120),(R Z5762 u106 106),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3117,(R Z6614 u44 44),Z3117,Z3117⟩⟩,⟨⟨Z621,(R Z4386 u107 107),Z7224,Z621⟩,⟨Z1495,(R Z5249 u107 107),Z1495,Z1495⟩,⟨(R Z2451 u127 127),(R Z5992 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3388,Z6741,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3653,Z6867,(R u65 Z32 65)⟩,⟨(R u76 Z803 76),(R Z4679 u117 117),(R (R Z7449 u28 28) u44 44),(R u76 Z803 76)⟩,⟨Z1768,(R Z5398 u90 90),Z1768,Z1768⟩,⟨Z2662,(R Z6220 u44 44),Z2662,Z2662⟩⟩,⟨⟨Z291,Z3859,Z6968,Z291⟩,⟨Z1046,Z5036,(R Z7629 u44 44),Z1046⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5645,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2939 57),(R Z6430 u40 40),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z450,(R (R Z4174 u84 84) u117 117),(R Z7130 u28 28),Z450⟩,⟨(R u57 Z1244 57),(R (R Z5150 u84 84) u106 106),(R (R Z7843 u40 40) u44 44),(R u57 Z1244 57)⟩,⟨Z2204,(R (R Z5792 u107 107) u117 117),Z2204,Z2204⟩,⟨(R u126 Z3203 126),(R Z6654 u40 40),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z654,(R Z4430 u106 106),Z7269,Z654⟩,⟨(R u63 Z1563 63),(R Z5279 u107 107),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2491,Z6022,Z2491,Z2491⟩,⟨Z3451,Z6761,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3713,Z6886,(R u65 Z65 65)⟩,⟨(R u65 Z849 65),(R Z4913 u84 84),(R (R Z7479 u40 40) u44 44),(R u65 Z849 65)⟩,⟨(R Z1817 u107 107),Z5525,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u56 Z2679 56),(R Z6276 u40 40),(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨(R u7 Z316 7),Z3881,Z7002,(R u7 Z316 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5067 u84 84),(R (R Z7736 u28 28) u40 40),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1968,(R Z5683 u117 117),Z1968,Z1968⟩,⟨(R u121 Z2958 121),Z6488,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u91 Z531 91),Z4232,Z7161,(R u91 Z531 91)⟩,⟨(R u91 Z1376 91),(R (R Z5174 u84 84) u117 117),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5833 u117 117),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u126 Z3302 126),(R Z6686 u40 40),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z699,Z4470,Z7298,Z699⟩,⟨Z1644,(R Z5308 u117 117),Z1644,Z1644⟩,⟨(R u57 Z2525 57),Z6074,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3505,Z6785,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3759,Z6905,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z913 u84 84),(R Z4944 u90 90),(R (R Z7527 u28 28) u44 44),(R Z913 u84 84)⟩,⟨Z1853,(R Z5568 u117 117),Z1853,Z1853⟩,⟨Z2738,(R Z6332 u40 40),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z333 71),Z4071,(R Z7031 u44 44),(R u71 Z333 71)⟩,⟨(R u24 (R u7 Z1135 7) 24),(R Z5103 u84 84),(R Z7757 u28 28),(R u24 (R u7 Z1135 7) 24)⟩,⟨(R u71 Z2010 71),(R (R Z5721 u107 107) u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3021 57),(R Z6568 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4279 u90 90) u107 107),(R Z7192 u28 28),(R u76 Z588 76)⟩,⟨Z1447,Z5222,Z1447,Z1447⟩,⟨(R u126 Z2390 126),Z5950,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3341,Z6716,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z725 7),(R Z4567 u106 106),(R Z7359 u28 28),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),(R (R Z5354 u90 90) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2599,Z6118,Z2599,Z2599⟩,⟨Z3550,Z6809,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3616,(R (R Z6844 u28 28) u44 44),(R u65 Z20 65)⟩,⟨Z782,(R Z4636 u117 117),Z7415,Z782⟩,⟨Z1751,(R (R Z5380 u90 90) u106 106),Z1751,Z1751⟩,⟨Z2645,Z6188,Z2645,Z2645⟩⟩,⟨⟨Z247,Z3808,Z6945,Z247⟩,⟨Z980,(R Z5015 u106 106),(R Z7607 u40 40),Z980⟩,⟨Z1895,(R Z5623 u107 107),Z1895,Z1895⟩,⟨(R u63 Z2842 63),Z6392,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4142 u84 84),(R Z7090 u40 40),(R u1 Z405 1)⟩,⟨(R u56 (R u24 Z1191 24) 56),(R Z5131 u84 84),(R Z7809 u40 40),(R u56 (R u24 Z1191 24) 56)⟩,⟨Z2083,(R Z5768 u106 106),Z2083,Z2083⟩,⟨Z3121,Z6628,Z3121,Z3121⟩⟩,⟨⟨Z631,Z4394,(R Z7250 u28 28),Z631⟩,⟨Z1499,Z5256,Z1499,Z1499⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),Z6000,(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3422,Z6745,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,Z6871,(R u1 Z36 1)⟩,⟨(R u1 Z817 1),(R Z4695 u117 117),(R Z7456 u40 40),(R u1 Z817 1)⟩,⟨Z1779,(R (R Z5404 u90 90) u117 117),Z1779,Z1779⟩,⟨Z2666,Z6232,Z2666,Z2666⟩⟩,⟨⟨Z295,Z3863,Z6975,Z295⟩,⟨Z1054,Z5045,(R Z7649 u28 28),Z1054⟩,⟨Z1952,(R (R Z5663 u106 106) u107 107),Z1952,Z1952⟩,⟨(R u57 Z2946 57),Z6442,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4184 u84 84),Z7138,(R Z461 u12 12)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5157 u84 84) u107 107),(R Z7849 u44 44),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2212 u44 44),(R (R Z5803 u107 107) u117 117),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3207 126),Z6661,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4439,(R Z7278 u40 40),(R (R Z676 u30 30) u46 46)⟩,⟨Z1581,Z5286,Z1581,Z1581⟩,⟨Z2500,Z6030,Z2500,Z2500⟩,⟨Z3456,Z6767,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3719,(R Z6891 u28 28),(R u65 Z69 65)⟩,⟨(R u65 Z856 65),(R Z4919 u84 84),(R Z7483 u44 44),(R u65 Z856 65)⟩,⟨Z1828,Z5540,Z1828,Z1828⟩,⟨Z2690,Z6292,Z2690,Z2690⟩⟩,⟨⟨(R u71 Z320 71),Z3885,(R Z7012 u44 44),(R u71 Z320 71)⟩,⟨Z1110,(R (R Z5075 u84 84) u90 90),(R (R Z7743 u28 28) u40 40),Z1110⟩,⟨Z1973,(R Z5689 u117 117),Z1973,Z1973⟩,⟨(R u121 Z2962 121),(R Z6542 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z576 76),Z4245,(R Z7166 u40 40),(R u76 Z576 76)⟩,⟨(R u91 Z1384 91),(R Z5181 u84 84),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2334,Z5845,Z2334,Z2334⟩,⟨Z3317,(R Z6694 u44 44),Z3317,Z3317⟩⟩,⟨⟨Z703,Z4490,(R Z7322 u28 28),Z703⟩,⟨Z1655,(R Z5338 u90 90),Z1655,Z1655⟩,⟨(R u121 Z2547 121),(R Z6084 u40 40),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3517,(R Z6789 u44 44),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3764,(R Z6913 u44 44),(R Z162 u12 12)⟩,⟨Z917,Z4968,(R Z7548 u44 44),Z917⟩,⟨Z1857,Z5579,Z1857,Z1857⟩,⟨(R (R Z2744 u54 54) u61 61),Z6340,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u24 (R u7 Z337 7) 24),(R Z4086 u107 107),Z7045,(R u24 (R u7 Z337 7) 24)⟩,⟨(R u7 Z1143 7),(R Z5110 u84 84),(R (R Z7762 u28 28) u40 40),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),(R Z5734 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3046 121),(R Z6582 u40 40),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4291 u90 90),(R Z7197 u40 40),(R u76 Z592 76)⟩,⟨Z1464,(R Z5231 u117 117),Z1464,Z1464⟩,⟨(R u63 Z2404 63),Z5960,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3355,(R Z6721 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z740 71),(R Z4582 u106 106),(R Z7372 u40 40),(R u71 Z740 71)⟩,⟨(R u65 Z1701 65),(R (R Z5359 u90 90) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2608,(R Z6132 u28 28),Z2608,Z2608⟩,⟨Z3568,(R Z6813 u40 40),Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3593,Z6820,(R u1 Z7 1)⟩,⟨(R u71 Z749 71),(R Z4594 u107 107),(R (R Z7388 u40 40) u44 44),(R u71 Z749 71)⟩,⟨Z1714,(R Z5366 u90 90),Z1714,Z1714⟩,⟨Z2619,(R Z6154 u44 44),Z2619,Z2619⟩⟩,⟨⟨(R u76 Z185 76),Z3782,Z6923,(R u76 Z185 76)⟩,⟨(R Z941 u27 27),Z4979,(R Z7588 u28 28),(R Z941 u27 27)⟩,⟨Z1863,(R Z5604 u117 117),Z1863,Z1863⟩,⟨Z2825,Z6352,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z362 71),Z4116,Z7051,(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),(R (R Z5118 u84 84) u107 107),(R Z7767 u28 28),(R u71 Z1167 71)⟩,⟨Z2057,(R (R Z5753 u106 106) u107 107),Z2057,Z2057⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6594,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u76 Z597 76),(R Z4306 u90 90),(R Z7210 u40 40),(R u76 Z597 76)⟩,⟨Z1475,Z5239,Z1475,Z1475⟩,⟨(R u63 Z2417 63),Z5972,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3375,(R Z6727 u44 44),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3635,(R Z6851 u40 40),(R u65 Z25 65)⟩,⟨(R u76 Z790 76),Z4654,Z7421,(R u76 Z790 76)⟩,⟨Z1761,(R (R Z5388 u90 90) u107 107),Z1761,Z1761⟩,⟨Z2651,Z6204,Z2651,Z2651⟩⟩,⟨⟨Z269,Z3828,(R Z6955 u44 44),Z269⟩,⟨(R Z994 u28 28),(R Z5023 u107 107),(R Z7614 u44 44),(R Z994 u28 28)⟩,⟨Z1919,Z5630,Z1919,Z1919⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6412 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4158 u84 84),(R Z7102 u40 40),(R u65 Z427 65)⟩,⟨(R u24 Z1199 24),(R (R Z5138 u84 84) u106 106),(R Z7826 u40 40),(R u24 Z1199 24)⟩,⟨(R u121 Z2128 121),(R (R Z5775 u106 106) u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3195 126),(R Z6638 u44 44),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z646,(R Z4408 u117 117),(R Z7255 u28 28),Z646⟩,⟨(R u126 Z1542 126),(R (R Z5268 u106 106) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2482,(R Z6010 u40 40),Z2482,Z2482⟩,⟨Z3430,Z6750,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3672,(R Z6878 u44 44),(R u1 Z41 1)⟩,⟨(R u1 Z827 1),(R Z4716 u117 117),Z7465,(R u1 Z827 1)⟩,⟨Z1791,Z5509,Z1791,Z1791⟩,⟨(R u56 Z2672 56),(R Z6256 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u7 Z304 7),Z3874,(R Z6993 u28 28),(R u7 Z304 7)⟩,⟨(R Z1074 u117 117),(R Z5060 u84 84),(R Z7669 u44 44),(R Z1074 u117 117)⟩,⟨Z1957,(R Z5672 u107 107),Z1957,Z1957⟩,⟨(R u121 Z2951 121),Z6464,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z493,Z4203,Z7152,Z493⟩,⟨(R Z1312 u28 28),(R (R Z5163 u84 84) u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2289 u106 106) u107 107),Z5817,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R u63 Z3229 63),(R (R Z6674 u40 40) u44 44),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z681,Z4450,(R Z7287 u44 44),Z681⟩,⟨(R Z1603 u127 127),Z5293,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2505,Z6049,Z2505,Z2505⟩,⟨Z3472,(R Z6775 u44 44),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3738,(R Z6896 u40 40),(R u7 (R u1 Z89 1) 7)⟩,⟨Z879,Z4930,(R Z7496 u40 40),Z879⟩,⟨Z1845,(R Z5557 u107 107),Z1845,Z1845⟩,⟨(R Z2713 u120 120),(R Z6312 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z3939 u107 107),(R Z7023 u44 44),(R u71 Z326 71)⟩,⟨(R Z1124 u88 88),(R (R Z5080 u84 84) u90 90),(R Z7748 u28 28),(R Z1124 u88 88)⟩,⟨(R u7 Z1990 7),(R Z5703 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6552 u28 28) u40 40),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4264 u90 90),(R Z7178 u28 28),(R u76 Z581 76)⟩,⟨(R u91 Z1391 91),(R Z5196 u90 90),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2345,Z5874,Z2345,Z2345⟩,⟨Z3322,Z6705,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z713 7),Z4527,Z7336,(R u7 Z713 7)⟩,⟨(R u1 Z1663 1),(R Z5344 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2582 u54 54),Z6100,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3527,(R Z6796 u28 28),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3606,Z6826,(R u1 Z13 1)⟩,⟨Z762,(R Z4614 u107 107),Z7398,Z762⟩,⟨Z1726,(R Z5371 u90 90),Z1726,Z1726⟩,⟨Z2632,Z6168,Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3787,Z6931,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u91 Z961 91),(R Z4993 u107 107),(R (R Z7592 u28 28) u40 40),(R u91 Z961 91)⟩,⟨Z1868,(R Z5610 u106 106),Z1868,Z1868⟩,⟨(R u63 (R u56 Z2830 56) 63),Z6368,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4124 u84 84),Z7065,(R u71 Z369 71)⟩,⟨(R u71 Z1174 71),(R Z5122 u84 84),(R Z7782 u40 40),(R u71 Z1174 71)⟩,⟨Z2071,(R (R (R Z5757 u106 106) u107 107) u117 117),Z2071,Z2071⟩,⟨Z3114,Z6602,Z3114,Z3114⟩⟩,⟨⟨Z615,Z4375,Z7219,Z615⟩,⟨Z1485,(R Z5243 u117 117),Z1485,Z1485⟩,⟨(R (R Z2448 u107 107) u127 127),Z5980,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3384,Z6735,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3647,Z6860,(R u65 Z29 65)⟩,⟨Z798,Z4667,(R Z7445 u28 28),Z798⟩,⟨Z1765,(R (R Z5393 u90 90) u117 117),Z1765,Z1765⟩,⟨Z2658,(R Z6214 u40 40),Z2658,Z2658⟩⟩,⟨⟨Z288,Z3835,Z6965,Z288⟩,⟨Z1038,Z5030,(R Z7625 u40 40),Z1038⟩,⟨(R Z1923 u117 117),Z5636,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2933 57),Z6422,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z436,(R Z4170 u84 84),(R Z7113 u40 40),Z436⟩,⟨(R u24 Z1203 24),(R Z5146 u84 84),Z7832,(R u24 Z1203 24)⟩,⟨(R Z2161 u46 46),(R (R Z5784 u106 106) u117 117),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3200 126),Z6646,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z651,Z4416,Z7263,Z651⟩,⟨Z1555,(R Z5275 u106 106),Z1555,Z1555⟩,⟨Z2488,Z6017,Z2488,Z2488⟩,⟨Z3446,Z6758,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3708,Z6883,(R u65 Z62 65)⟩,⟨(R u65 Z843 65),(R Z4909 u84 84),(R Z7470 u44 44),(R u65 Z843 65)⟩,⟨Z1814,(R Z5517 u117 117),Z1814,Z1814⟩,⟨Z2676,Z6268,Z2676,Z2676⟩⟩,⟨⟨(R u7 Z309 7),Z3878,(R Z6998 u28 28),(R u7 Z309 7)⟩,⟨(R u24 Z1079 24),(R (R Z5064 u84 84) u107 107),(R Z7733 u28 28),(R u24 Z1079 24)⟩,⟨Z1963,(R (R Z5676 u107 107) u117 117),Z1963,Z1963⟩,⟨(R u121 Z2955 121),(R Z6478 u44 44),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z519 u27 27),Z4226,Z7156,(R Z519 u27 27)⟩,⟨(R u91 Z1373 91),(R Z5170 u84 84),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2313,Z5826,Z2313,Z2313⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6682 u40 40),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z687,Z4462,Z7292,Z687⟩,⟨Z1635,Z5301,Z1635,Z1635⟩,⟨(R u57 Z2512 57),(R Z6064 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3500,Z6781,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3756,Z6900,(R u71 (R u65 Z115 65) 71)⟩,⟨Z909,Z4935,(R Z7523 u28 28),Z909⟩,⟨Z1849,Z5564,Z1849,Z1849⟩,⟨(R (R Z2718 u84 84) u120 120),Z6324,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4056,(R Z7028 u40 40),(R u71 Z330 71)⟩,⟨(R Z1128 u88 88),(R (R (R Z5084 u84 84) u90 90) u117 117),(R Z7752 u28 28),(R Z1128 u88 88)⟩,⟨(R u7 Z1996 7),(R (R Z5713 u106 106) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3018,(R Z6562 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4274 u90 90) u106 106),(R Z7184 u44 44),(R u76 Z585 76)⟩,⟨(R u91 Z1427 91),(R Z5201 u90 90),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u126 Z2382 126),Z5906,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3326,Z6713,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4554 u106 106) u107 107),(R Z7355 u28 28),(R u7 Z720 7)⟩,⟨(R u1 Z1678 1),(R Z5350 u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2590,Z6110,Z2590,Z2590⟩,⟨Z3546,(R Z6802 u44 44),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3611,(R Z6841 u28 28),(R u1 Z17 1)⟩,⟨Z778,Z4623,Z7404,Z778⟩,⟨Z1741,(R (R Z5376 u90 90) u106 106),Z1741,Z1741⟩,⟨Z2642,Z6180,Z2642,Z2642⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3803,(R Z6941 u40 40),(R u71 (R u65 Z231 65) 71)⟩,⟨Z974,Z5007,(R Z7596 u28 28),Z974⟩,⟨Z1888,(R Z5618 u107 107),Z1888,Z1888⟩,⟨(R u63 Z2836 63),(R Z6382 u40 40),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4136 u84 84),Z7079,(R u1 Z398 1)⟩,⟨(R u24 Z1184 24),(R (R Z5128 u84 84) u106 106),(R Z7803 u40 40),(R u24 Z1184 24)⟩,⟨(R Z2080 u120 120),(R Z5763 u106 106),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3118,(R Z6616 u44 44),Z3118,Z3118⟩⟩,⟨⟨Z623,(R Z4387 u107 107),(R Z7233 u40 40),Z623⟩,⟨Z1496,Z5251,Z1496,Z1496⟩,⟨(R (R Z2452 u107 107) u127 127),Z5994,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3390,Z6742,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3656,Z6868,(R u65 Z33 65)⟩,⟨Z808,(R Z4680 u117 117),(R Z7450 u28 28),Z808⟩,⟨Z1770,(R (R Z5399 u90 90) u117 117),Z1770,Z1770⟩,⟨Z2663,Z6224,Z2663,Z2663⟩⟩,⟨⟨Z292,Z3860,Z6969,Z292⟩,⟨Z1047,Z5037,Z7630,Z1047⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5648 u117 117),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2940 57),(R Z6432 u40 40),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z457,(R (R Z4176 u84 84) u117 117),(R (R Z7132 u28 28) u40 40),Z457⟩,⟨(R u57 Z1245 57),(R (R Z5151 u84 84) u106 106),(R (R Z7844 u40 40) u44 44),(R u57 Z1245 57)⟩,⟨Z2207,(R Z5794 u107 107),Z2207,Z2207⟩,⟨(R u126 Z3204 126),(R Z6656 u40 40),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z657,(R Z4431 u106 106),(R Z7273 u40 40),Z657⟩,⟨(R u63 Z1569 63),(R (R Z5281 u107 107) u117 117),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2495,Z6024,Z2495,Z2495⟩,⟨Z3452,Z6762,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3715,Z6887,(R u65 Z66 65)⟩,⟨(R u65 Z851 65),(R Z4914 u84 84),(R Z7480 u40 40),(R u65 Z851 65)⟩,⟨Z1818,Z5530,Z1818,Z1818⟩,⟨(R u56 Z2683 56),(R Z6280 u44 44),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u7 Z317 7),Z3882,Z7003,(R u7 Z317 7)⟩,⟨Z1107,(R Z5068 u84 84),(R (R Z7737 u28 28) u44 44),Z1107⟩,⟨Z1969,Z5685,Z1969,Z1969⟩,⟨(R u121 Z2959 121),Z6492,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z573 76),Z4236,(R (R Z7163 u40 40) u44 44),(R u76 Z573 76)⟩,⟨(R u91 Z1378 91),(R Z5176 u84 84),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5839 u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u126 Z3303 126),(R Z6688 u40 40),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z700,(R Z4474 u106 106),Z7300,Z700⟩,⟨Z1651,(R Z5328 u90 90),Z1651,Z1651⟩,⟨(R u121 Z2535 121),Z6076,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3509,Z6786,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z141,Z3760,Z6909,Z141⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4946 u90 90),(R Z7529 u28 28),(R (R Z914 u84 84) u90 90)⟩,⟨Z1854,Z5570,Z1854,Z1854⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6334 u44 44),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z334,Z4078,Z7038,Z334⟩,⟨(R u24 (R u7 Z1137 7) 24),(R (R Z5106 u84 84) u107 107),(R (R (R Z7759 u28 28) u40 40) u44 44),(R u24 (R u7 Z1137 7) 24)⟩,⟨(R u71 Z2012 71),(R Z5723 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6572,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4283 u90 90),Z7193,(R u76 Z589 76)⟩,⟨Z1458,Z5223,Z1458,Z1458⟩,⟨(R u126 Z2394 126),Z5954,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3351,Z6717,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z733 71),(R Z4571 u106 106),Z7363,(R u71 Z733 71)⟩,⟨(R u65 Z1695 65),(R Z5355 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2602,Z6120,Z2602,Z2602⟩,⟨Z3563,Z6810,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,(R Z6845 u28 28),(R u65 Z21 65)⟩,⟨(R Z783 u12 12),Z4641,Z7416,(R Z783 u12 12)⟩,⟨Z1754,(R (R Z5382 u90 90) u107 107),Z1754,Z1754⟩,⟨Z2646,(R Z6196 u28 28),Z2646,Z2646⟩⟩,⟨⟨Z262,Z3809,Z6946,Z262⟩,⟨(R u24 Z982 24),(R (R Z5017 u106 106) u117 117),(R Z7608 u44 44),(R u24 Z982 24)⟩,⟨Z1897,Z5625,Z1897,Z1897⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6394,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4147 u84 84),Z7092,(R u65 Z418 65)⟩,⟨(R u24 Z1193 24),(R Z5132 u84 84),(R Z7812 u44 44),(R u24 Z1193 24)⟩,⟨(R u57 Z2086 57),(R Z5769 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3123,Z6632,Z3123,Z3123⟩⟩,⟨⟨Z632,Z4399,(R Z7251 u28 28),Z632⟩,⟨(R u126 Z1530 126),Z5261,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6002,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3424,Z6746,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3666,(R (R Z6874 u40 40) u44 44),(R u1 Z37 1)⟩,⟨(R u1 Z819 1),Z4702,Z7459,(R u1 Z819 1)⟩,⟨Z1782,(R Z5406 u90 90),Z1782,Z1782⟩,⟨(R u56 Z2667 56),Z6236,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨Z296,Z3864,Z6976,Z296⟩,⟨Z1060,(R Z5047 u117 117),(R Z7650 u28 28),Z1060⟩,⟨Z1953,(R Z5666 u106 106),Z1953,Z1953⟩,⟨(R u57 Z2947 57),Z6444,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4190 u90 90),Z7145,(R Z462 u12 12)⟩,⟨(R u121 Z1279 121),(R (R Z5158 u84 84) u107 107),(R Z7850 u44 44),(R u121 Z1279 121)⟩,⟨Z2285,(R Z5805 u107 107),Z2285,Z2285⟩,⟨(R u126 Z3208 126),Z6664,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4442,(R (R Z7283 u40 40) u44 44),(R (R Z677 u30 30) u46 46)⟩,⟨Z1582,Z5287,Z1582,Z1582⟩,⟨Z2501,Z6032,Z2501,Z2501⟩,⟨Z3458,(R Z6769 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3722,Z6892,(R u65 Z70 65)⟩,⟨Z859,(R Z4921 u90 90),(R Z7484 u44 44),Z859⟩,⟨Z1834,(R Z5545 u106 106),Z1834,Z1834⟩,⟨Z2694,Z6296,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z321 71),(R Z3903 u84 84),Z7016,(R u71 Z321 71)⟩,⟨Z1112,(R (R Z5076 u84 84) u90 90),(R (R Z7744 u28 28) u44 44),Z1112⟩,⟨Z1974,Z5691,Z1974,Z1974⟩,⟨(R u121 Z2963 121),(R Z6544 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z577 76),Z4247,(R Z7167 u44 44),(R u76 Z577 76)⟩,⟨(R u91 Z1387 91),(R (R Z5183 u84 84) u117 117),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2336,(R Z5848 u117 117),Z2336,Z2336⟩,⟨Z3318,(R Z6698 u44 44),Z3318,Z3318⟩⟩,⟨⟨Z704,Z4506,Z7325,Z704⟩,⟨(R Z1656 u88 88),(R Z5340 u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u121 Z2548 121),(R Z6086 u44 44),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3519,Z6790,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3775,Z6914,(R Z163 u12 12)⟩,⟨Z921,Z4971,(R (R Z7557 u40 40) u44 44),Z921⟩,⟨Z1859,(R Z5582 u117 117),Z1859,Z1859⟩,⟨(R u126 Z2815 126),Z6342,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4087 u107 107),Z7046,(R u7 Z339 7)⟩,⟨(R u7 Z1145 7),(R (R Z5111 u84 84) u117 117),(R (R Z7763 u28 28) u44 44),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),Z5736,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z6584 u40 40),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4292 u90 90),(R Z7198 u44 44),(R u76 Z593 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5233,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u63 Z2407 63),Z5962,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3357,Z6723,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z742 71),(R Z4583 u106 106),Z7377,(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),(R Z5361 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2610,Z6134,Z2610,Z2610⟩,⟨Z3569,(R Z6814 u44 44),Z3569,Z3569⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39543 ok39543)
