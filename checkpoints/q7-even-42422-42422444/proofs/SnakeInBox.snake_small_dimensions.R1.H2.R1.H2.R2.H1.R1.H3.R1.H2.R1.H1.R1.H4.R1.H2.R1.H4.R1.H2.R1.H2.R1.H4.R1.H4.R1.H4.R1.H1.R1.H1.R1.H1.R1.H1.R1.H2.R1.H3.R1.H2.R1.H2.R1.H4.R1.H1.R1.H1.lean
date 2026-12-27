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
private def s27260 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136348502523915) (lf 57349) (lf 57349)) (node (lf 12953329823) (lf 136354743648356) (lf 12953329823) (lf 12953329823)) (node (lf 55530505150531) (lf 972878683977744396) (lf 55530505150531) (lf 55530505150531)) (lf 909415)) (node (node (lf 1188989884648439812) (lf 900819985864507399) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 837765199679471754) (lf 8412580088802280210486) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12175202411205714526218) (lf 6493992592248802672672) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 17181802684)) (node (node (lf 9731940489) (lf 125354795368476) (lf 9731940489) (lf 9731940489)) (node (lf 3691421747) (lf 918844282260521032) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151126) (lf 8781541985277836836906) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3277089)) (node (node (lf 972878685320429704) (lf 126455380754476) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12953559197) (lf 6494001586253917896712) (lf 12953559197) (lf 12953559197)) (lf 55531981545509) (lf 3244369))) (node (node (node (lf 1335429) (lf 85769020735499) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 9150404810258172526636) (lf 11208532131) (lf 11208532131)) (node (lf 13490495621) (lf 7305658332095684329492) (lf 13490495621) (lf 13490495621)) (lf 958563)) (node (node (lf 80999653353768227677749252) (lf 102263910383674) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739125901) (lf 1116992771199778870) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886822541) (lf 7969876233336327274528) (lf 130305886822541) (lf 130305886822541)) (lf 3318163)) (node (node (lf 10403111059) (lf 7379517370382741323804) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578662) (lf 1117004865827684428) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136904298930377) (lf 8781541988576371720240) (lf 136904298930377) (lf 136904298930377)) (lf 3522861)) (node (node (lf 1286173) (lf 109963377180726) (lf 1286173) (lf 1286173)) (node (lf 96111964126363120197550110) (lf 972878683709308936) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 61029808365639) (lf 3457381))) (node (node (node (lf 2483101701) (lf 13690830855) (lf 2483101701) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 918834384642424884) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127007486189767) (lf 1044943975133790228) (lf 127007486189767) (lf 127007486189767)) (lf 8121147479)) (node (node (lf 385035) (lf 1008916277022687304) (lf 385035) (lf 385035)) (node (lf 4228259887) (lf 918836585679126586) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 855785095276511268) (lf 7449862223) (lf 7449862223)) (lf 3293453)) (node (node (lf 10256632915856606773254) (lf 8486367050803601473564) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651925158) (lf 1117019159478976598) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6376054815) (lf 127556906319946) (lf 6376054815) (lf 6376054815)) (lf 3391803)) (node (node (lf 846764701413228684) (lf 136351925076026) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 175926223028256) (lf 5534689831825006821388) (lf 175926223028256) (lf 175926223028256)) (lf 131407143526599) (lf 3359091))) (node (node (node (lf 13221666949) (lf 16644104312) (lf 13221666949) (lf 13221666949)) (node (lf 127005875298467) (lf 1008918473160097844) (lf 127005875298467) (lf 127005875298467)) (node (lf 119310502125765) (lf 855785094336987158) (lf 119310502125765) (lf 119310502125765)) (lf 206716307144792)) (node (node (lf 1695879) (lf 136348502523990) (lf 1695879) (lf 1695879)) (node (lf 16040452263) (lf 9150485886046581620800) (lf 16040452263) (lf 16040452263)) (node (lf 5839151123) (lf 882806693175001126) (lf 5839151123) (lf 5839151123)) (lf 3293463)) (node (node (lf 14563860617) (lf 8412724189696705167388) (lf 14563860617) (lf 14563860617)) (node (lf 1414164371814563866) (lf 5534689829625983565832) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 140752589668568) (lf 8191327255104513048646) (lf 140752589668568) (lf 140752589668568)) (lf 3293509)) (node (node (lf 12819112095) (lf 13690912844) (lf 12819112095) (lf 12819112095)) (node (lf 9445602264933595545760) (lf 6493929530858903093260) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 136355080093896) (lf 3416479)))) (node (node (node (node (lf 548869) (lf 819740903148535836) (lf 548869) (lf 548869)) (node (lf 15100813469) (lf 819749693805723692) (lf 15100813469) (lf 15100813469)) (node (lf 97926681079912863791333380) (lf 7969885229540465754124) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7449960527)) (node (node (lf 13490069641) (lf 918834384642424843) (lf 13490069641) (lf 13490069641)) (node (lf 24741897609229) (lf 900819986804178998) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893214411) (lf 7231916398394055458848) (lf 13893214411) (lf 13893214411)) (lf 210014640521278)) (node (node (lf 11879456905) (lf 774704901304713244) (lf 11879456905) (lf 11879456905)) (node (lf 12550856883) (lf 1117002666804428872) (lf 12550856883) (lf 12550856883)) (node (lf 53332287348809) (lf 891813893100847152) (lf 53332287348809) (lf 53332287348809)) (lf 3162407)) (node (node (lf 10404098780955983101962) (lf 12482723892) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 35738356244535) (lf 8191102041038283653128) (lf 35738356244535) (lf 35738356244535)) (lf 1603345245796859940) (lf 3490135))) (node (node (node (lf 1335431) (lf 11543085067) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 900814490588217388) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311429) (lf 7305703368091958116372) (lf 125907840311429) (lf 125907840311429)) (lf 679987)) (node (node (lf 95118293082253) (lf 900825483422728203) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577741) (lf 1035927976967716918) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062962225558880396) (lf 8191327234213792120864) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3547567)) (node (node (lf 1220629) (lf 8486322014807327686684) (lf 1220629) (lf 1220629)) (node (lf 105015777091751) (lf 9150593979034708475980) (lf 105015777091751) (lf 105015777091751)) (node (lf 1818826) (lf 972881985465417790) (lf 1818826) (lf 1818826)) (lf 3309873)) (node (node (lf 18143888187405) (lf 125356540198966) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691372703) (lf 7969849198544423469064) (lf 106115691372703) (lf 106115691372703)) (lf 13208400242012121219142) (lf 3457383))) (node (node (node (lf 4630618117) (lf 15033171975) (lf 4630618117) (lf 4630618117)) (node (lf 125355869642914) (lf 1035927976698888244) (lf 125355869642914) (lf 125355869642914)) (node (lf 1035941177416278150) (lf 6493992586751244533782) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 974903)) (node (node (lf 647215) (lf 1008918473160097803) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 1116994970223034426) (lf 7449468971) (lf 7449468971)) (node (lf 14966972615) (lf 127555698196516) (lf 14966972615) (lf 14966972615)) (lf 3244303)) (node (node (lf 84023517546408279781031942) (lf 8265042150715703230492) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653868811560468630) (lf 1117018059967381604) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 1071975470918910040) (lf 1843297) (lf 1843297)) (lf 3244351)) (node (node (lf 2214846491) (lf 123158187999296) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389105) (lf 6124985642184786214924) (lf 106115691389105) (lf 106115691389105)) (lf 131407143297191) (lf 3252619))) (node (node (node (lf 73735) (lf 1026915279751708683) (lf 73735) (lf 73735)) (node (lf 1035927981061849222) (lf 123151745466420) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119310502125705) (lf 1071957876451164182) (lf 119310502125705) (lf 119310502125705)) (lf 141303956185273)) (node (node (lf 7600842271574581133446) (lf 1117019160485757030) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4362477613) (lf 8486421113790339317824) (lf 4362477613) (lf 4362477613)) (node (lf 14497120404) (lf 999900283486847014) (lf 14497120404) (lf 14497120404)) (lf 3244315)) (node (node (lf 14563942549) (lf 8486529180390187106332) (lf 14563942549) (lf 14563942549)) (node (lf 105015911276699) (lf 7305577260705321746440) (lf 105015911276699) (lf 105015911276699)) (node (lf 1859683) (lf 1071984269159415896) (lf 1859683) (lf 1859683)) (lf 3227975)) (node (node (lf 14966579355) (lf 13691076684) (lf 14966579355) (lf 14966579355)) (node (lf 1597507) (lf 6493974566855176880140) (lf 1597507) (lf 1597507)) (lf 58830516477995) (lf 3539325)))) (node (node (node (node (lf 548875) (lf 900805692213133323) (lf 548875) (lf 548875)) (node (lf 15101075617) (lf 1116987273641361452) (lf 15101075617) (lf 15101075617)) (node (lf 13490495683) (lf 828747003763834900) (lf 13490495683) (lf 13490495683)) (lf 16040902862)) (node (node (lf 221195) (lf 1116992771199516683) (lf 221195) (lf 221195)) (node (lf 97318390292645) (lf 9150485880549023481910) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 855785095008075808) (lf 1679437) (lf 1679437)) (lf 17248821441)) (node (node (lf 1543675923) (lf 900805692213329948) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 9150593976835685220424) (lf 12550824083) (lf 12550824083)) (node (lf 1549291054346977352) (lf 127555698294832) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 3309863)) (node (node (lf 10671595675) (lf 704564) (lf 10671595675) (lf 10671595675)) (node (lf 4362592311) (lf 7305703361494888349704) (lf 4362592311) (lf 4362592311)) (lf 128108474179749) (lf 3178845))) (node (node (node (lf 1597579) (lf 12214255627) (lf 1597579) (lf 1597579)) (node (lf 15235113123) (lf 9150503889449974857772) (lf 15235113123) (lf 15235113123)) (node (lf 56630687899719) (lf 882806691967041556) (lf 56630687899719) (lf 56630687899719)) (lf 1859763)) (node (node (lf 112711552966797) (lf 1008911876090232843) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709976289488486564) (lf 8265006138411358617658) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 647239) (lf 828759099465662500) (lf 647239) (lf 647239)) (lf 3227913)) (node (node (lf 10537312403) (lf 8264979100320919928860) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669463) (lf 9150621000632472748108) (lf 135802102669463) (lf 135802102669463)) (node (lf 14899822746) (lf 891820490707484740) (lf 14899822746) (lf 14899822746)) (lf 3473717)) (node (node (lf 10478164980977407000588) (lf 105565599039546) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 864796144299327662) (lf 7969885227341442498568) (lf 864796144299327662) (lf 864796144299327662)) (lf 128108608643271) (lf 3457387))) (node (node (node (lf 9463472261) (lf 15301640199) (lf 9463472261) (lf 9463472261)) (node (lf 125355869642884) (lf 918839882200645684) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933166964805) (lf 828759098526138390) (lf 48933166964805) (lf 48933166964805)) (lf 16712130791)) (node (node (lf 1302673) (lf 1117004865827602443) (lf 1302673) (lf 1302673)) (node (lf 11879702699) (lf 1035930175990972474) (lf 11879702699) (lf 11879702699)) (node (lf 647241) (lf 828759099599880230) (lf 647241) (lf 647241)) (lf 3178773)) (node (node (lf 10805764245) (lf 9150485866255372320796) (lf 10805764245) (lf 10805764245)) (node (lf 16711688377) (lf 101165808132128) (lf 16711688377) (lf 16711688377)) (node (lf 6510338081) (lf 7969885257028256448574) (lf 6510338081) (lf 6510338081)) (lf 3408193)) (node (node (lf 2080595991) (lf 136352327729216) (lf 2080595991) (lf 2080595991)) (node (lf 141300197744801) (lf 7010429357724455305228) (lf 141300197744801) (lf 141300197744801)) (lf 9076870067985174806694) (lf 3449251))) (node (node (node (lf 1122439) (lf 105562444922932) (lf 1122439) (lf 1122439)) (node (lf 58827831877675) (lf 7527109351664846848054) (lf 58827831877675) (lf 58827831877675)) (node (lf 128106595131529) (lf 8781505945485701529622) (lf 128106595131529) (lf 128106595131529)) (lf 1153058410315186360)) (node (node (lf 3288473613) (lf 10469408796) (lf 3288473613) (lf 3288473613)) (node (lf 106114751766673) (lf 1026926274868330560) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232775721031) (lf 7969885243834116915238) (lf 52232775721031) (lf 52232775721031)) (lf 3391773)) (node (node (lf 12416458889) (lf 100067101294636) (lf 12416458889) (lf 12416458889)) (node (lf 855787295844221082) (lf 7305586267904576503816) (lf 855787295844221082) (lf 855787295844221082)) (lf 6778806307) (lf 3162443)) (node (node (lf 1318945) (lf 15435874390) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 828753600296828940) (lf 13356277955) (lf 13356277955)) (lf 1630361895557480490) (lf 3441023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026906483658555399) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 819749695953223724) (lf 2885984291) (lf 2885984291)) (node (lf 15369543875) (lf 8781370836397368541204) (lf 15369543875) (lf 15369543875)) (lf 131407076245678)) (node (node (lf 1269899) (lf 102263641784378) (lf 1269899) (lf 1269899)) (node (lf 103915460059301) (lf 918834386655871030) (lf 103915460059301) (lf 103915460059301)) (node (lf 6241755205) (lf 999900283084193824) (lf 6241755205) (lf 6241755205)) (lf 3195139)) (node (node (lf 1812127763) (lf 1035913683047710748) (lf 1812127763) (lf 1812127763)) (node (lf 11363716796102272647188) (lf 1117002666804592712) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1843417) (lf 1044939578966261808) (lf 1843417) (lf 1843417)) (lf 3244331)) (node (node (lf 102815008776339) (lf 868404) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228341815) (lf 8781442887394336833544) (lf 4228341815) (lf 4228341815)) (lf 1044961022799544484) (lf 3514795))) (node (node (node (lf 7158066364012550996100) (lf 13422362631) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 29140078338053) (lf 1026915280154820652) (lf 29140078338053) (lf 29140078338053)) (node (lf 98531217821735768226848774) (lf 7305793440084505690132) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 958517)) (node (node (lf 7527046286980775231620) (lf 1116998268757737479) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707709976289488437388) (lf 9150485882748046737466) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6375989323) (lf 7969786163542802956324) (lf 6375989323) (lf 6375989323)) (lf 3178765)) (node (node (lf 1286293) (lf 7527136358968959959068) (lf 1286293) (lf 1286293)) (node (lf 105015642742935) (lf 1117015860944044118) (lf 105015642742935) (lf 105015642742935)) (node (lf 1567305453124812828) (lf 972886383511928902) (lf 1567305453124812828) (lf 1567305453124812828)) (lf 3408183)) (node (node (lf 86322065875085) (lf 123157785346106) (lf 86322065875085) (lf 86322065875085)) (node (lf 860289795624386718) (lf 8191327221019652587528) (lf 860289795624386718) (lf 860289795624386718)) (lf 131407277777063) (lf 3375473))) (node (node (node (lf 10000375941) (lf 15436177510) (lf 10000375941) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 1116998268757737524) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166964745) (lf 7453277321781414592534) (lf 48933166964745) (lf 48933166964745)) (lf 2039929)) (node (node (lf 1433739) (lf 125353386082390) (lf 1433739) (lf 1433739)) (node (lf 11745452199) (lf 900825484362317888) (lf 11745452199) (lf 11745452199)) (node (lf 794697) (lf 7969786164642314584102) (lf 794697) (lf 794697)) (lf 3162391)) (node (node (lf 10805764233) (lf 9150503880653881835548) (lf 10805764233) (lf 10805764233)) (node (lf 34638576050203) (lf 1071964471306338372) (lf 34638576050203) (lf 34638576050203)) (node (lf 12986944728738600517664) (lf 7969885260326791331908) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3547567)) (node (node (lf 6375596055) (lf 125357748158536) (lf 6375596055) (lf 6375596055)) (node (lf 141300197695665) (lf 7969660049559096819724) (lf 141300197695665) (lf 141300197695665)) (lf 136904835899593) (lf 3187075))) (node (node (node (lf 1122313) (lf 136348502523956) (lf 1122313) (lf 1122313)) (node (lf 102815948431523) (lf 9150422830154240180278) (lf 102815948431523) (lf 102815948431523)) (node (lf 8560262138234951729288) (lf 8191327228716233981974) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 25502318684)) (node (node (lf 139273) (lf 109961632350236) (lf 139273) (lf 139273)) (node (lf 864788446912544912) (lf 1026926275271098432) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232641470487) (lf 7305703380186586021930) (lf 52232641470487) (lf 52232641470487)) (lf 3522845)) (node (node (lf 828750302433935496) (lf 112161729380396) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12953559227) (lf 7969714090555602108424) (lf 12953559227) (lf 12953559227)) (lf 15369789603) (lf 3457357)) (node (node (lf 87046201075363972919820304) (lf 15033253984) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15235342531) (lf 7969786150348663422988) (lf 15235342531) (lf 15235342531)) (lf 1957999) (lf 1105931))))) (node (node (node (node (node (lf 90117) (lf 10469212171) (lf 90117) (lf 90117)) (node (lf 15100813471) (lf 15435907174) (lf 15100813471) (lf 15100813471)) (node (lf 55530505183301) (lf 127555697999884) (lf 55530505183301) (lf 55530505183301)) (lf 7449927727)) (node (node (lf 1188989885118226438) (lf 900819990092513334) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1417261) (lf 864791191127326774) (lf 1417261) (lf 1417261)) (node (lf 99740291179273090748661770) (lf 828753601639006240) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7449862207)) (node (node (lf 10805715085) (lf 126454307012636) (lf 10805715085) (lf 10805715085)) (node (lf 3959857203) (lf 9150503904843137646664) (lf 3959857203) (lf 3959857203)) (node (lf 103367511405016791359471638) (lf 8781559999676346351658) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3326241)) (node (node (lf 972878685320413320) (lf 11543593004) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12684992669) (lf 828753600028393480) (lf 12684992669) (lf 12684992669)) (lf 1603345245797105732) (lf 3260753))) (node (node (node (lf 1597573) (lf 1116978478555529244) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 837764095804915756) (lf 11476967587) (lf 11476967587)) (node (lf 125907571875973) (lf 828759098391920660) (lf 125907571875973) (lf 125907571875973)) (lf 974947)) (node (node (lf 81000833945388945089052676) (lf 1116994971229945914) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 8412724203990356328502) (lf 97318390243469) (lf 97318390243469)) (node (lf 129756131049668) (lf 8781532972581023940640) (lf 129756131049668) (lf 129756131049668)) (lf 3350935)) (node (node (lf 12013723795) (lf 7527091322972686172188) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578646) (lf 8412724216084984234060) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101272265) (lf 1044953872617635888) (lf 15101272265) (lf 15101272265)) (lf 3178801)) (node (node (lf 18143888236565) (lf 112162400469046) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691405495) (lf 127555697967112) (lf 106115691405495) (lf 106115691405495)) (lf 56631493189671) (lf 3539301))) (node (node (node (lf 4630585349) (lf 13691314252) (lf 4630585349) (lf 4630585349)) (node (lf 125905692565667) (lf 100061329932340) (lf 125905692565667) (lf 125905692565667)) (node (lf 927851487757353094) (lf 8781541973183208931348) (lf 927851487757353094) (lf 927851487757353094)) (lf 8121147447)) (node (node (lf 385031) (lf 109958276907019) (lf 385031) (lf 385031)) (node (lf 7449485359) (lf 9150503897146556252218) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 891813892295540772) (lf 13893198023) (lf 13893198023)) (lf 3326221)) (node (node (lf 10256777031044682629126) (lf 864776897476165660) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076653869361651925142) (lf 1026943867457142880) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12913153249393488019486) (lf 1071967774337515594) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3440955)) (node (node (lf 846763051944411276) (lf 109964048269376) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 175926222913568) (lf 5682263784414951669772) (lf 175926222913568) (lf 175926222913568)) (lf 131407143526567) (lf 3391859))) (node (node (node (lf 13221798021) (lf 16643981323) (lf 13221798021) (lf 13221798021)) (node (lf 127005875364007) (lf 1026932871938015284) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595147973) (lf 891813891356016662) (lf 128106595147973) (lf 128106595147973)) (lf 141303956299961)) (node (node (lf 1433759) (lf 123152416636939) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 918839882871832640) (lf 16040583343) (lf 16040583343)) (node (lf 14564237461) (lf 891813892429758502) (lf 14564237461) (lf 14564237461)) (lf 3326231)) (node (node (lf 14564139159) (lf 8486511165991677591580) (lf 14564139159) (lf 14564139159)) (node (lf 1414162721943142426) (lf 5903624711100845686792) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123709958062240) (lf 1044953874094030918) (lf 123709958062240) (lf 123709958062240)) (lf 3342661)) (node (node (lf 14966595743) (lf 123158993305676) (lf 14966595743) (lf 14966595743)) (node (lf 9445602264933595480224) (lf 8781325796003048243212) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 136355080077512) (lf 3441021)))) (node (node (node (node (lf 155655) (lf 837755296490422283) (lf 155655) (lf 155655)) (node (lf 106113677893777) (lf 837764092583641132) (lf 106113677893777) (lf 106113677893777)) (node (lf 11953940559313576148996) (lf 8781541968785162420236) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7449960495)) (node (node (lf 900799099506311300) (lf 100064618528822) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055082509) (lf 8265042165009354391606) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980291) (lf 7305703374689027883040) (lf 13758980291) (lf 13758980291)) (lf 210014103650366)) (node (node (lf 11879587985) (lf 6715389547731715719196) (lf 11879587985) (lf 11879587985)) (node (lf 12282388643) (lf 8412724213885960978504) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769431) (lf 909828291610361904) (lf 66526963769431) (lf 66526963769431)) (lf 3211559)) (node (node (lf 10404224882845128286218) (lf 12885426228) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 35738356244527) (lf 828759097586614280) (lf 35738356244527) (lf 35738356244527)) (lf 128108474425541) (lf 3227993))) (node (node (node (lf 1597575) (lf 425991) (lf 1597575) (lf 1597575)) (node (lf 12013854883) (lf 9150485875051465343020) (lf 12013854883) (lf 12013854883)) (node (lf 15369543813) (lf 7969786154746709934100) (lf 15369543813) (lf 15369543813)) (lf 13651122103079349665842)) (node (node (lf 112711552868493) (lf 918839882200645643) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915460010125) (lf 9150620988537844842550) (lf 103915460010125) (lf 103915460010125)) (node (lf 129756131000460) (lf 8781623044573571514400) (lf 129756131000460) (lf 129756131000460)) (lf 3383707)) (node (node (lf 29139004465171) (lf 819740901202378780) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015777091735) (lf 8486529206778466173004) (lf 105015777091735) (lf 105015777091735)) (node (lf 1818778) (lf 999903583229689918) (lf 1818778) (lf 1818778)) (lf 3375413)) (node (node (lf 51129505521685) (lf 126456051843126) (lf 51129505521685) (lf 51129505521685)) (node (lf 105015911309487) (lf 7305793433487435923464) (lf 105015911309487) (lf 105015911309487)) (lf 13208400242012121219110) (lf 3359083))) (node (node (node (lf 2483200005) (lf 15033491552) (lf 2483200005) (lf 2483200005)) (node (lf 1026915284114751620) (lf 864793387331960884) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035941177349128326) (lf 6494001593950499291158) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 7986798679)) (node (node (lf 81605370723245044590002182) (lf 1026932871938015239) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 8412724206189379584058) (lf 4228243495) (lf 4228243495)) (node (lf 16040714439) (lf 1071957877390688292) (lf 16040714439) (lf 16040714439)) (lf 3260687)) (node (node (lf 12282159251) (lf 8412616103305648078876) (lf 12282159251) (lf 12282159251)) (node (lf 12953526455) (lf 1117019159479009382) (lf 12953526455) (lf 12953526455)) (node (lf 6510338141) (lf 127558248497246) (lf 6510338141) (lf 6510338141)) (lf 3309887)) (node (node (lf 2214846487) (lf 125357211287616) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389089) (lf 6272559594774731063308) (lf 106115691389089) (lf 106115691389089)) (lf 9076870068535266394310) (lf 3375481))) (node (node (node (lf 188423) (lf 100064618266676) (lf 188423) (lf 188423)) (node (lf 1035927981531652230) (lf 125351037157428) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128106595147913) (lf 7305766419586253045782) (lf 128106595147913) (lf 128106595147913)) (lf 141303956054201)) (node (node (lf 1187857) (lf 136347495776267) (lf 1187857) (lf 1187857)) (node (lf 4362477585) (lf 918839884214009920) (lf 4362477585) (lf 4362477585)) (node (lf 1605780) (lf 127555698212902) (lf 1605780) (lf 1605780)) (lf 3277083)) (node (node (lf 12416360585) (lf 1026906484061798428) (lf 12416360585) (lf 12416360585)) (node (lf 105015911211163) (lf 7969660047360073564168) (lf 105015911211163) (lf 105015911211163)) (lf 6913040483) (lf 3260743)) (node (node (lf 12819095703) (lf 136353133035596) (lf 12819095703) (lf 12819095703)) (node (lf 4765294659) (lf 828750301761896460) (lf 4765294659) (lf 4765294659)) (lf 1630363545429098570) (lf 3359103)))) (node (node (node (node (lf 286739) (lf 918820094950866972) (lf 286739) (lf 286739)) (node (lf 8265006124671624773776) (lf 6863008545114027376684) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125907571876035) (lf 828750302298767380) (lf 125907571876035) (lf 125907571876035)) (lf 16040902830)) (node (node (lf 352267) (lf 864793387331960843) (lf 352267) (lf 352267)) (node (lf 103915728511147) (lf 918834385313693750) (lf 103915728511147) (lf 103915728511147)) (node (lf 5167996997) (lf 891813892027105312) (lf 5167996997) (lf 5167996997)) (lf 141303889002688)) (node (node (lf 1812111379) (lf 918820090991247388) (lf 1812111379) (lf 1812111379)) (node (lf 29140480991253) (lf 1026930673317609544) (lf 29140480991253) (lf 29140480991253)) (node (lf 1549304248956297288) (lf 1071957878195994672) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 3326247)) (node (node (lf 102814874558611) (lf 15033172020) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362592303) (lf 7453277314084833198088) (lf 4362592303) (lf 4362592303)) (lf 130307497435301) (lf 3318163))) (node (node (node (lf 1335443) (lf 12483354682) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 1116987273641639980) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687883331) (lf 891813891221798932) (lf 56630687883331) (lf 56630687883331)) (lf 16510632114)) (node (node (lf 6346382602072256233604) (lf 1026926274868150283) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707655931444491223180) (lf 9150449853951027707962) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 778319) (lf 7010555471708161441828) (lf 778319) (lf 778319)) (lf 3260681)) (node (node (lf 1220755) (lf 8412553052910864777244) (lf 1220755) (lf 1220755)) (node (lf 105015642841255) (lf 1117004865827848268) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510321741) (lf 972885284000301124) (lf 6510321741) (lf 6510321741)) (lf 3506485)) (node (node (lf 10478164982626875768844) (lf 109963645616186) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 864796144299327646) (lf 8191246156226359771144) (lf 864796144299327646) (lf 864796144299327646)) (lf 128108608643239) (lf 3506539))) (node (node (node (lf 10000343173) (lf 15301927012) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 1008911876090232884) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 7010555464011580047382) (lf 40136939708425) (lf 40136939708425)) (lf 16712130743)) (node (node (lf 1433745) (lf 1117004867103031372) (lf 1433745) (lf 1433745)) (node (lf 11879702695) (lf 9150620990736868098106) (lf 11879702695) (lf 11879702695)) (node (lf 630857) (lf 7010555472807673069606) (lf 630857) (lf 630857)) (lf 3195157)) (node (node (lf 10134659209) (lf 8412634117704157593628) (lf 10134659209) (lf 10134659209)) (node (lf 136352328261814) (lf 101166210785318) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321753) (lf 8191246185913173721150) (lf 6510321753) (lf 6510321753)) (lf 3440961)) (node (node (lf 4228112411) (lf 112163608428616) (lf 4228112411) (lf 4228112411)) (node (lf 106115557171377) (lf 7231790286609372577804) (lf 106115557171377) (lf 106115557171377)) (lf 136904835916005) (lf 3473785))) (node (node (node (lf 1237127) (lf 109960223064116) (lf 1237127) (lf 1237127)) (node (lf 90067113590792198824411146) (lf 837769592020877366) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128107668906121) (lf 8781532967083465801750) (lf 128107668906121) (lf 128107668906121)) (lf 1153058410315055288)) (node (node (lf 139277) (lf 100066027552796) (lf 139277) (lf 139277)) (node (lf 864788446912544912) (lf 8412724209487914467392) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232775720983) (lf 8191246172719034187814) (lf 52232775720983) (lf 52232775720983)) (lf 3440925)) (node (node (lf 14563942537) (lf 102266124582956) (lf 14563942537) (lf 14563942537)) (node (lf 855787295844155546) (lf 7969669054559328321544) (lf 855787295844155546) (lf 855787295844155546)) (lf 7181492323) (lf 3195211)) (node (node (lf 53330676293661) (lf 16643981398) (lf 53330676293661) (lf 53330676293661)) (node (lf 13624713411) (lf 828759097855049740) (lf 13624713411) (lf 13624713411)) (lf 15906676941) (lf 3473791)))) (node (node (node (node (lf 1106053) (lf 1035913685262712860) (lf 1106053) (lf 1106053)) (node (lf 2886000675) (lf 8264961094718503436332) (lf 2886000675) (lf 2886000675)) (node (lf 13758963909) (lf 6493992585651732906004) (lf 13758963909) (lf 13758963909)) (lf 131407076245678)) (node (node (lf 1400971) (lf 1008908580172857402) (lf 1400971) (lf 1400971)) (node (lf 95119232770189) (lf 9150503894947532996662) (lf 95119232770189) (lf 95119232770189)) (node (lf 5167947789) (lf 127555698163744) (lf 5167947789) (lf 5167947789)) (lf 3227907)) (node (node (lf 10134659219) (lf 1116978477548339228) (lf 10134659219) (lf 10134659219)) (node (lf 1387172460461588500) (lf 1008918473160179788) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 16711885001) (lf 7305793455477668479024) (lf 16711885001) (lf 16711885001)) (lf 3309867)) (node (node (lf 12550660251) (lf 16643981364) (lf 12550660251) (lf 12550660251)) (node (lf 4228341791) (lf 855785093397463048) (lf 4228341791) (lf 4228341791)) (lf 1062975421309026468) (lf 3375461))) (node (node (node (lf 1089541) (lf 13422878792) (lf 1089541) (lf 1089541)) (node (lf 55528894341157) (lf 1116987273641803820) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768159698950) (lf 7969876226739257507860) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2023543)) (node (node (lf 253969) (lf 1116998269764829248) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 8265060181606887161914) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 8191147092427720228900) (lf 7449731147) (lf 7449731147)) (lf 3195149)) (node (node (lf 1220741) (lf 864776896133988380) (lf 1220741) (lf 1220741)) (node (lf 135802505322647) (lf 1035953265466703958) (lf 135802505322647) (lf 135802505322647)) (node (lf 1826911) (lf 999907981276201030) (lf 1826911) (lf 1826911)) (lf 3424567)) (node (node (lf 88521223348365) (lf 125356808634426) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581121) (lf 1044953869933281288) (lf 1581121) (lf 1581121)) (lf 135805324288199) (lf 3408241))) (node (node (node (lf 11074117765) (lf 1106026) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912192639614982) (lf 918844280247222324) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5973286981) (lf 7969786155846221561878) (lf 5973286981) (lf 5973286981)) (lf 1693419988264583256)) (node (node (lf 1695883) (lf 126452897726550) (lf 1695883) (lf 1695883)) (node (lf 12819226795) (lf 8265042170506912530496) (lf 12819226795) (lf 12819226795)) (node (lf 598033) (lf 1044931881713664038) (lf 598033) (lf 598033)) (lf 3211543)) (node (node (lf 12416458903) (lf 1026906483659030556) (lf 12416458903) (lf 12416458903)) (node (lf 32439015923739) (lf 1071965570817966150) (lf 32439015923739) (lf 32439015923739)) (node (lf 141302345490649) (lf 8781541999571487998020) (lf 141302345490649) (lf 141302345490649)) (lf 3178821)) (node (node (lf 6375858207) (lf 126457259802696) (lf 6375858207) (lf 6375858207)) (node (lf 141300197630113) (lf 8191020978444014092300) (lf 141300197630113) (lf 141300197630113)) (lf 1117020816129425608) (lf 3219847))) (node (node (node (lf 1188959098322862084) (lf 136347495333899) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 6862972516324592599178) (lf 7527136373262611120182) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1044953874296258696) (lf 828750302701420570) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 2105581)) (node (node (lf 3288604689) (lf 112160655638556) (lf 3288604689) (lf 3288604689)) (node (lf 105564995960976) (lf 1035933474525855808) (lf 105564995960976) (lf 105564995960976)) (node (lf 47834326425623) (lf 855785095679164458) (lf 47834326425623) (lf 47834326425623)) (lf 3178785)) (node (node (lf 972865490509791368) (lf 11543429164) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12685107373) (lf 6493992579054663139336) (lf 12685107373) (lf 12685107373)) (lf 15504007363) (lf 3490125)) (node (node (lf 10625756967207516225552) (lf 136354475212896) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15235375299) (lf 855785093665898508) (lf 15235375299) (lf 15235375299)) (lf 7449960551) (lf 105562176487435))))) (node (node (node (node (node (lf 155653) (lf 774704900767711243) (lf 155653) (lf 155653)) (node (lf 10805813393) (lf 136354877866086) (lf 10805813393) (lf 10805813393)) (node (lf 11953940561512800755778) (lf 7969876222341210996748) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 909359)) (node (node (lf 9731907717) (lf 900819985864507403) (lf 9731907717) (lf 9731907717)) (node (lf 26941055131685) (lf 9150449851752004452406) (lf 26941055131685) (lf 26941055131685)) (node (lf 12175328513094859710474) (lf 828759099197227040) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 210014640652382)) (node (node (lf 11879456909) (lf 10469851164) (lf 11879456909) (lf 11879456909)) (node (lf 3557187603) (lf 1008916274136924232) (lf 3557187603) (lf 3557187603)) (node (lf 103367511432038389123694614) (lf 855785096081817648) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3195173)) (node (node (lf 1269787) (lf 136350985551916) (lf 1269787) (lf 1269787)) (node (lf 864795044787617948) (lf 7305658325498614562824) (lf 864795044787617948) (lf 864795044787617948)) (lf 1603345245797105700) (lf 3342673))) (node (node (node (lf 1138823) (lf 1116978477548142603) (lf 1138823) (lf 1138823)) (node (lf 12013838499) (lf 8265006130714777223212) (lf 12013838499) (lf 12013838499)) (node (lf 15369609413) (lf 7010555462912068419604) (lf 15369609413) (lf 15369609413)) (lf 974899)) (node (node (lf 81000834017446539126980612) (lf 1116994970222805003) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 1008906379203444790) (lf 130304007577765) (lf 130304007577765)) (node (lf 112713499443340) (lf 7969885240535582031904) (lf 112713499443340) (lf 112713499443340)) (lf 3449251)) (node (node (lf 12013756563) (lf 8264961085922410414108) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 8486511192379956658252) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711950553) (lf 8781623053369664536624) (lf 16711950553) (lf 16711950553)) (lf 3211569)) (node (node (lf 18143888236557) (lf 12214517814) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691405487) (lf 1071957875511640072) (lf 106115691405487) (lf 106115691405487)) (lf 61029808136231) (lf 3408231))) (node (node (node (lf 1409392645) (lf 13690830859) (lf 1409392645) (lf 1409392645)) (node (lf 125905692565637) (lf 1008906378532012084) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486430125394151096454) (lf 6493974572352735019030) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 974951)) (node (node (lf 385055) (lf 1117002667811340360) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 1008908577555529786) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 972878685588357156) (lf 14966972619) (lf 14966972619)) (lf 3162383)) (node (node (lf 10256777044238822162438) (lf 9150449837458353291292) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076626847213796245654) (lf 1035951066711900256) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321423) (lf 999917876880851032) (lf 15101321423) (lf 15101321423)) (lf 3473723)) (node (node (lf 846764701413179532) (lf 112163071557696) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115691421873) (lf 5903624713299868942348) (lf 106115691421873) (lf 106115691421873)) (lf 135805726941383) (lf 3473779))) (node (node (node (lf 7231862348606289805445) (lf 918828887084204039) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 819750800901554310) (lf 1035940071326974004) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 110514274869385) (lf 999900282413105174) (lf 110514274869385) (lf 110514274869385)) (lf 136905775456441)) (node (node (lf 1695903) (lf 1117015860944044043) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 8265060184905422045248) (lf 1450033) (lf 1450033)) (node (lf 1769668) (lf 909828290939273254) (lf 1769668) (lf 1769668)) (lf 3162395)) (node (node (lf 10805747849) (lf 1008892085552283676) (lf 10805747849) (lf 10805747849)) (node (lf 105016045559979) (lf 828743704423596040) (lf 105016045559979) (lf 105016045559979)) (node (lf 1153045214564909216) (lf 8781623065464292442182) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3162439)) (node (node (lf 10671579287) (lf 125358016593996) (lf 10671579287) (lf 10671579287)) (node (lf 9445602264933327044768) (lf 828747003226963980) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 61030076801099) (lf 3473789)))) (node (node (node (node (lf 155659) (lf 864776894657298443) (lf 155659) (lf 155659)) (node (lf 123708011454621) (lf 900814488306352172) (lf 123708011454621) (lf 123708011454621)) (node (lf 11953940561512800755716) (lf 6493929535256949604372) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 7449927759)) (node (node (lf 1138699) (lf 1026920779659116598) (lf 1138699) (lf 1138699)) (node (lf 1351106279510458380) (lf 8412616117599299239990) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 13893198019) (lf 7969786161343779700768) (lf 13893198019) (lf 13893198019)) (lf 17249018081)) (node (node (lf 792721505079361672) (lf 819740897712701468) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12282388627) (lf 8486511190180933402696) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882121) (lf 972878686393663536) (lf 66526426882121) (lf 66526426882121)) (lf 3227943)) (node (node (lf 10404224882845061103626) (lf 13422362676) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 35738356244511) (lf 7010555456314998652936) (lf 35738356244511) (lf 35738356244511)) (lf 125909316706469) (lf 3277145))) (node (node (node (lf 1204363) (lf 425995) (lf 1204363) (lf 1204363)) (node (lf 15235080355) (lf 8486421102795223040044) (lf 15235080355) (lf 15235080355)) (node (lf 8412634141899923931268) (lf 1044931880505704468) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2023651)) (node (node (lf 95118293049477) (lf 105562176667712) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739076749) (lf 1116992771199942710) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 6494001601647080685604) (lf 1695823) (lf 1695823)) (lf 3178761)) (node (node (lf 1243008891726479364) (lf 7084387479601361141788) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 101717107859607) (lf 1026932872340865100) (lf 101717107859607) (lf 101717107859607)) (node (lf 14899822746) (lf 127556101013566) (lf 14899822746) (lf 14899822746)) (lf 3391797)) (node (node (lf 10478164982626875818004) (lf 12214681654) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 105015911309471) (lf 7969876220142187741192) (lf 105015911309471) (lf 105015911309471)) (lf 13208400242012120989734) (lf 3391851))) (node (node (node (lf 4630683653) (lf 15033171979) (lf 4630683653) (lf 4630683653)) (node (lf 125355399856260) (lf 900822184887795764) (lf 125355399856260) (lf 125355399856260)) (node (lf 1646665) (lf 828753600967917590) (lf 1646665) (lf 1646665)) (lf 7986798647)) (node (node (lf 1187979) (lf 112157300195339) (lf 1187979) (lf 1187979)) (node (lf 7449468967) (lf 1008908578226700346) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 7969885242734605287460) (lf 16040845519) (lf 16040845519)) (lf 3293455)) (node (node (lf 100615985488019) (lf 8486403079600620503068) (lf 100615985488019) (lf 100615985488019)) (node (lf 136902151184567) (lf 891787500862357512) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510338137) (lf 1071978769453793374) (lf 6510338137) (lf 6510338137)) (lf 3350935)) (node (node (lf 4228128799) (lf 126456722931776) (lf 4228128799) (lf 4228128799)) (node (lf 106115691323553) (lf 6493920523659648335884) (lf 106115691323553) (lf 106115691323553)) (lf 9076870068535266394278) (lf 3408249))) (node (node (node (lf 319495) (lf 105562176487476) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 136347495612468) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107668906181) (lf 7969849206241004863510) (lf 128107668906181) (lf 128107668906181)) (lf 136904835801273)) (node (node (lf 1140957193) (lf 136348770959466) (lf 1140957193) (lf 1140957193)) (node (lf 11215908654132681342992) (lf 9150503900445091135552) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14497120404) (lf 1071957877524906022) (lf 14497120404) (lf 14497120404)) (lf 3326235)) (node (node (lf 14563844233) (lf 1035913683316555804) (lf 14563844233) (lf 14563844233)) (node (lf 102816351084699) (lf 8191020976244990836744) (lf 102816351084699) (lf 102816351084699)) (lf 7181475939) (lf 3293511)) (node (node (lf 14966579351) (lf 15033172054) (lf 14966579351) (lf 14966579351)) (node (lf 5033730115) (lf 8781370831999322030092) (lf 5033730115) (lf 5033730115)) (lf 1630363545429098538) (lf 3383707)))) (node (node (node (node (lf 548883) (lf 918820090991050763) (lf 548883) (lf 548883)) (node (lf 1335331) (lf 7379517379178834346028) (lf 1335331) (lf 1335331)) (node (lf 13758931139) (lf 7231844334202947633172) (lf 13758931139) (lf 13758931139)) (lf 131407076245678)) (node (node (lf 614411) (lf 900822189115768890) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 8265060179407863906358) (lf 97318390292621) (lf 97318390292621)) (node (lf 6241755211) (lf 909828290536620064) (lf 6241755211) (lf 6241755211)) (lf 3162371)) (node (node (lf 3422724115) (lf 1008892084880834588) (lf 3422724115) (lf 3422724115)) (node (lf 1387172460461703204) (lf 9150611991234194735176) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15101272265) (lf 7305766433879904206896) (lf 15101272265) (lf 15101272265)) (lf 3162411)) (node (node (lf 10537361555) (lf 15301640244) (lf 10537361555) (lf 10537361555)) (node (lf 4362592287) (lf 7969786148149640167432) (lf 4362592287) (lf 4362592287)) (lf 1062977070778040516) (lf 3342687))) (node (node (node (lf 1597587) (lf 12886007872) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 1008900881645305900) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 127555698065428) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 991349)) (node (node (lf 7526974222789667537028) (lf 1035933476472012864) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707709976289488486540) (lf 7527172404258653405242) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 909391) (lf 7231916400593078714404) (lf 909391) (lf 909391)) (lf 3293449)) (node (node (lf 10537312403) (lf 9150422815860589019164) (lf 10537312403) (lf 10537312403)) (node (lf 105015642841239) (lf 1026943867054456918) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510321693) (lf 127556503666756) (lf 6510321693) (lf 6510321693)) (lf 3522869)) (node (node (lf 88521223397525) (lf 112162668904506) (lf 88521223397525) (lf 88521223397525)) (node (lf 864796144299262110) (lf 1044943974328483848) (lf 864796144299262110) (lf 864796144299262110)) (lf 135805726957799) (lf 3539307))) (node (node (node (lf 11074084997) (lf 15436144742) (lf 11074084997) (lf 11074084997)) (node (lf 56628540203047) (lf 1026926274868150324) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973286983) (lf 7231916392896497319958) (lf 5973286983) (lf 5973286983)) (lf 16577781943)) (node (node (lf 1695889) (lf 123154362794070) (lf 1695889) (lf 1695889)) (node (lf 12819243183) (lf 1116994970223198266) (lf 12819243183) (lf 12819243183)) (node (lf 794701) (lf 7231916401692590342182) (lf 794701) (lf 794701)) (lf 3227925)) (node (node (lf 12416376981) (lf 8486421093999130017820) (lf 12416376981) (lf 12416376981)) (node (lf 1531963) (lf 118759604789336) (lf 1531963) (lf 1531963)) (node (lf 6510321697) (lf 8191327250706466537534) (lf 6510321697) (lf 6510321697)) (lf 3506497)) (node (node (lf 6375596059) (lf 13422477384) (lf 6375596059) (lf 6375596059)) (node (lf 106115557105825) (lf 7305577262904345001996) (lf 106115557105825) (lf 106115557105825)) (lf 128108608659657) (lf 3506553))) (node (node (node (lf 1368199) (lf 9060401204) (lf 1368199) (lf 1368199)) (node (lf 90068884478223274941366282) (lf 8264979114614571089974) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 972888033719779464) (lf 7969885235038023893014) (lf 972888033719779464) (lf 972888033719779464)) (lf 1121531562716496056)) (node (node (lf 2214731785) (lf 102265050841116) (lf 2214731785) (lf 2214731785)) (node (lf 105564995961004) (lf 1008911876761583680) (lf 105564995961004) (lf 105564995961004)) (node (lf 48934106488855) (lf 8191327237512327004198) (lf 48934106488855) (lf 48934106488855)) (lf 3473693)) (node (node (lf 14564139169) (lf 105564659515436) (lf 14564139169) (lf 14564139169)) (node (lf 846779546229620890) (lf 6493947543058389352456) (lf 846779546229620890) (lf 846779546229620890)) (lf 15504023779) (lf 3244363)) (node (node (lf 10625612834976808796176) (lf 125359358771296) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235326147) (lf 7010555458514021908492) (lf 15235326147) (lf 15235326147)) (lf 15906676909) (lf 3506559)))) (node (node (node (node (lf 1138821) (lf 85769020735495) (lf 1138821) (lf 1138821)) (node (lf 6644097059) (lf 8412535047308448284716) (lf 6644097059) (lf 6644097059)) (node (lf 125907840344261) (lf 7305649324896429572116) (lf 125907840344261) (lf 125907840344261)) (lf 909361)) (node (node (lf 1663115) (lf 1035930177937129530) (lf 1663115) (lf 1663115)) (node (lf 130303739125925) (lf 1008906378532274230) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249052438445024641036) (lf 7231979448788838760480) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 3260675)) (node (node (lf 10403094675) (lf 6863008536317934354460) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 1026932871938097228) (lf 1499191) (lf 1499191)) (node (lf 1777865) (lf 7969876242132420296752) (lf 1777865) (lf 1777865)) (lf 3375405)) (node (node (lf 12550627475) (lf 102266795671606) (lf 12550627475) (lf 12550627475)) (node (lf 4228309039) (lf 882806691161735176) (lf 4228309039) (lf 4228309039)) (lf 1062977070777794724) (lf 3391845))) (node (node (node (lf 872488965) (lf 13422362635) (lf 872488965) (lf 872488965)) (node (lf 55528894275589) (lf 864791188308672564) (lf 55528894275589) (lf 55528894275589)) (node (lf 113812943986883) (lf 8781532965983954173972) (lf 113812943986883) (lf 113812943986883)) (lf 991351)) (node (node (lf 647185) (lf 918844280247222279) (lf 647185) (lf 647185)) (node (lf 3288719403) (lf 8412634134196832010298) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 1044931881579446308) (lf 6375989319) (lf 6375989319)) (lf 3244301)) (node (node (lf 10537312389) (lf 8265006121918684200988) (lf 10537312389) (lf 10537312389)) (node (lf 135801968320663) (lf 125351439925334) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510338135) (lf 127556637884486) (lf 6510338135) (lf 6510338135)) (lf 3522871)) (node (node (lf 720662262378037388) (lf 126456320278586) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356162593) (lf 8781623031379431981064) (lf 35738356162593) (lf 35738356162593)) (lf 135805324288167) (lf 3457393))) (node (node (node (lf 13221601413) (lf 868363) (lf 13221601413) (lf 13221601413)) (node (lf 10847144912193109417990) (lf 1035937872303685684) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 4899512329) (lf 1044931880639922198) (lf 4899512329) (lf 4899512329)) (lf 206716307161204)) (node (node (lf 1302663) (lf 7114244107) (lf 1302663) (lf 1302663)) (node (lf 16040452267) (lf 8412616123096857378880) (lf 16040452267) (lf 16040452267)) (node (lf 12396644405983100600336) (lf 8781442903887011250214) (lf 12396644405983100600336) (lf 12396644405983100600336)) (lf 3227927)) (node (node (lf 14563942551) (lf 85769021210652) (lf 14563942551) (lf 14563942551)) (node (lf 1414164371814629418) (lf 1071978764957499486) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123710025179297) (lf 1044953873959813188) (lf 123710025179297) (lf 123710025179297)) (lf 3195205)) (node (node (lf 10805829787) (lf 13422641224) (lf 10805829787) (lf 10805829787)) (node (lf 7121298999747529801888) (lf 1044916486805815308) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 136355080093924) (lf 3375485))) (node (node (node (lf 9740205138888510980100) (lf 837769590141796363) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 783720904639398026) (lf 864791189785149494) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1044953874296242312) (lf 828753601236353050) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 2105533)) (node (node (lf 270353) (lf 10469687324) (lf 270353) (lf 270353)) (node (lf 105564995944592) (lf 1116998268758081600) (lf 105564995944592) (lf 105564995944592)) (node (lf 65427317907527) (lf 999900283755282474) (lf 65427317907527) (lf 65427317907527)) (lf 3211553)) (node (node (lf 972878685320429716) (lf 123156845821996) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12685107357) (lf 7305649318299359805448) (lf 12685107357) (lf 12685107357)) (lf 15504007331) (lf 3178833)) (node (node (lf 10805829789) (lf 126459138850916) (lf 10805829789) (lf 10805829789)) (node (lf 1613893) (lf 882806691430170636) (lf 1613893) (lf 1613893)) (lf 909419) (lf 9060401163))))) (node (node (node (node (node (lf 286725) (lf 85770967089180) (lf 286725) (lf 286725)) (node (lf 12953329821) (lf 16643981418) (lf 12953329821) (lf 12953329821)) (node (lf 11953832472922519257092) (lf 8781532961585907662860) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 7449960551)) (node (node (lf 13490004101) (lf 918834388602028086) (lf 13490004101) (lf 13490004101)) (node (lf 26941055131661) (lf 7527172402059630149686) (lf 26941055131661) (lf 26941055131661)) (node (lf 12175328513094792527882) (lf 7010555469509138186272) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 210014640652350)) (node (node (lf 10805715081) (lf 136349911810076) (lf 10805715081) (lf 10805715081)) (node (lf 3959873587) (lf 109958277021768) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 882806693846089776) (lf 1777753) (lf 1777753)) (lf 3227941)) (node (node (lf 85231410240267290920763402) (lf 12214255668) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 7969741112153366380552) (lf 1564735) (lf 1564735)) (lf 13134604253569890156580) (lf 3359063))) (node (node (node (lf 1204359) (lf 11543085063) (lf 1204359) (lf 1204359)) (node (lf 15235063971) (lf 864785693569187884) (lf 15235063971) (lf 15235063971)) (node (lf 13758931077) (lf 7231916391796985692180) (lf 13758931077) (lf 13758931077)) (lf 811059)) (node (node (lf 81000834017453136398098442) (lf 900825487650652224) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 103915728511117) (lf 1026920777712959542) (lf 103915728511117) (lf 103915728511117)) (node (lf 129756131049612) (lf 8781541979780278698016) (lf 129756131049612) (lf 129756131049612)) (lf 3482023)) (node (node (lf 801725406134829203) (lf 8412535038512355262492) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 101717107957911) (lf 1008918473831350348) (lf 101717107957911) (lf 101717107957911)) (node (lf 14966939803) (lf 891817192172601406) (lf 14966939803) (lf 14966939803)) (lf 3244337)) (node (node (lf 15944730714125) (lf 123157516910646) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691405471) (lf 7305766411889671651336) (lf 106115691405471) (lf 106115691405471)) (lf 65427854647335) (lf 3424615))) (node (node (node (lf 2483134469) (lf 1106006) (lf 2483134469) (lf 2483134469)) (node (lf 94569074278532) (lf 1026920777309929524) (lf 94569074278532) (lf 94569074278532)) (node (lf 1035937878814244998) (lf 828750302432985110) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 974935)) (node (node (lf 647199) (lf 112159246434380) (lf 647199) (lf 647199)) (node (lf 4228243499) (lf 102261695627322) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 999900283352629284) (lf 16040714443) (lf 16040714443)) (lf 3211535)) (node (node (lf 10256777044239291965446) (lf 7527172387765978988572) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076653869361651826838) (lf 1035953265735155812) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123160269275294) (lf 127557845844056) (lf 123160269275294) (lf 123160269275294)) (lf 3522875)) (node (node (lf 1302559) (lf 12885606464) (lf 1302559) (lf 1302559)) (node (lf 106115691421857) (lf 6051198665889813790732) (lf 106115691421857) (lf 106115691421857)) (lf 135805726941351) (lf 3506547))) (node (node (node (lf 1105927) (lf 1026915279751708679) (lf 1105927) (lf 1105927)) (node (lf 1035923583015338118) (lf 1117004865827602484) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107668906183) (lf 127555698081814) (lf 128107668906183) (lf 128107668906183)) (lf 141303956185305)) (node (node (lf 1695919) (lf 125351439925259) (lf 1695919) (lf 1695919)) (node (lf 4362477615) (lf 8412634137495366893632) (lf 4362477615) (lf 4362477615)) (node (lf 1769620) (lf 972878685722574886) (lf 1769620) (lf 1769620)) (lf 3195163)) (node (node (lf 12416458901) (lf 9150593952646429409308) (lf 12416458901) (lf 12416458901)) (node (lf 105015911276715) (lf 7231790284410349322248) (lf 105015911276715) (lf 105015911276715)) (node (lf 140752589619360) (lf 1071984267951456326) (lf 140752589619360) (lf 140752589619360)) (lf 3211591)) (node (node (lf 12819095707) (lf 126457528238156) (lf 12819095707) (lf 12819095707)) (node (lf 9445602263833815416992) (lf 8781343810401557757964) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 61030076604459) (lf 3506557)))) (node (node (node (node (lf 286731) (lf 900805696441352220) (lf 286731) (lf 286731)) (node (lf 15100813457) (lf 918828887084269612) (lf 15100813457) (lf 15100813457)) (node (lf 112713432342723) (lf 7305586274501646270484) (lf 112713432342723) (lf 112713432342723)) (lf 7449927727)) (node (node (lf 106507) (lf 1116992772206690358) (lf 106507) (lf 106507)) (node (lf 1351104630041640972) (lf 900819988146356278) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 927853687049044106) (lf 1044931881311010848) (lf 927853687049044106) (lf 927853687049044106)) (lf 17249018049)) (node (node (lf 1204243) (lf 864776894657495068) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 1008916274808094792) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769417) (lf 999900284157935664) (lf 66526963769417) (lf 66526963769417)) (lf 3260711)) (node (node (lf 102815008792731) (lf 13690830900) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362592315) (lf 7231916385199915925512) (lf 4362592315) (lf 4362592315)) (lf 130307766132933) (lf 3342681))) (node (node (node (lf 1335435) (lf 12214919222) (lf 1335435) (lf 1335435)) (node (lf 12013887651) (lf 918828889097732140) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 855785094202769428) (lf 1630279) (lf 1630279)) (lf 2023603)) (node (node (lf 112711552835717) (lf 105558888153099) (lf 112711552835717) (lf 112711552835717)) (node (lf 6936768500368374268044) (lf 864793388808405050) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 647243) (lf 828753601907441700) (lf 647243) (lf 647243)) (lf 3211529)) (node (node (lf 1243022085866012676) (lf 7527109337371195686940) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 135802102669479) (lf 1035940071595622476) (lf 135802102669479) (lf 135802102669479)) (node (lf 1654938) (lf 1071961177267748926) (lf 1654938) (lf 1654938)) (lf 3424565)) (node (node (lf 10478164982626875817996) (lf 136351656640566) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 7084410014100092207262) (lf 1044942874816839688) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 131407277777123) (lf 3441003))) (node (node (node (lf 4630814725) (lf 15033524320) (lf 4630814725) (lf 4630814725)) (node (lf 1026915284114751620) (lf 900825483422728244) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4899528773) (lf 8191102048734865047574) (lf 4899528773) (lf 4899528773)) (lf 7986667575)) (node (node (lf 1187975) (lf 1117004866834595916) (lf 1187975) (lf 1187975)) (node (lf 7449600047) (lf 1026922976736215098) (lf 7449600047) (lf 7449600047)) (node (lf 1071978770998051014) (lf 828755801064947750) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3326223)) (node (node (lf 819742003734659206) (lf 900805694495195164) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16711622839) (lf 666609718516678668) (lf 16711622839) (lf 16711622839)) (node (lf 53332690018337) (lf 130857454469230) (lf 53332690018337) (lf 53332690018337)) (lf 3375425)) (node (node (lf 6375612447) (lf 12885770304) (lf 6375612447) (lf 6375612447)) (node (lf 141300197744817) (lf 828743704692031500) (lf 141300197744817) (lf 141300197744817)) (lf 9076843046387410583718) (lf 3424633))) (node (node (node (lf 581639) (lf 105557411659787) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 1117018059967332404) (lf 1400875) (lf 1400875)) (node (lf 119310502109321) (lf 8191210135125922136086) (lf 119310502109321) (lf 119310502109321)) (lf 1153058410315186392)) (node (node (lf 2214731789) (lf 94568469331996) (lf 2214731789) (lf 2214731789)) (node (lf 106114751783085) (lf 1008911876090413120) (lf 106114751783085) (lf 106114751783085)) (node (lf 48934106587207) (lf 8191237165519779430438) (lf 48934106587207) (lf 48934106587207)) (lf 3375389)) (node (node (lf 14564139157) (lf 11543150636) (lf 14564139157) (lf 14564139157)) (node (lf 855787295844221098) (lf 6493929528659879837704) (lf 855787295844221098) (lf 855787295844221098)) (lf 6778806339) (lf 3342663)) (node (node (lf 14966841503) (lf 15301640278) (lf 14966841503) (lf 14966841503)) (node (lf 5033746499) (lf 6493992581253686394892) (lf 5033746499) (lf 5033746499)) (lf 1630363545428901930) (lf 3408255)))) (node (node (node (node (lf 548899) (lf 85770967367708) (lf 548899) (lf 548899)) (node (lf 2617548835) (lf 7527091331768779194412) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311491) (lf 7305631310497920057364) (lf 125907840311491) (lf 125907840311491)) (lf 16040706222)) (node (node (lf 1155211) (lf 102260353220615) (lf 1155211) (lf 1155211)) (node (lf 130304007577771) (lf 8412634131997808754742) (lf 130304007577771) (lf 130304007577771)) (node (lf 5167996941) (lf 972878685319921696) (lf 5167996941) (lf 5167996941)) (lf 3187075)) (node (node (lf 5570207763) (lf 1026906483658752028) (lf 5570207763) (lf 5570207763)) (node (lf 1387172460461703188) (lf 1035937872572366920) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 16711950553) (lf 7969849220534656024624) (lf 16711950553) (lf 16711950553)) (lf 3195179)) (node (node (lf 12550643867) (lf 15435874356) (lf 12550643867) (lf 12550643867)) (node (lf 34638576148527) (lf 1044931879700398088) (lf 34638576148527) (lf 34638576148527)) (lf 1062977070778040484) (lf 3490145))) (node (node (node (lf 1597603) (lf 12885426187) (lf 1597603) (lf 1597603)) (node (lf 55528894275619) (lf 9150593961442522431532) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217785703672605851654) (lf 7305766418486741418004) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 958565)) (node (node (lf 7527046280383705464964) (lf 105560230330379) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 8265042167208377647162) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5302214727) (lf 7305703376888051138596) (lf 5302214727) (lf 5302214727)) (lf 3326217)) (node (node (lf 10537312389) (lf 7379562406379015110684) (lf 10537312389) (lf 10537312389)) (node (lf 100617327796375) (lf 123152416637014) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241755165) (lf 1071964475802632260) (lf 6241755165) (lf 6241755165)) (lf 3359031)) (node (node (lf 88521223397517) (lf 12482953274) (lf 88521223397517) (lf 88521223397517)) (node (lf 864796144030826654) (lf 8781541966586139164680) (lf 864796144030826654) (lf 864796144030826654)) (lf 131407277777095) (lf 3285391))) (node (node (node (lf 13221568645) (lf 15435874315) (lf 13221568645) (lf 13221568645)) (node (lf 10846928735012479320070) (lf 1035933474257109044) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4899528713) (lf 7305703369191469744150) (lf 4899528713) (lf 4899528713)) (lf 136356019617974)) (node (node (lf 1302667) (lf 123151745466379) (lf 1302667) (lf 1302667)) (node (lf 16040468655) (lf 7527172407557188288576) (lf 16040468655) (lf 16040468655)) (node (lf 6510190609) (lf 7305703377987562766374) (lf 6510190609) (lf 6510190609)) (lf 3326229)) (node (node (lf 14563860629) (lf 918820093004709916) (lf 14563860629) (lf 14563860629)) (node (lf 34638576115755) (lf 130854232694894) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288929) (lf 1044953873557159998) (lf 6510288929) (lf 6510288929)) (lf 3522881)) (node (node (lf 4228112407) (lf 123158724870216) (lf 4228112407) (lf 4228112407)) (node (lf 106115288670369) (lf 7453151215494289850380) (lf 106115288670369) (lf 106115288670369)) (lf 136904835915977) (lf 3539321))) (node (node (node (lf 1630343) (lf 126452897726516) (lf 1630343) (lf 1630343)) (node (lf 102816082665643) (lf 8412553067204515938358) (lf 102816082665643) (lf 102816082665643)) (node (lf 1044945627757707400) (lf 8191246163922941165590) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1153058409375531192)) (node (node (lf 3288473609) (lf 105563585773596) (lf 3288473609) (lf 3288473609)) (node (lf 97318457409680) (lf 9150593972437638709312) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232641470535) (lf 1044957170481479718) (lf 52232641470535) (lf 52232641470535)) (lf 3490077)) (node (node (lf 14564139145) (lf 109962706092076) (lf 14564139145) (lf 14564139145)) (node (lf 855786745484361882) (lf 7305631303900850290696) (lf 855786745484361882) (lf 855786745484361882)) (lf 15369789635) (lf 3342667)) (node (node (lf 10625756950164884652048) (lf 126458870415456) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13624729795) (lf 7231916387398939181068) (lf 13624729795) (lf 13624729795)) (lf 15906480301) (lf 3539327)))) (node (node (node (node (lf 1204357) (lf 85770967531548) (lf 1204357) (lf 1204357)) (node (lf 6644129827) (lf 819749697295401004) (lf 6644129827) (lf 6644129827)) (node (lf 15369576645) (lf 828753600833699860) (lf 15369576645) (lf 15369576645)) (lf 24696963120)) (node (node (lf 1155085) (lf 102261695397899) (lf 1155085) (lf 1155085)) (node (lf 103915460059277) (lf 1026920777310191670) (lf 103915460059277) (lf 103915460059277)) (node (lf 112713566560397) (lf 7305766425083811184672) (lf 112713566560397) (lf 112713566560397)) (lf 3285391)) (node (node (lf 12013707411) (lf 7084369465202851627036) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 112157300277324) (lf 34638307581975) (lf 34638307581975)) (node (lf 2040025) (lf 7969885249331675054128) (lf 2040025) (lf 2040025)) (lf 3391789)) (node (node (lf 6862900449933387776138) (lf 105565330604086) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4228309023) (lf 891813890416492552) (lf 4228309023) (lf 4228309023)) (lf 1892455) (lf 3424613))) (node (node (node (lf 1409359877) (lf 13422911560) (lf 1409359877) (lf 1409359877)) (node (lf 10773132750418740527108) (lf 900819985864507444) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 127007083520195) (lf 7969885233938512265236) (lf 127007083520195) (lf 127007083520195)) (lf 8121147495)) (node (node (lf 253963) (lf 109960223178824) (lf 253963) (lf 253963)) (node (lf 3288719399) (lf 8486421110491804434490) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 8781442902787499622436) (lf 7449731143) (lf 7449731143)) (lf 3260685)) (node (node (lf 47832447049751) (lf 8412580074508629049372) (lf 47832447049751) (lf 47832447049751)) (node (lf 7010591510958326464662) (lf 126450951569494) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6376054863) (lf 1071965575314260038) (lf 6376054863) (lf 6376054863)) (lf 3359035)) (node (node (lf 846764701413228692) (lf 12483117114) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 175926223028272) (lf 1071984263790706696) (lf 175926223028272) (lf 175926223028272)) (lf 128108608413863) (lf 3482023))) (node (node (node (lf 11074183301) (lf 1138794) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 1117002666804314164) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5973286921) (lf 8781442895090918227990) (lf 5973286921) (lf 5973286921)) (lf 1693419988264583256)) (node (node (lf 1433735) (lf 136347495612423) (lf 1433735) (lf 1433735)) (node (lf 12819226791) (lf 900825485704495168) (lf 12819226791) (lf 12819226791)) (node (lf 5839151171) (lf 855785095410728998) (lf 5839151171) (lf 5839151171)) (lf 3277079)) (node (node (lf 12416376969) (lf 1116978477548617756) (lf 12416376969) (lf 12416376969)) (node (lf 1414164371814629402) (lf 5460866824533992112136) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 141302345490593) (lf 1071984267817238596) (lf 141302345490593) (lf 141302345490593)) (lf 3227973)) (node (node (lf 10805829783) (lf 136352864600136) (lf 10805829783) (lf 10805829783)) (node (lf 9445602264933595545776) (lf 8781316788803793485836) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 128108541542600) (lf 3391869))) (node (node (node (lf 9740205138888510980100) (lf 864791193073483830) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 837765199746654346) (lf 8265006136212335362102) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1663051) (lf 855785094605422618) (lf 1663051) (lf 1663051)) (lf 1941693)) (node (node (lf 401425) (lf 123155772080156) (lf 401425) (lf 401425)) (node (lf 1466419) (lf 8265060189303468556360) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 127555698245674) (lf 52232641372183) (lf 52232641372183)) (lf 3244321)) (node (node (lf 972878684649324680) (lf 125355869110316) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12953559213) (lf 7969732104954111623176) (lf 12953559213) (lf 12953559213)) (lf 1876069) (lf 3211601)) (node (node (lf 106113677910173) (lf 15301689444) (lf 106113677910173) (lf 106113677910173)) (node (lf 55530236715075) (lf 891813890684928012) (lf 55530236715075) (lf 55530236715075)) (lf 7449960527) (lf 123154362793995))))))
set_option maxRecDepth 524288 in
private def p27260 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x385c3a447938aba1d2e0f1854687cb1e4c3a543dd87ca19f41ee47778e9a1dda372c7d90dc93b3604780f10516011c0504ecb82220502764c2b7020a0bea763c34b05f53b160ef80e89d87052c0934ec18442092a737c4cb1cdd186e16e861a9d7f01c402a808a9cd713242e846cb81fe39aa065c6cb01953af62918566925b11ac04546a38d46029248ec91d072224b2740c2d705f51b7610383e68d9301a406580690d921f2436e8e8102813aee1de81f49d73024c7164eb78eca1ab2350c069012a1a8474a4eb58a46158272dce5b03f53a161f78e849c27384c0654deb858a37aa759c5371b011dce3ed87729d63026c16880e880ff01a406586c50fb21ab403f80071cf53a360348e8c9d5f01a47574e15819638540a14eaf80fa002421a4ead820a3aae03a82d301d13aa622e84dc9cdf0b847374e9d83a6024474e4ea781aa039c17b4ea585c2185a3d6c7ad0fc23a8e3f786849d430ef449b4e9f863e1c4274ec119063e38b274dc03d01493a6606a82fa9d2b12bc03483ef1d293a5e0348e9588ae10da747ce8f01953a4e26386169d230b7430b4e8f8d921ac403f4e8d801201f2367c6cf01953a2e14182f69d1301a40a14e8781a2038c17b4e858bce121a741c38903e93a0618e82649cff1ac43c04e7d8d8a032a73dc25104b11f0e3f087c30c5539e61c7899c94e70e445394e7780d2010403d4e7581ca038c30b4e739bd2020a738c59f0c3539be2e4861a9c330eec17d4dfb81ca038c2dc861a8e2301a470c87930e22095c00980071bf5386603486b50dc23862709ce1304b938060658e0103f539b614182f29cd712cc0654e058032032c70286988e371e4c38d475f8f921d7a734c22305691dbe3a6876e8d471a8c0654e678446091a363c6c70195363606584dd1b1a1b12732ce4f0785398e03480ed014201f4730c6b10d7909ce1ac82728f7b01d43de4e5981c6396272fc09304e51d3e31a874e9cbb0e3c1df47418fc21d0272dce170dfd396606882fa9caf042c17d4e558f0a1d3436146c18e361e4c3604e5385a60bea728c2110acd393e3e787529c9b1974725c6790f9a1f843ef4e49884a166a723c51909cd1ef616987bc8e9f18f432e473f8e9e1cfa3e7c7d10f9d1b3636680ca9c8b18e418183169c87191c29e86889c830c0c18a4e3f83ce0ee271ec30707320d7a3f5c7ed0fd6376a71dc4cd0c2d38e617186169c6f08841234dcd8c720c0c6e64e3584ea032c70287168e2b1f6438a4e338bfa280a718c21b0b4a097a386c7c90e1938be37f86b18f921ac2716c06b019638540a44dcd862a37341af4e2b8fda1cfa35dc7db0d75360631586791b021f02714c6ab0d11389e6ba879a9be718ac6f9879a9c4b1c2c70ec7db0e2d384e709870c9c2301b470e47098392069406580a30d471b143ec86b88d431dbc06586a30d9d1a5e38487110d2e1a84356876d1c21388e36480ca9c23384403f4e2187d6387e06584370d921da63e487689c3b086c12c4e1b82321a7a70cc07b000a0502392c7db0e491a7e34f80ca9c2f1f2436e4e158dba384e3e486c88d3f1a7c36547298d421ca2708c009086d383e07f87228db31f6436c4e0d80d6010407a8e0b80f637a60658de90d591bae3db86ea8dbf11c423984e48d3f1a7c36f81409bef37dc3844e0983a20502703c7d90e111b9e3ed86e68ecb1f643b24e058fb61b1a701c6fb03ed38066f486fa9bff0ee416a83e69bfb1b7c3db870e9bf7050403d8df98db237de3ec86ac9beb1f6c3694df38fda1f026f8c6a10e2137be3f78ded8fc21eb2128c71101961a843664249849200841284deb8436095a391c2ed01961c8c6f4c7d90d89379e06880d307711ef611082648d4f1a9c3de4de58c7a1a1c6bbcd770cb5378e03b83f1088d35e634386ab8fd61aac3eec7dd0cf11cf620f84e4876718f46bc43b18766038c1d846a98d521cf26e6cdcd0e7d3786115822d0c65377e2eb866e9bbb04a40bd4ddb8c7a1a226e4cdc90e7d37663e6872d8fc21cb26ebc41b09c91a963e786a50ea60efa6eac6530d1e0d343394dd39b4200e26e8c6490d111d3e355874f07811cde3f687369b9f039c2a3472f8e5e0f0435287529b9b1fb43954dcb862e368e33c8da30e5d37263f687ca9b8f08342b347878fda1e1a6e2c37106e60c3c13e4dc38fa21cba6e0c2db04f536fe16c827c9b7b17cc21284a29b7719241c883209b73089411183749b6f0dc41ba809b04460b6c13e4db58d1a19da6d9c37b06e936c61bf86809b5f11545da444380ee110a6d6c009000a0004258845509ea10d40a1876b1b571edc36f4da9888a16c62d885bb0c65369e06d80e10071369633c879f1b471f443f14da1844a089c3194d9f80ee130c2214d9d80ee19bc328844a9b3713340744d998ca219d26cbc0cf01ba084a6cac5210ced364e2f185df0ca218ca6c8c0710212022a6c7c07108e2022a6c6c7d90ef9362e16b86189b131a443404d878cf20efc3ef87e10ea136161c186809b070e043404d818fda1f726bfc6350cba16146bec7cd0f3b1f843ce4d7b8bee1a026bcc65d0d0e35de3e58d758fda1faa6b9c68d069e35c629286728cbf18d4321865e9adf0c1c1c4835c9adb08a416c826c95df2bbc285850d15b52bbe56c850f15dd2a266b68a890a1e2a726b6c50b0a1a2a2a32dc6350cb535ae26984d91651) (q (ReplayFast.packedGroup 6 0x139a7cec4cd0c313e6e1a886729f330fdc2224f978df206c27cac5830f3e1eba7c9c6390f893e46180873506293e3e0f885649f1b1f343a74f8b8c4e160a7c4c38f06c13e1e04780931ec53e16058819703853e0e21284ea9f03107c2764f7f8a761a127bec30107220c8a7bdc7c50f5617c27bcc53b0a5517be2fe85ee9eef1bdc3ef4f7587fa13927b9c7cd0cb53dc609e84ea9edf15e42bb8038835f14d40d74f6d832e14aa7b5c62d0b353da604a80930bdd3d9e72783c09ecb04e42734f6385d20a327b0c37b0d013d7e28a873c9ebb1eac3e24f5b8fba0c0c71583629eb30c0c1b14f57844609f27aac09501263d3a7a9c7cf0f5d3d46725865a8de73d4437941af8122023c0f981ae9ea31f3c32d4f4f8ada17c271fc2db06d638fa7a6c06d0eda1da46f88e23001e09627a5c097020603a27a4c3f108c2110a3c8c5ab0f521e4277fc1f51dfe02827a3c05d01693d1602f824c9e871aec3b34bf585860b3c5fa4f41808a01ac0778f3d0fa23cfe36c86b89e7b06a405043e58d9a0f941d044538086114c79dc4371e733adc03e4f3780a202d279ac1e50242067a254c5f709513cce06a80d30c2d3cc629185629e5f028477f81f69e5b04246c7c0571b1d3cae0eb831f02811b06162821b0d813ca60798049093602922e2c05508e6022a2e0c5c10b8a18ca1fcc3f90c653c9e6fb825887ab0f6c1ea868085e70b5408583cd05e53c9638682569e47085c73b8df704ad3c2e0858f0a9e43118c2224f1f89661dc278ec07303d603a278dc3d30d013c6601e845d093601f478bce610145380e36c8e029e130ed41db837d1e113c5616b82f69e2711cc0be4ec580e63b12788c56b0b0d3c3e16a8e569e1b0b247114f0b879a0bea784c30906e93c1e16a82fa9e0b0e9c0744d9b83de366a781c55709b9046e08d814e9e0307dc0518eff8d761bf277ec4cd1d513bee264844a9b370b8c6cd4ef98992112273fce7f09b93bde22f8557010638bc0fb4ef587e23bce26484429de31b940c44eef86060d72776c49b01453bae18a872d0ea20efa774c55703ed3b9e2318442855b050c6fe825e8033050c6d5801885570ab415586809dcb0fc42214ee3806e10b2770c7710d9e1ab43b78eae9dbf117c0414edd8eba12442044edb825a050c36c86d0829313fc0a44ecb8ee2380a6dccdb9048d3aa617186188f131e240fb4e9d87e2112a74dc59f0895093e6d0824e9d2f1ac403e4e6387d610da159c7570cf10abe159867f055d1e2673186fe8c571e243154e898232072435e86b90d7e385c37287010282061c0fa831d06aa0eec1d7434781420d1c35e4e858d62020a73ec59104911b0605086c104e939ee35e8e638daa04b2718c6791c271d5c1e043f587ea18ca706c05b055a128405b4daf80f637e47044da985c60eda1a3c6b100f50cfe19f862f068d1b2603a86c88d8b03fc36246a3811e1a8a496c06d1cf51fb60368e128e1303bc38447e980ee36a2350c4b70d411a5e03786968fcf072c7064273812609ca3f2c0f91d511f8e04a8e848fc30b2c74e47db80de38c23ecc08f1cc51f460e58eca8f9301dc49647c783963a223dfc4b11d2d1ede0478e9a8f63117c6d7407b80d201ea040c069010101f6034807c810701a404145878c6e161a0c3c091030d095e0368256814b023c0524275812609d20c4c09103110636048818c886f01bc21b40a1811e0282241c095090510d60378434887701bc21d443980de10e20c5c0910315096e036825a84bf01b412f425980da096212ec06d04b905260358148828701ac0a1414580d605120a3c06b028d05060358140890302542404485812a1212051c08f0145029e04780a6863318e418c43178c720c5a18dc63906350c5631c8314890f0254243465d8c6a1972330c6350cc1162631b85888b0718dc2c145858c6e16123d3c7d10f4d1cee3e8873a8f3f1f443cf47998fc21f1a38fc7e10e3d1bc63f086f08d371f2434d478b8f921e2a383c7c90e0d1b563e486d48ee31f6473e46958fb21a523acc7d90ee11d5e3ac87568e8f1d643a347358eb21cd2390c7590e411be63ac86f88f2f1e643cb47898f321e223bdc7990ef51bde3cc86f68f571efc3d847a98f7e1ea23bcc7bf0ef11e863df87a08d3b1fb434e47958fda1eaa3a6c74d0f291e3e3a6878e8f0b1d343c247638e9a1d8a3c6c7b70f191c063db87008d331f6c34c475d8fb61d72382c7db0e0919e63f486788fbf1f9c33c47c78fbe19e23e2c7e50cf11f063f186788c571f1c31547918f8a18aa34ec7c10c5514e63c8853880331a7400c469b8d36006234cc69900311a5634a80189bd701b46f54e09823201ac7044ed583923b52720c6391c8136fe04d8dbe9b83026c6e04ed980c6363a05cc097017102de04b80b684cb01d4132448f813a123a136c07504d909a603a826884cf01d4133426b80ea09aa140c09b050109ee04d827a84fb026c13e427f813609fa222c0770889053e039814e816b025c05a40b3812e02ca045c0710115067e04c819e888f01dc223444980ee11226cfc3f71b3d364602a8d909adb01d46b646d38d5e1f6c369812c9daf17cc3404ed58122044c0d181869da717dc1584725858203ec1de82ec8e2f1c9438b4ed18d220dfc6bd4ecf81a61862365c5f709451b1636585510d8a1f6437d82e903f5112e03b844a8e93) (ReplayFast.packedGroup 6 0x14ec34081670aca42545bb845708aa2de6039807116f22dcc5bec55109fe23525bbc44d00ee2ddc6b1835121912dde03b807300e22ddc5d8855716e213cc46a455f80e22eea128c25108ae157a5b6c21b12592d3639885888abf2db486b90db04a2157c22f807721c234e2400c2c51c21157e348855f08ae01dc84a845f1a3d157e22b855f17091fee22f8d388abf0afc2af80f70ff6075c74f47fb8d1a438c430455f80ee01cc22f8c7484a3436c86b8b6d00ee01cc03880291766437c3fd8bb1170a2dc45da845b17563d145be821721c21a44346855f212a2ddc5c880fd10021344128480180e201dc84a8b91169a218430e83b28ff7437c0388bb3005211545dd844f09622eb47a28b7f21c201d40388b87042e01cc5b980df01ba019c348868d0abe42545bc8b95039603f415f825117520edc18e82570e1a388c400861d1bc9094615f81cb00ce0c7c1de82570ff60942871c7eb0e9d43860b38566a1bf01dc0388b9f08aa2e8286ec1cb03f52ee6808902c976701dc0388bb908aa2eca86dc51921ad40e681c8e44a1b3113c5ce50d789b2212a86ac625062d33c63e6872d20592e1603b8075170a33c2666c45f1999358e22f8d6296db13644258b6d21a701dc0388b6908be146461f4b6d88ae01c45b28b6d16c605d45b5c45516d52db6038807303e205ec28c8071214a2db2868c76b0ed236ac711800d0285433e2ba8596a19b208c0f988baa197178c2f085750b35432606f80cf0bc617d417b470981221c22863c56b0b0543161658e9e9e8b16447a250c38e5a0c6a860c1a9216142fe36c8140a17b18f434250bb8bee02c42555091842e42426edc38f1bb542e61f784809ffb07447fe50b78f9a42d63968314a16708ec2c450b19cf6028a857c847173d3cee00b80071e75425e1be90968a13147c2845049808601f4204875d0d5d2d9e03b8b6708ae117461c4b6780ee01c45b4844f16cd211e22b845d1a61210e329834d20911426852850900ee01c45dc8d6108ae01dc03888431095142603b80711096211c2848843907611d420d84d510853bae1808eea88a70fac22950ad82ce139a5c2c07700ea01c422a845f170942ae7d88731062942a61f58406a14f1abc3ae8406a14b038406e8546a14734ec2d28d4ca1431804342509f8776425284ec3911ba2426e1df90998eae1fda7dac3831f69425e0cb81bea12b037c06782faa1270de41f14eaf8d661dac22b8eaea1230afc496508f8d2e0962846c125023e06fa845c28104fa0c24844c37b06e1421e1f584510869421610b9083859a096274bc4dd1d2e1e02840c4af092641fe240840720fb1d7c3ba507b8996111283cc5bf20010a5e16c829705ed3b3e06a8ecea0ef3784132507586fa1a02839c06b03b21b32838c3fb0c6541be06780cd07e6018401c506d858a097a835c101011541a626383fb091d419e3e287ab0bd53ede1bc8fb6a0cb01d4133802f01d1418e3e690618f3a160a6d8c6911b61417e28d8dd6a0bb15b42c1505b8806160a82cc1e11fb11eb63d685ea982715d46094f958bfa15b47ca85ea8b0f17f42c390578ada1e6c3ca85eaa0ab17ec2b985eaa0a70e0c2fb80b10569104e2098423007141461c883c0a09f017405c4da38c72368a826cccf19ca179c676504b8bf633b2824c68f0ce1411e347851f0ce5411604b8099040e06f2821c41f08f13c9e793807ca08318d428785351ea140fe67f8c03050e344281ec7870a01304e2ea85949823304c60881a5179d40ee18b90398e6a1f5c32d50378c7a393281ac5f50d0140ce04b809b056a0abc2fa9016a0631454272502f8b0a1cc63d08730a05b0c0418b502b812e026409c81c29f2f3e5c33c4da39b463902814c0db01ae027404c85470a59409e3e6872d1c81393631a8e4ca04b15b42c25023813a026429745af8b5e18ca810c53b1ba1407e3d58744a03b1f143d08582a0371eac2f65019856a036406682faa02f0074017824ca01f3d742f64c7fa01e31fa354c6430d51405615282f6a0231cd480846a98646196c35487d69cc30c0c6e547b7807a01f473087b6a027036406682f6a0231f5c32e500f97f60694648500d85b208a4133500b9bf20502804c2d32001401e02e80b6a00b08bc1188632a007024c15e86cca00308841334f2187e23c827ffc5a508713ff608c8e149ff70b2c0ed8e229ff3041414a80b69fef079c1b5819e9feb19143434ff3821607840744ff182163fbe0f180e89fdb132c2244feb85a20bda7f4c2d10522088c13d4fe79806011461a47eb8fd61f2a7f2cd7d0cb9161e2b685869fc7125c2498bd29fc3187c35387d29e733ce421a4fdf807a125c0514fdd83a204640c34fdb809a04b27ecc09b05b603a27ebc2df04c93f560888119178538560358e149fa7018c7e8c59104993f3e03180389f9b15ec7e5c6550c651c5e15e82ed0e2e397a7e4c2bd04320a1413a4fc781ce0354133802101153f160f28121029d3e662618f989f87079c1b582db075d37061b58dc09f8317b47dfc38704de0dba7dec3b506d23c227ddc2a90abb041405b42fd8aba14aa17ac2fd01a60bd27dccdc30ea53ede1d1830906dd3ed605881c49f6714946da4fb18ad616127d7c60119d93eb62ac87970fe93eae34786809f5304740cf4fa78bfa1a1a7d2c41b09d93e8e3d585ee9f430b6c1db4f9f8a3e))) (q (q (ReplayFast.packedGroup 6 0x45c60f883c28d0f3efc343516f8c7e19728b6c2110ac945ae11d916986020c523fdc7fb0cf1459e0c2852a9f233e4433c516586f20c241d18370a2c7016c05a516183e638c28afc73106311cbe1c8872ea2bb06742954f518c723d428adc3091f9945661fb84c3091d42de85b874ea2af039c1db4e139c261fda378c6f10ea145566d28584a2a70c0485b50678ada419a8a8c6510ba1453e7228317060229da8a6c1f31951452e861865a9bb337643304ec382663b0a8a4c0e5076d451e2138f709f570dfc7d54a6f8c6a18dc5374b378a1e143459b514580362312453c01b114d450e865859ca28318d431c8878a27f14746eb50fd8c8243f289ec2d1050144ee0f383b49eb306147ac513982520c5a89bc301063144d61c38688a2671a343404e659cca196a898c64907221a1a0fec1fd01d144be09481850385063e0c781c09cc318e47304dc9871e1d3c6e48eeea25b39146ec874e846308c41118596a25742845d9cbb30fe1107620e8c129bcb18046f2472f8e5e40b286ac7990f821f346e190d50cb944a62e985752249449e2b5901ca143191485051258ca2172a891c60115f52de65bc83c2a187430c3e651219aea43da88fc0230499437e86f81808fd71fac32d511d886216a288dc5210ac144666ba9106a22f10742cd51158bfa3792889c735062d33c6678865ea2231cd4816510f8bde17f4886c7ab0fe61a1a885cf670cbd10a62149109848a166a883c6011fe93e363cc8f8ca20b0d2c19f4dcd871e3732439c01b10e5440e16882fa9ea73d4c2f74f7b8c6e3dea880c1f3035943fe11482d905013dee2b68f7aa1fb142c7a84e9781f23a5a797c0ef1e5d3bde07c8ef6a1f701340974b7381f62dca362c0ef0d89235632288d49d5f03e4757508187da42027fdc06d1ff51a8607c86a08abf011c2af50f983aa06327ffc4bf1ffd3bb60798eec9fe70b547f94f3d808a3cf27c2c37d1f093c660798f1884e70b1c13947e3896e1f8a3edc2c90fb51f6601e87d8876718d41d950c180c64302801c4af20052d8e0228b62a08f0d4482350f7872237426d4c1ef1b511f4603587d08f9304243e44d958d1a3652835c05120d543d62d2908e8a5b065c29650f38122024c7ac50f181a6035413e8037091d239e26682dd01d1230e2648f48851f0a3c4164779825213aa147c8e7051e18e404a808f0f8a1de426a849d11c60ff427288e7051e145426988c291cf025404988e70bdd3d76110826491cf18e47ae428f8c720254049828f0be62334390cf5d0bdd0a3e147863911ce3d7404a80930bdd0a3e14788290bee2112147c093011e08ec14787210c7219e2877c309068143b61fe9030a1d70b4c13550e9844209a2873c0c90871439607b908ea1c337e403e4e3780aa38da86fc11b03051c961428724a1b7131c30d508f9e76423a836c21b20d9435e6a08d4f0bce33fa58bc6010bfa2c5a869c6550aea172a6dbc10905f5358e1ba82911b6d1ec66b187b11775358e22b8d62868f00f41a350c9842e0b2c12b4f3782023cda860c2910b22092e111824aa13f07a47d4508381e612d4351507b8c660fd4831c57d007135de31e8d76a0070fb424984809e8b16dc83d4dbf845236fa1a3c0ed068d184e4778901047623c219ec09d00e60cf419b8de10c660fec01c46118c22039c3094f1b85a6099a059c05d01653c0631f856b20c6197277fc3011b01393e2d290828037436c00d4e4b9c9619825b9c1a916e51c1e35e8707048106de0db80b49aef35dc34246c5808a1b12666c6a50cc131060e580fb1c2930de72f871b200530ce18e8fc2984306a460ec0ef1dfd303e3a98bb38f9e1d3a00dc7ff00352e1e09484ec970b01cc0bf4b7f83b22df627f814296f3393c3304b73851602825b8c1d902812dae17483c296d3075c8624b67822204b25b2c5190acd2d8e0d480ef01452d8628384e68fff04a427346c583523c021ecc04501de4302014c3fd09d5006e1ec801b00ee01c401490d9173d00a600d802916cd0f6622e83d8805305bc014455f851602921ecc0770036115c698802902de30e2128c7d30cc1006e01484e30036157c128807300e214640ba845716c22df45b1406787b23c6a00dc55f005209445b284d900ee01c45b48c4116d612cc0398c0f089a00ac00d8175182e019c21690d30b221ffc3f38c1c80cf01dc29d849100ce2f5424f852880cf01dc0398c0f00e22da45b581d9096603e4033808f007a032c35187010d8a07ec84f8c2896d701d403b8c21057e0b2c6148c37079242525b2c4e30051235630085a88ffb18041c88ff48ff71cd418d455f805201dc03884e316ca115c61943d38c82196a014c2510a7601d4039807100520f4c3fd8b6b170a235425e855f16e22e545b98b8701fe0afc22784ff175a1ff47a2907316fe37c410b8257063a0c7c5d48b79176615825bcc16716f12dc622a88d580ee01c429d807317622dc42a684f31c2223525c2c7fb08ae117c03b8d63170a14ec03980291a3e31d422e84b3057e35647a28ccd1c22059c65285510ffe1f9a708c1670ac52ed632e8dd9062d2ece06f80dd0d220eda5bbc0f7057e1dc470a86ad000a01ea1e9c3d316d701dc5b5845708be30fa5b5c07700e22dac5b443d396ee1fec1e9909496ef2ddc3fdc07721be115c3fd455f88ae11542af4b7784a22ddc1ec909496ef) (ReplayFast.packedGroup 6 0x3cf60778f3ca54b17d49524a6f8c7229ba6b9c6531ae53bfe31c8efe8d3f01ac34f4e518d223942868c06b21a13ce60e592869d5f1174021807c8f8f3abc22b8dab0f8e00540028f38a57701546e952b98c6e1e6295bc2f105de03a27b3cf670cb94ad616b8ff0a2db14648b64fb99f7249f22acc1f30a6a1562784c2b9056e0bbc140402586fa026404d80d701b23c2401252b3820202da958c57708321652957d2890a5d29361c78a4ca55b18c43168342983b01140e68c1c8b8f171c31952ab83de0ed2954c6550b9d4a9e29990fca54b15e41218596846308c414052a38a66263a7d0c1e11f413e3e29d8f8f07814a864c6850f13254a7e045817aa5230c0c948529d8272391a94dc42509550d86137818506c14a6614283bea52f10642754cc18d06330294ac09901360dd2944c09d25114a4e0f78370a5230e3c1af528f832a14aa946c27106b94a2e1c383b29ddb0124776528987e600e2943c11102854a162f38274a507146427652818682058c1a4527f85be099a7bec6491ef93ff627f8ffca4fb0e3c1e0527b8916128a93ccd291a8a1a0c6a45277832a49cc93ad1f50a5d49ce294852b091e06546d352718326049c0ae81bea4bf19549358632950b497c542525da4ba262a73cc03f00f926c64d88e79133d49be1a0926b861649aa928c07501be4942936c1ed030149ae186803893630e441cc89b0a4d3006c41d4b7780da2dda542cab307322a12933c53b0a512b560ca852e95a72b543038ad2a4cb00e409a84e6a4c702c42534f5b8c723d6a539c38f14e549866948d0d077a325a92fc391071e29e292ece411361496e08f8632a46718f491941fd840a07f292cc1c102d2070a92bc303060229d244dc89b0a7a226292ad0270e9d494e1c79106a4a301cc06e83b5067d42f605481c097672ecc85e524f8a321392782c3a51e0949361c38fa6965308ec594524b899211ea5a6cb4d0629371e3488dc6a487490c7b2520fa28e065c907505b8ada416a8d2c3fd234949061379240a4930a2c1a352479a1a18746a45245882a1392921c5191b89490623f85f0a47f034c06883b6a41f408c907852ea47b08242b3523b8ada17aa91cc2d5076d48de2fe8fe10cc148d629d8560a467191c3248aa0a463194434685211bbd48be34685210acd48b61c886ab220d11e61fe8478a4530c0491491b6a1fb18d487e522b8a0e3d92914c50709ce04a46e550638af6418a913c41509d548965d98ff4a44704a491047eb8c7a1faa128c2510b09383e1608e0ea07b40f43e5522187fa13b290fce5509b9487607f871684a31e841284d7d9afa198261bc2bd186d3dce3218f72a437196c6becd7d2049426e1c885fd21354666184919921dd48663289046a42f06140df4fad9f5a1a2290ace2720493e7e09c8f9ea21b4434909c56d0bd948462fe85eca41f122c8ec501b8f8a15b480d4fb99f720c5a906c41b2389482e0cb852ea1570c04855520987f2112a903c2e120ed48162fe91c2a40711fc1fe84a2a40317f489851ff869e19d28fed1e30a5d3e861ba8fa106e147ee174861ea3f325f417489c8a3ef17f432486849d471e6475151f5898a123a8f9c3011b951c6610c869b0e32397a8e9c22323a547c62ba8598a3df06fc0e18103016d3f2e2ba8fcaa3db0ba435243218602190c19051eb812e02742534025813200948ee51e9a3b20dba8f3c6932379296e26a84d914b547962b985fb0bd937161be8dc4a3c713142a351e18c6a392a8efc5fd1aed47761b88373013647628edc09901360dca8ecc30f062200e28ebc205038a04040bd51d585963c8a6e5c6391b95474e168827c9b8b408c7b681970a5e13146e28546a3a310948e7c3f3091d473631e903aa3970c3c2bc86329c3701ac70d51c98a7a191c2fe86849feb17f485e4fc18ae6181c7e08ff4a38f174c33a51c582721474276517b827245ea89cc6292271460e1d19182a3873f843a751c18b9e17348dfc4cb0885371607181ef1b8910762f9841ca37b17cc83a51bb825240ea89cd13909d546e66d08246a36f190c7a851b58ea20f0a8d9c039061e41ea8d8c4d9160146be11d90b58c7a42d28d6c5350a66255a8d5c4d9145142d63a78d7f0f9a189c85a51a98252141c8d3d0c30cc1469609c84ec8fbf1f7c37b85570359468e31c8f76a20314d48804b078a16143c58351a18722390a8cfc23b12f9467609c84eaa33719542be8632a33336fc1b75197884e12aa8cacd7d0cb5464e2018fe4a05f139427383f300c210b259ac50d16692ca6817831a92cf2ca44ac853312cd2ca629b8535165146463ff902ca31f1474273496181f6424249ec9610a6614d44a9493992722b9429b893c927314cc29a8938964714dc47f4961964614dc4b0518d8caa41ea530c1f320a124568c68a610a6e24528c6c5330a6a244a8c5ca630a6e245a8c4c06300be13aa7c8c6391f21461e1c88d869bdf181c82a8def1fe9461618486530c65460e1a590eea30318e43cc46a58d4a1972775c3911dd53f967f2905ca2ff0b948b8517da0aa37bc8bb4975847625d26d2cda520b945ee10381c4a2f318bc13285d0a2eb1cd48ba51778c0e19143424f7386021f0c7b951758c4a0c528b9c53d0d0916a6218850d0cb61f4c3d485a8a23b15cc303911c8e631cc418d509ba13644c28a9c3090caa0d1232fd1530cbd)) (q (ReplayFast.packedGroup 6 0x4aca79fc06109c92f961cc830706b910062668e38848340f479f8be481e30a2c078801700121c2c35d87050142157c12085370ade100480e459d8be6167281ec1a917c93f5e11083391fad406e25f90f49f6303b403e4f8d839a03f43674f7385ba0a025f5d09920a12f965f581a317c93cfe0d38c7a9e3b28044cd823b13091c1e023828b0e0e157a781c04100f93ba608c81429d1f04640c44e5b87020702725d00504f5383e11485b904cd38061608e009bbb3c740c04d9787de12dc21b4d77807a01f26b0c47f0a510d7e183835e9aaf07a40cf471784320a1438b4d3b8396396c0a04cf781260af4142872299eb457c8594cf399c60c7c69346c38ec61b0a677c055049a091c654c5f50b2931e6346856698ef03f47744c4f84520b641324c138212394a46dc4c307ee112a46cc011002e24b2467c2d71d32362a462c4551e0522fe1f991f491770b8413548b58c723dca456c63f0c0e1a121fdc52b0a5e0fec8fa43e583b612cc1f243a98966076c707420184020ea41ee48a78f521fca44ec5fd0f4122668838e271f61225611c8e40910f18d429b8f8c90ff03fc25987228f4315b43d087ab25821612436c5fd25160f8c17291c2909718d429b8e4a9077018c94448238c6e406a407c07323ba048401c4809857e4392403c1dd033d1f7e0348e8e8fab16fc7904749896e0fbc21a43d1822607240c443c787a20f1c340414983b20522228c3eb08a2101a399cb631e7e1f42379ccf30ea1142607b807c89f7107c2fa8c12805700ac1d0c01b0a3a20ea015c4e71096038406e854700ee01d4039852b0faa14243998647005621e42858d6119ea31e427d903d10d63d944038c771b2e4534436402b8a1214ac015884b0742208c2849141030a212c09481a10a6a1f7c284884b025235140b38ca9219a372c63b8301111d0e86323852b030a04a406e807700ea01cc013850b1ac233d463c84fb207a20240d086f3033e0d5481d87eb060a0b2c0eb8f2b0e920e82404c0750a56037403980271eca067c404830919ee0d22399c509109604a4015887511c21ccc40b889524560c0c8e647338c7a21d42958185025201d40398535101e22b40f991010e5e1ccc377888b05fe35d489a8348901f31dc40747d58faa212a379c6f322011f5629e801b259a375c26a88c68e673ee418b88950e661bdc880402b90fe3e7c0158d97109621fc28487d50a0e01cc03881810cca006c46792cc90ff1f54015884b118a142c456802b10fe365c42587d5118a142c283807300e221d440b817b03e62364094872f11b61954445487fa4561f5240fd09924f91f5601587d510fe14248a2851d01c203742a385091096207c03b807500e6358467a8c79214a1fd43cb855910473d94411487f80561f5440f884b01be037462788e10ca60edc964839100364b3428d8d290cca355a40fc84b1176142429e88ac8fab1f5440f888710fd225640b8f6d1131221e2a5884a90ff18ec7a8481f8faa212c29e8874903714cc3cc47d5909600ac31d80e101ba196c3e58d7510fe19542a387d5214222d23eac63b0cb61f543cb85590caa1f2c6ba87eb071e221c40d9177103d221e7b6889c90ff18ec32d87cb1aea21fc44390f710d5221e425863b0cb61f543cb887f0ab2006c0158895110e220a44ac87f0c76196c89087ca8a0304442708500910f01cc038851d1eca365c404817b060246ea43fc02b0c7601cc038886d10fe229c180851d1eca365c6ee903a90ef34bc2d28d269027065c1be8370835b006c45f402b90ee212c0158cef035a141c285850f09ca139c45f841b027231dc409880fa452222a0d6ccef01c203742a381ad10ee00ac4258d3b030a18ec06e807300e2009c00d865b0fd61f343a0880f033e081c09c817b0a3a2254441480f9eda203c441913f110d203e6bb851d101e14d48db4d7780ea01cc67a831f18f134ee63b8cee913b428444e4cf7870e1faa679c741113531de06e807300e2009c1a58c770746067c103813902f133be07080dd0a8e14aa63bc07500e64412409c5350a66204a5c4c139231d236600d88bf00ee01c42838475003622fc1fe841f1e02236244dc30306bd06b629d8877109600ac00d92cd035a226c181863b18ee2e2481d4c7781ba009c28384e7259614aa0d6c84b00364b34627853b10ee00ac31d8f6d102e14d463b92c906022e24816903b0e66153c37b9167035931de03a807307464412627c53d10952e26094918e910f135444348778056212c43a850b01c203742a3853d10ee01d403b8cf300e631dc3f58d3b063e0d2c4354877909621d429e80e101ba151c015850b0cb201d443b8cf519ee35dc25f807500e6313c0388b8910ea21cc963846d069633bc32b80f925a3167c22948778c764b4443b865510d640f427d807318f2147443952d18b4a35da81ec7eb063e40f41e94e2f81ea07d4717807ca14b18ec3448685063e1694447865511d100ae425801b118a142485292cd20be038401592cf891e14a2966c53d117d233e03b807108f5231600d88c5109614746eb84d5119d4b2e09c819ea59314f444548959c7a2252963c07700ea338c27f8ce8a58b147439e52c380ea01cc318862d06891a76396830322721a72960d213046a09bc15852bf883e13aa5b9c04516e54af605884a8885317dc2144e498be639222afc0f10abd) (ReplayFast.packedGroup 6 0x4e66071936ba6d6099a6fdcdfb17b91f9e18e8c4f17960b2404980e304ca08845e3802104d6071c0688bcf0fce022c9a28177089a2f545ec84bf09ea03f498047e796be1f9c5ee84bf0b7e2f529cbc0910d3d3f4e5ee8b5f01ea038c110907920022f542cf85b917be12fc2298fd317a539d673a8bdea72b313c0498bcaa7270a4417b5391863a09929c7c0f90fbd4e362df8bdca7174c9c5af538985922f7c15e8bcd26d64dca9c3c1eb029d4e167638c4ea707313c5e5538189ea05045ec81cb02ea2f12763c10905a63b1c5e74fd184423f429bfc10b1d894df61de81faa6f30b4c5e6937785c24cf2156c1d700d60c7c0078e231c5a1c34009825e801f003400782ac86730ce45e84df79bee01f29b9d37701d604245af810b178a4dcc5e480d326fa2f549bc8266a6fb042c5e2810916be072c049806901d6115c3e384ff1e062f6c35686b10ee24d641648bd126f73bf45ef5379806e03542255377895e12c49bacbd711b62f529b9c09303960b1479187e7218a0c7425984b5179e2f445ed8bdf26e30f246d4536f89fe4d2a9b6c1d9039e2f045e2815926aa2d7a6b6d3311ada4dae2dc8bdca6d311ac2df8fc708894d9e038810901d14d965e28087063a01a403c80eb03060cb41a5832b17922f4416581cd0ee23c8c0498bc726c72f2c14882f4a6c307341608770a6b3024c1638e22810f021c7e7935926bf056c5e7535d896212bc25a8bd517ae49be5ef932111b53f3e0b18bce810f057c03984b1095e12d45ea8bd717be02741fb88db1b3e3f3c32a85c9010e49ba9acc4ad03060cc41938bdd096212d45ea8bdf0b6e482299bc2571bee020a7e7c4ad013a12c425984b517aa2f6c5ef83f7088602246cd4e1987ea3f3a3c1d35701fa01bc257809500e21e0c5e68e0f26b2388c0e681cf03922f445ed8bc3013218745ef8f331b351e0e07e83ef095e01c40848f2d1fc64cdc5ed8783039a072c0e48bd117822f0c0b0809917b2366c4628bdf0f021da421b85a51f8a0ce45e447839e5a3f8c084932901fa01bc25780950aae23143be87830ee21c0415d8e1903f54cde7968fe301fa12bc2a884dd0f021da499b535b8c322f7a9acd35903964c545e053599c1e01bc04a84af01fa1dc43be83ef0ed210dc2cf932701fa12bc5ec88c51fc6187423892f71d9e2f7a707c2bb057a0afc1618bcb1792383c5ef5335857e12c403780ff099a131c5ed8bd7012a4cd45e281cf1c461da499b935788aa4ca299bc74909fe13c45e0816117b14cd604a84b100de4ce499b87691c46076499a5355a6722f3407f804100fa1ab43b2935117be13342638bdb17ae1d2427f84f117824d4e0ae8bd8a6a318745e6534f820e2d7c99c804101014d361e48bcea697053c5e05349896a2f7a9a2d34500424d1c045534581aa4d149a3c46b17b94d1601b8442a687110c06a808aa683395c99fc3d7179d4cf630e8bdea66f1d2499a84f5266d4cee0b88bcea673115c22a8b5f266f05cc5ec533582b22f02999c32d179d4cc61948bcea65f38245e1532d88ca4bda5b6c09316d94cae5e58fc317854ca65ec932782ee2f3a992c0ff059a4c8e22b901a9e4f000c0078f26a64316dc5ee4e9f9d3e2f0298fd317179d4c768068bcaa6372f3c98cc15f02c62d7c22c8bd8a62f056c5e281c91f8a2f0a98ac15f179d16be2da85aea62717542fa90caa623118c7a240a9870602a40e24c1189ce3d947d44bad889e115c5d6424184823042558ca7f07322ac2987c0f503e94c3624d849317ad4c2e2499050a613072c27a8146a60f044434f47b781da1eda982c4cb08954c0e8069009056d4c0670a90d125ff005421a52fd8406158a97dc38f072229d2741c125033d25d64c589751395061e08c86bd0d721afc70b86e50e0238247418186a5f3042497bc05701154bd604b80991cb53e0628a8f808e2f03fc38b4beb97d643da979c097013619ec33e82b6a0cf18dc83352f18bee3612977c0310895172e31786310b95458629a91609f730c0c7dc52e9812e007404d802f055e4ba412652ed8bea36c28f5c5f323d54a561849294a5d7026c04c83091b654ba604b809b0bea0dec15a52e7873238a2972c1a503ed4b8e3b48436a5c3026c04c837b06e54b7e17d82aea5bb17cc2ca514d8aea453296dc5370f31444e82e8fe50f46189488952d98c82465296bc0351aaf14bc6ab8528a2af1a4c2a3865322ad46568ca905ca5ab081c09c8fb4a59b0dec966827923d14b4e20a927aa59b00e40ce91dc8953105424584a8a41f065c9078e5b078e0dc22a2c4890a8a14a2498c5330a6e24c2884c5f508564422965c2b72593041405a50bb884a42ea963c15d06854b0607c8452a56b04440a2425b842e096a959c643202245a28cfd19f13e94a4e0cb91649d6f3adc3a4528b81fe0bb26f9cdf30b0548a615f82588eb71d943ad521583ae4a1a8e6c0f91d5d46ee3218f6688a30134228518f8caa0d221b1c30304e20d8a8c6d2151f4d457e6758c67063e34b23d0c2e50f41453662785d09bb304a472285071bb14506297909f0a51448631985d11bc2448289ac2791b653b8e0108ee2a2430b7c1998264a20b17cc2128594a1eb17d42cb50e5884a1392866c4cd256942ce0f49292a14b49ac8c6507d8aa207e2761c309033a3b0a3c4c11103961e22828c3ed090641f4204503d80a2)))) (q (q (q (ReplayFast.packedGroup 6 0x1dbc2cf87bf17aa17245ef8e8d896a0b3c7114e8b80da2f2c04986ad0ee22f3c73fcbd103ae2f040e68d8b82b62f1246bc6010aa207c429d8bd509622f742398bd90ac613c430288d71b150cf65e98bd507d612c4037809d089a080c00984c51cfe2f7c7458bc5067a01c408493671d563ac416a8bc917962f442d281cd25c64d6219ec09d098a39fc5ef8bd517a6004c5af8e8d0b3e16945e4900905a63aac5e38065201a43ac1338bcb00664dcc19e8bc09d1b12c410184529d172f542588bd30406004c99d810b16be3aac5e485a508a539fe5ea8bd305ae39fc9a08bc49cff004c26282d726ce2d7c258820325a212c4037820321b63bf45e58bd10126073416388f49c031dbc5e9844d0aae080c73f8bd500de12c41f590870c3a10dc2788bdf0b3e2f6c86d8efd17962f4404981cd077a380273fc61d24dd39d62db88da9ce3080c5eb930d095e1372710c4cb00260b5c81193669bf703d403e4d3b9a76076c0e78bd1178a4d347874d3b88ae080c25f806f0592024c3b886ad1c4237ec2d28bc9201234ea6fdc093059212fc03782030d9e1dbc3b886ad08ae37ea710c06f04061b3c3b787710d5a115c2cf8dfb9d1a1efa6c5c20300de4cec7968bc517a6073c2278e20866f0b4c17b84c5066e2f5c74a87670ee6362c3f18bca9b1713145eb8e950ede1adc22b8203052234ee7818bc68fcf0b2494243378b3e0cdc5e482d321d60bec17b837f260617d42ee834d179d0cde2cf85a517be13346c54255a1a210d20fecef317ba077e01187c9179a4cec5e280fb07ee2f5c1f88bd3261a12bc9938bd90aae116c26e81c78efe050e3b9900281af004c15d82c326ce2f32009c0d716be004c22680d1179e05dc5ec92f708b62f4a06bc01303fa2f54072845f08ba1f9c5ec4013840607f45ea80d71792004c25a84b3095e2f7c5ed8bd703da07bc0f483f717822f445e1831f02862d7c7048dab17ba1acc988814d9d5e2f4a0a1c013095e2f5c0fe8bd502862f642348d9e8287035c5e4801309662f6c0f78bd103da2f0418f81e3178a07a47ea82030aae39c469d4013838e077c5e2801317a207ac0f381ef17823f545ed8551029a2f6427983370285053612a938a8027080c0a6825516be37ec0ef8bc501ae2f2403681c70596032c3808013178207b45ed855103f639c606880e307760ef417d8bcc8027035c5e4806d040637ec0e382cb1c461c3418f825f00261a7a6fdc20303fa2f5406b8bc901ca025404880c117ae2f0c1fb81e503ce07a45e08bd117b60ab4279844308d22f6212ac20301ae2f2412a8091000600345e181e503ce2f045e890e11e5509565ee81df178a080c0fe8bd501ae2f24072825517be16dc7908bd31bf60b2c1628bd1179607bc86d8bdb1d5e4c342a88e7e9bf703940fe8bd504aa2f7c2db8f2117a6080c06b8bc900da071c47ace230a9f1ac47574255840607f45ea80d7179201b40e380e5059a388c3588eaf17a60fc477341df8406035c5e481c703be07740f08dfb1781080e07c80fd040505362cf81fd17aa05345af934703fa2f540728448829b153c06b8bc9059609545e888f50299153e2cf81fd17aa03942a78bd316fb3c845ee454f8086153a0fec0d7179207f45e081eb17a20b2c0ef8bc501fa2df45af84570962423c2d28bdf01ca038c7384b7d83fa2f045be816103fa2f040ef8bc503da2f6c2a88bd90ac611542788b0496fb12c40fe8bc103ca2f0c04881c701ae2f2403681df178a03f40f58bd10596388c3b481ed17b60394071844d16fa2f6427884391ffe26de2cf935a83fb12c406b8bc9038e26dc5e280fd03fa13fc5ed81ef03d237ee5e88bc31faa0b2c18f939696fb11cc5ee41fd936e2f1425880fd0f8e2d7c0fe9328936f12c406b8bc9267607740f181e116be2f0c5ed8bd101f213fc3f041fd8962035c5e484f503fa2f1499d81dd03c22d7c5e18bd101f21f820fec4f508aa155c0fe83378dc61e3c28841fd81ae2f2498481fd066d23d66fc80828fcf3d245e9454f81ae2f2403681c71c1602445e181e503ce153a392d0050501153e74f8bd0866f0c7c5e8427386aa063207bc0fb01ee080e5e2933b16bd07f60e381eb03ce07bc5e08fd516fa2f6a0a6c1eb03ce4cbc5e040d783fa035c5af93331ce9035e06b81fd03be2f1407a81e5178607ac5e880d101c601ec35686b50e2a1ca40a68265189e08541108bcb178e1c941398e8b1799053699981fc81af07f407180dd01ae01040218bc717a6088413382650caa0cdc0a68e1883fb080c0fe4377a6622f42115c5bf04cd07f65e087e703f9080e993854e83fb2f140f08bd103c62f6c0fe93990d062f7a0fecbc503c22f440ee8bc301ca038c06e80d7169e08ac1148bcb06ee0d6410181fd137223d429a8f7703651f9e3f38dfb17bd1f9e5af84b50fce01047e98bc68fcf1f9c07a81c7136e01ec006900a936f01a40e380f50fce36bc7058bc3059e079c5e8454f9cea4cec0be8325065e153c1fc93688a9f4cec0be8bd917822f145ea84f5136e2f6c2a792fd13d926de73a83250652038c0f489b70452422a4dbc1e917862f445e5837706b226da73acc4f01c60994115934517aa4e745e08bcf02ee2f6427a933b178a26943f38e74a73b2f2c0f581e503da05845e88bc306ee2f6c5ec835909e226da9cdc6e30ede10e29b4d36917b9) (ReplayFast.packedGroup 6 0x2f2c1ac83b90319049e9a8812701762f2413e8bc105aa2f4418f82030a61049e101935104fa2f0405d8bc90a622f3c18f8bd1024e004c74d412780fe2f5425f827d1782074404880c1021e0c74101869e817700cc05d812701ee3c6c5e64127830a02ec09380330b46031a093c07f17aa09f401984bf17be0b84136830d024d02ee01980bb05be1fa699882648b630eec6d440bb84062f445ee85b917be02ec298c07f17aa12fc063c27d178202440e880bd821e030434f40bb80fe2f545ef84bf04fa2f040e8809100d60304087831d0b622f3407b8c4f0d8e2f2c3738fd280ff37f45af80c70b3e02f418e827d1782030401a8e0117920c7c5e88bcf00fe02ec0ec81cb03a22f6c5e28bc309920f2c7e18bcb0436096470386ad0a6101fe13e8bc1017a38045e48bcf063e2f443f480c70b3e0c7406080131ce201fc5e68e9b87920eda03fcdfd16be1fa4063859f018200d407b933d0996110c2268f2700fd39c616a82db179a2f2c07b8b6c9c034e340634dfda68e00d400f93429b1703542214d63a6f209923f4c0c7096a1f569908bde818f00d4063844a8b8f18749bd414d86d62f2a063c27d1782030408784ad0992130c5ed8bd703b202541018e15040609f45e0806b095a13245ed81d90182130c5eb80950ee21ab401a84f3088e2f64230846917a63abc5af40bd817a13245ed827d178212b40ec8203021e03042618bd7012a1a7a05ec0350886031c6d586b30fd22d7c05e8bc9029a2f3407b8eaf17a6169e3ea8bdc829b00cc2d382d30b8d02f63f48b5f018e36ac35986e11be211340608509029a2f3405e85a68fd3031c3718785089a4cec2328469178a2f4c5ec85571ce238045e685a71c424d220a6cbdd08c60532376c6ed00f9142628486ed800e095a063c27d17821bb406381d1178604942d38bcd006a112c2e0933c8ddb09f45e0810f0281169e13e8bc100d6030401a86ed05a60b541688bc917a22f2c0eb80930b4e080c71147139bfa41b2376c27d178203040878035004e00b400980e926ce03ac0858b5f178a072c0a0869f1b56024400186b3178601f4092844d0fd22f722e3c4b517be172413345b185a600cc9c845a78e1a3a6c83645a3863a09a21dcc6e90e1a086c18f825684fb00d42d18bdf0b4e1bb413e85a317be0b5c5e6812117860b8c5e882dd17960d6407b83b9021e2f3c0af8b5f2632020c35686e50319169e2d18bdf024616bc5ee45a3877209f40908bc30122048c060861d179a0b4c2d185a717ba171c2d88bd48b8f2f2403684bf04061b1a2d3c5a304fa18745e682d3179201b40908bc3077202440608d630d8e4c545e78b5f01ea362a2d1c121178609f430e8bcd05aa2f441688bcb06b20ee408786e7031914c6041844d08850ee613e80e701a604845e18123006a009c01681d50392074c5ed8bc517a2366c99d8ff305be2f7c5af8bcd17920ee49928bd487732f742d8844a86ef2f5c2cf88da84e70c7413983b886b70d5487c427d805a009c009835b01d209f45e8837717be18745e68bcf06560f2491f437786b62f7409185af0c310d961958bce86b704841ad8bd50992130c298435b86ca2f2410183771796086c256806d02422f0c04880c1021e2d3c2e38bdf099a131c5ed8bd703aa170c1f780cb1c461b3c49686eb0ed21ddc2d185a721f206243a4848106b613dc75945c7843612b40908bc30182393c2d2871316da1dbc0ea85c717b60fbc2628bd686ef09f45e88377179e0cac98b4377895a035413e8bd106ca2f2403681211786024406080cb0dd60ddc5ef861d179a4d3417d45c7895a4c6c21b4377821e00cc2668bdb06ee43e213ec5c70dd604845e18387024600cc13e81d3021e3f4e1ac818c8ddb4c145ea45c78b8e080c0908bc303a60d945e4806d0122048c06080cb096212bc5ea8bd70b82236a2e3c2030b8d09f613e8bca8b8f2f7c37681211786024406081d306ca2f240368d630d9e1ddc01a85c70b4a2f545ee88db088e2f5c231900317a5358e25f84bb26e91bb65ef859f0b8f04845e181d3070e0d945e48123018200cc13e8bcb096a2db213ec281211209f21b2d33306c90dde1aa828086cb00cc13240c181820aec019826501820d945ef82cf06ed170e22b935716bd0d9606082bb00664daa061c5c30b8d030615d8bc9059a2f7c30b8bc9058a2f2c15d803305020b345ef84c717ae132c5ea83ef099a2f6c01382c517960afc5e682cb17a2030c060810f006a007c016835523b20dac1b28bc321f21ba4376877720062f4c6b18bc7042e1a6c0208b5f1e5a2f727bbc1db262e0cac5e84f2b83b2073c5e0935f178923d603484b3040623d2771c0370896236c2238bd709922f6c2568bdd089a119c235846317b22d7c5e98fe30a9a010c74b47c98bf2085401b80210b3e15f4795831d0caa09842e68bc90f920b3412f8b5f1c0e1ab41018eaf1cee2f4c5e3859108c63b8c2218d9f01ce035480a84a69e5700cc009814e9e1f0c2c8cd4ee783ae1ac4035820326b22f2c3568765001a00543b882cb05822f245e6938516be40342cf85c90f7e2f52737c1d700d6080c0028ee70d5a1ac43b286d90282003400a8e8d17be39bc5ea84b10f7e4d642cf931c9dcf080c7578bd307ea01f4226845717aa2f742df8446800b075c035820300060024002804102822f1c3718e172012)) (q (ReplayFast.packedGroup 6 0x179c25d804308ba4c34828857f0bbd01fe1718bc917ba01947408bdf059a118c5e9807f002601dc7588bcb0b3e236c25a820301ae2d7c5eb930d07da179c241854f0ee901fe26484c317b62f5c04a833c80cb0b8c5e4859f17ba035c5af80651e2a0bdc5ef80e705760b5416885a517aa3c845e9804300fe035c5af845d162d01fe06b8b5f089a080c25a8e8b1bf601fa032c2e31792167c5ee801305de02f419c8bd500ee01945e58093058a0cf45ed84c925de03a219ec46317a6035c5af8f2b11e901965ee846300ee035c007801305223ac4032843d1dc6369a19cc2e31792167c19c40bd85c62f24177859f017a2f5419cc5a50c222f7a05ec59f00260ce426480bd09962f7a05ecbdb269a02f219cc07701d200c422242e38b3e035c1398b5e84b7096c0208df685b3378413342ad879a2f120efc2d12725035e5ee82ad17be035c5ea846b03be3d1206bc0d7179a383c98a8bc126762f14101932904ab12c40e5845509ea09540089300855b035c9a8425588aa0ab20fec46b0b7e3f1c22440d7a04607f45ef80d7179d07f699d8bc50026388416c8bd50f062f5a06bd02301ae3cb499d8bc508d62f5446b878317b60cf45eb40d79e5a2f4c98a8bc102ee2f6406b84f509e62f540fe8bda81af2f6422d933b178a155c25a8203262a2f040e58b050ac607f45ea878307d609545eb84c501ad0b6626382d726cd0ab60e584f504a909f6258844f1cc502ee5ea8bc901762f1c13e933c81770afc0378203095a035400780130c3a2f7c26384cd17ae2f6c04a83ef0b8602ec36687711c4637c4356876917ba10d49b784f1063a2f6437685c516bd02ee0e781d9178a2f0499d80bb16be1d243b786b7010509f615f82e5098e2f5c2668bdb0b86025410184ad266a2d7c02093550fbe073c5e2425385ca2f7c2638bd7099a2f6c2e183ef012a08540378203095a003c0098b4f04a608841148bc717960af4142936d0d9a388c61b871b0ed23f2421a84370bd24dbc27e84f709fe1e445e08357067108ae771822a84e743ac136cbcf063a0cb4194832f064a2f047378bd0831b03dc742413f9782075c74f4127839a4df2063c2e10b724192061cea917a103061f89310817b1a0c5e840bb89e24d4a03fd33f1789009e16987e8801f01fc5ea84b1001e04fc5e2400f80fe2f540618bc9267200b401380c717be003c5ed90cd179a4cec5af88090b3e09f45e080c100d602ec05e8203024e3b840eb8efd17a104fe05e8127040602ec13e8bc10182043c0e58e14818f003c5ed80bd040602ec03f8bd504fa2f04060810f005a004c30e8bcd018e2f140e587c716be4d9c2628bd7012a3852063c0bd0c3a2f3405d827d1782030c5e48203018201fc5ea85a504e502f605d80c3179201fc5ea827d1782030410180bd17be16941568bd105aa4d4205ec0bb01862f2413e8bc10182043c17182dd17a22f2c0eb831f1d7102ee101807f17aa09f45e084f517b2030c5e4800f17b602ec5e1810f017a072c09f8bc526760ee45af852717be2f5c2d283ef0f7e1dac6d59381179d02f60c680c3179202f418e80c717a201fc5ea800f17b609b40618bc901762f0c13e8bc100d603040198b6d125a2f2c10b836b1b823f0c5e38fe905060eec3918bcc84db167c2d2937a818f09f45e080c317920c7c05ec00f17b602ec5e180c704fa02f45e040c3801e2f6c06182d917960b845ef809301820b4c5e680f704fa2f0403582df17a2075c367877701762f0c03f8bd50a4e1f8c5eb40c3840602ec5e1812504fa2f04060810f006614c45af933b178a072c2d18bdf0186049c136831d0d3d168e01982651d8e4d42298c27d1782080c060810f0066063436481d717a200cc3f443b9899a1e4a0c6c00f17b602ec5e180c7812a149c5eb400f8066003c5e480c705be4e440078bc9018e09f45e081d900fe2f5427f80bb1786030408782031c5a024c5e5814986d643fa063c20317a201fc5ea810f04fa2f0406381491c2e003c5e481d909fe01ac0608e2d26b22f2c16c8126818f003c5e4831d0066358a007c27d1782003c18f80c717a1003e03f8bd5031a2f7c2d2827d1782076427f80c1021e080c0078e2c818f031c5e6807f17aa06345ef85a50772004c18e8e9b179d0ee603f8bd504fa2f0408782d105aa2f2c5e8831f0e260522139c2ad17a22f3c1e48e56831b031c5e6827d1782076403f8bd509fe030408782d704063854093c0bb178600cc049818d1795031e07b827d1782076403f8bd509fe02ec5e180c10066031c2d28bdf024e024c5e582dd031b0674140412784fa2f0406081d900fe2f5427f810f1c29031e7a688d9087502ee03f8bd50962031c5e88127179a063400980f704fa2f040e8809100d6030408786c70dce09cc04880bb179209f45e081d1024e2f3407b83b90b3e03043f640c7824e2f3405d8bc904fa2f0418f80c6824f049c5ef80bb179209f45e081d1012201fc5ea80c1021e080c2588bcf1ffa1a7c5ed831d063e4dc45e843b9824e2f7c13e8bc103a2024403f8bd500d603045e680f70a621b3c3b783b9098e13345eb8bdb07de13fc2e184348773004c0938bdf031a00b401383b88a6306340938bdf004e00b400984ad07733b3c07443599dfa2f6a063c0f7018e01fc2588bd4831b049c5ef80bb179209f45e081d10182043c17182dd17a2) (ReplayFast.packedGroup 6 0x2fe1e58bce8027030c5e6808700ce2f0403280d301ae2d7c00980bf018e07440ec8bc317b603dc3568e07027e2f549928bdf1b520c741da8deb029904fe0338bc103b22f6c043861d0faa171a07bc06500ce2f040e58bc503b22f6c07580d716be3abc0418bd32672117c5ea88c317b1031e0618bcd00ce2f0403280eb01aa035c5af80690ee2388c7058b770d5a1c34003808304b21134218859f08922f5205fc0671782019407580d716be024c04880bf17962f0c61987108187021c0338bc100ca03ac06b8b5f02162f140e58711179e0c741e480bb0126024499540bb80ce2f04032810b178a072c07580d501ae2d7c03487711c161ab402180831dbe2f4c22b8bd91e922f52043c06501d6035c5af806717822f440eb8087218a2f22043c08701ae2d7c05d8041178e08846b140bd81a6099205dc06717822f440eb80d716be01a403280eb1c16021c0338bc117a202ec5e4831f106102ee9ca808797a2021c5e480bb017a2f4c0078093179608a404a8bd700ca033c41d8bc7001a0c740338bc103ae03ac06b8b5f028237e473b40bd81760034001831d00ce2f040eb806501d6035c5af845d201601f205dc0671782075c03280eb01ae2d7c03487710d5a02ec8e68bd28177019c5e081d701ae2d7c034806501d61dc435680d5019e033400780bb021a2f3c192832f017a2f1c9a785a717a902f61108e188177035c1368b5e810f019c5e08bd103ae019407580d7218a2d7a033c0bd001e004c0a7806706ca2f42033c06500ce2f540078013029e021c18e80d501a602ec5e480c30b4a26da061c06501d6035c5af82cb1e462f1c0858bc5039a01a42298bd317ba430417b8bca8177003c0099333029d019e7e7800f0026053c03280d501ae02ec5ef8067179a042c0c18331064e4c8490440bb817602f60338bcc8177035c5af8bd908be003c009814f00ca03ac06a80cf019a042c0c18331064e4d9490483f90d5a1f2401c803b00f9019e06b806505ca4d7c086406581762f54063806509923cac5ed4065818e02ec5ea807700ca019c5e081d703a207645e88bc317b602646cd933c80cf030c05d8bd500ee01940338bc9057e035c5af800f0026053c18e80f70d5a381c6f5825704ba2f2c003859f0136236c74e80e917ae2f4c16e80bd17bd03de05d8bd501ae2d7c03280f7239a020c5e9844d1dc9031e06180bb17aa01940338bc9057e035c5af80f7018e2f4c021845d0fbe3c9c04a8376818f030c05d8bd500ca019c5e482bf01ae2d7c07b806907e2031c711809517ae04fc2cf8f27031b11346cf413f81762f5404a8bd709862df2063c0bb17aa031c22180bb17aa0194265933c818f035c5af8065089a0632061c4b317b601940338bc9057e03dc06b8b5f018604fc5e880bb17aa01dc25a84af17be2f5c04e8d9a8187003c0098087029d02ee217806500ce2f2415f80d716be03dc00993250176115c2588bdf211e167c0618bcb01360b7407480731782031c3fc81de818f075c1018bd08187019c5e480d716be019415f84b101ee115c847859f264a2f7c21780bb018e030a101c1d906b1077e0348e72818f019c5e4821b012612c406b8b5f08ae019415f80f700d239cc06b8b5f08ae01940338bc9057e03dc99b81d706ad019e032937700cd01fe049806900820a1410c807d0d5a1ad438a87291f92397c176838d0bfe1dc2033cbdd00ca019c2dc933c80cf019c5ea806505ca004c9a8826704a64192033c5bf0455019606b8b5f179a2f740338065179216fc139406584062f34033807700ca004c5e780c71d6201fc25684c90986132c5e38bdb17ae2f7c10b8095210a0b346f882a51259031e5e78203179a019c03b806517ba035c5af806900262f2c04982c510021c346f881df018e03a425684c90d9a2f6c152cf7720e62f02063cbcb013a21640638bd683bf2f2c049820301ae2d7c03482d705aa2f7c5e88e7f1d19031e2db8bdf0bce217a03fc1df1799019e0338bd500ca004c1528bd7018e2f2c04d8eb11d562f2419c80731782035c5af807f0d420b2c171407f8396075c03f40c797aa019406b8b5f054a2f5c74a876d1be20cf40638bc9058a41b419b86a106af0c7498f8bc0818f2f5403280d716be0a945eb8e950ece1dcc0338bdd0026031c3f18bde867b0a945eb8bd5067a394c5e4433d80ca035c5af8e950ece387410d82c50d423a045e78bdf1cfe1f9c16a8e6c854b2f5425880d716be080c0338069001e004c04e8eab17920a9419c8bcb05f63a045e782d517be2f4473f93590e1a1f6c18e831f26950ce600990951d610a960338013013a3aac5e48bd500ca0a945ef82d701d201cc5e083371d222f2a19bc4b101ae2d7c1018069179e0f245e88e7f063e0bde9ac870d20d90a9616682a485c74d345e842a581ae2d7c1019322852f313c3de82b680cf01945ea80d716be0a5c78a8e81098e2f5c74a876f0d6e0ab40208bc7054a019a14bc4ad17aa035c5af80650406115c34b8f3b01ce2f7c7278bc905c62f5c2628bdb1a762f2c14b82fb00cf019c5e742e3895a2f5403280d716be115c1018f3b0d2e2f7c7278bc917ba11fc19b84ce855b115c04040bd88ba4c341f680810bf61ab43ac848280ff0ab45e8406580ca440c5ee80651d022f7c1718bc90b4a2f542cf807f1f322f5c06b8b5f179602f46f18bd2817b))) (q (q (ReplayFast.packedGroup 6 0x13cc6a84bc79aa613d46aa45c5978e08842e28bd1179e088402a807121d2099c0a5824d01b23dbc6774bd18b8a2f1c1108bd121d249fc5ee816b17b52f762e28bd121d2088493f8bc717b605dc2744bdba55a33ba5e8c5c517a12f6603784bf1c3d171604485c5178e13925e9cbd318a12f5e026840a97ab43fc15a4bd38c3a31a25e8cbc704422f3e02a824d0aea33ba5e6c1cb02812f2e0f0821297930884869824c930b261417489d0978f0154110841f04992f1625f939a97870a0c71b4bc19f960932591c055049917b600a840a850b19743e68ded0b4e0a142f642c580b6093213ac5331645086e10d82c504e9181e06a8606976318745cb4bad898e123a5d5cf431e51239e04d88e686d3079c1b48e8296fb124c2f54b77a04e196a05ec0bd01152db60b2817309cd2d7e04982bd1c452d3e7099106894f13c42798c6a8167129c05984a2969b1de47224b4b8a324392582c1291f051bce0c286f2959714747d2473f8c6e36921afc3890e7e0d7a562c64317692ade31a90d494fb0fc42724a69820e3afa4dbc5d5219d24be1c7891c879303ec1e4492d8aea030a379c6f30781247660783c091eb24741c78399123d236655d8535125d235e07780a486bf0e241af42c785960b1c667489d846a373242fc1a324f921660c28f78908718bc392480782464e1a2b1d09f100e158a418c51d1b3e110c2648528902704cc09d80389013052c852477783921dda1efc64507bd0976186825c84ab03f412a48018396051a3fcc64722e51fb624592d6804b00cc01247eb896e42e23f4c69122d913de34784f68fc7025c75647df807a3ec21e8c4c71d2108060d183d080630d2c100401d806200723edc68d22350a4e0dd82928fab01c495d47c986fe3c222d4c6410b511f1e28c8e50804b007c93b401d803a00923c8c1031e8d06de08181b68f07017c6e9477781de4b923b6c2d31fe11ca60e88ee8879f01741f9849f08590f161e283cf0d010b7616e8f568327064c22a8bac8327064c22d845f1755064e0c98d588e27145c388c68d0ac11c2e16f826a8e0b0b9c301861e8ddb37142fb90748d9311fc93346c3a2ce0d7a35ac53d25cd1aa629a87c08d330b3412f46978c3a0f0a30dc47d1d3a11ea303c0d10a8d17fe3b7827c8bd307cc5f545e784c208ca2e3c51718f1170e323838f1cba426434445ad8f3a15a42c145ab8272060a2d3cfe10cb9168e31a87988a9f0c2440945318252485a27ec5751c9113de3288f9a889317dc7b0444587120d7c0d1910a887b174c42143f986120c2c0cf92ae847f3c041fe916f0f9a1a743e5412b8bfa18045a540f1842e01b41458047011e1c2c07886bb0e0a1a64766855f047e0c1429b812b1b950f7e2b986070b550f4e1be819723dd0f2e2b590a1114e23521e4c0931c690ee63299046876b163c2ef4377a2321e6a1b2c6431c990d6629d90a086af012420386c301450d2628583d2867b0e3c721433989621f1a19bc1cb03ed0cc61818b4c864f0fe422143258bfa484a191c1c100b206fa17bc05f00b6070a176c27123c90b8e2f6901f06b90a9630d8ea906dd0a4e081827380b202d2136ca7314f9099631c8d8684bb45947db83a3024240341a44259884e13aa12bc383037d094e29b87c0845702742628fee845319ec33f83de84070de41f041df886216b20c9cbad08ba2ec206bc63d09ce13ac28383fd2329030e2fa859a817f18bc05f80c30c76035c5628193245619843e6872d1c8229a20c9c1a114d23d941cc83070a0e1fac354903903b2012c0888eda81af035c5c48f65233a2adc28383fd159a4b64565842509a62aea0a6d22b0fd5035e91580c30cc21f343a080d682930e0c0c98375053606f205fc37d017d04fe19184f31ba103de1388be481af38f41cc81851ef21faa061c65501862a8c06b8a1b235e291206bcb890c7619540618aa31516035c2fb8aa523262a5206bc65515120e0c0618aa30e9e1f4c552923705ca2272061c6550ca2030c54580d70bea361434992d5018d035e32a80c30c762a2406b8129148a40ec6e2925681af2a2c2758425018f134c54a40c38caa18ec31685d5083e13ac27285990252141c11a914b148902fe7b6920b2166478a05dc1ef0a8d021e2fb926280cf18c4316834080cb12cc0ed877080770e041f1402781fa3c7a009c05d2511003e08282951fd50016002831d01762f240338bc10026019406187bd178e4e249c1400581ae021c032810d01762f240098067178201940028bd1001e2f2c9c48bc70442009a007c00517a202ec5e480671782035c5af808700ca03ac0078229017e2f0c6d7803b00822f1c1488246800b019405d8bc900ce2f0406b8b5f0026032406280eb059e00145ef807b0d5a3b9c85f40bf9fee02a46e040bb979e019c5e080d716be021c03280eb01762f1c020801305962f4415f8bcd07920b145e5800f05ea0a4c5ee80bf063a36bc5e181c51fed02fe1a9866d02f502ee00982cb17a20afc5e683c9058a4d8a043c01300ca042c5e682c117a20af45e582c317be0afc6b68bc880274d740438013179202fc05d80c3979a019430e8f3317bd02fe0498091179605245e14013810e019c5e0806501d6035c5af8069169e004c1dd80c30d5a1acc05f8701178a072c98781fb0ee214d40488f968187019407580d716be01ec07b8003018d) (ReplayFast.packedGroup 6 0x414a06fc5f71f5502e62fb80b1056d01d635387a10c3d016605c904f00b213aa039c5290a3240ba038c5e10b2d00ae17489768037006c03a8351003601c4015401b81be451406f81ad01be1904015807500e6391c1a58129003621cc5dc888281bf00ac03a869104223af2038c52500e101ce28c807180ea01cc03882110301033e2fa8d8480ef0e2494c8d6e80eb037c03b8071019e0d3c934807510660e84430885310aa177423c8f00906749a403b80710a3a107c23a407581be033c1a7886100ea0ecc2fe885a80eb033c41a807500e60e1c8c78309071e20ca067c0cf24d1205e5e38c6e8b67147482140cf819e037c1a9922f005503761808ac4819f16cc06f816701ba033c72382128b6701cc038851d027205ec104802a81c30e0c05885f70571037e06f926901ba033c03980710a3a16cc0c081390425037e41a80e10c6a49a403a807300e2148c0c081f10412037c435833f070e375c40b83c1156a231a435c0df10ea01c403992690a4606042d981f1025220d4397888a81bf21e4038807324d2148c0c081f1106a038403a80df10d60cfc1c3891c90f30384320807100e649a4291818103e216cc094807510f20cfc320807700e211d41fe841f176a197431383010f9a41844464879906a0e1c7b3482f8f9e1972070d26901c201cc038851d0b66060409481f111c2038443c883501be3ee4447882f114523a60e781f6905f01d4039833f22a60e1c5a788e881bf20d406f80dd063a0e441db882e956b4b6c3a8482f80e620bc63084f51a51038607092c3230a4942070c0e124d120be03b807500e62eaa30cc6510ce503864178835156a175c06f80dd076e038430c80cf05f611341c8807700ea01c46828d2f1a4e2e6c66f82e705d6406a55acb8501be03741db8ab4975733cc6354ab580362ad44414b859b2a00aa55ac07500e6457a421cbc718d9082e10590bc8eb718dc89347339e6a460c7e245ff8c660db472545cb8c6218bc2e792070b9516ce0388b8488730b6c421433389b2135455a429d820e05cc97b84ec83fb146c39e41d78af208842cb4147a33e264a064c0f301fe2fca062cc030352326a05ec3f108ca362a024c0550442171404580d301aa400402481fd1dca2f3a024c0550b8a022c02480d51d49012611080550b8a02f404580d320022f247e880490a0e1392024c147009205ac0b68d388093051c2e2906b009230240bb8bfe8093051c06480c500aa171404580d32002088405e8bc90b66195418e80eb14d2023c0248c17194e044425a869f03ae0ccc64f4049828e032403580550b8a41ac11080bd0116034c8008bc91fa2031418e80eb03960a746218c39096a126c0248bc30d450a760e5808f02221ccc34f84b51815051e02a85c5044202f404580d320022f247e880c9018a01542e2808b01a6400411080bd0b3e03ac6c88a6920d6051c14e843904fa1dac6d585ff02d605b460045ff863a00143e8861d17d910e614e85c520d630140bb8bfc853b08842e28055017a29a404580eb01a640042cf80c5019212c45e485b30caa0c74047829d087205b40bb85ff182a044434f81d7193a0cce19986328bff12c40e5869f022230c221cc4b1063a32840e5869f022230ec0b58d32853b09f414c87670afe1aec76082831e51051e02a814702da34946468bf91a3a072c047844f17b1051e18e824d0afe051c0028be917ee17fc3e841478962023c14c8c89184e072c98340c980aa171404580d32002088405e8bc90b3e3644534906b0192051c14e8c4517c2316c0b6824d181a16440d48c551dda3d0c13e429d80aa171404580d32002088405e8bc90192051c2cf906b049a15fc2c8861d17c631cc14cc49b0092113c1f5827d0eb610220a3c5c51b22057c0b0924681932f0c0648c7502ee318a064c5c51b2229a48358fd702a6057c0b09261187e30246a88ca503523072062c5c51b22031467c80550116034c8008221017a2f242d98e37053a0a6432a906b17aa0c2431940c59c6e031402a85c50116034c8008221017a2f242cf831d14d2051c21c80c9175632ac0b6824d183216440888ca30bfe05025d5c5c520d601540458221017a0a0c06990010b3e2eac0b5816d1a912eae18e824d0b222eac7a087d1180e17fe2ff86e29757001461e8bab04f910e60a380550b8a022c0699001044202f4062859f063a10e427a8455178910e60a380550b8a088405e8283063a3644534906b087201542e2808b0442034c80080bd179216cc32a912088730b0c1678bf5190e345c7a0816d1849051e2e28d91028e0b3c161843918a63f5c0b08d1698a701542e2808b01a6400411080bd179216cc32a8d9118a510e60a382c3059e01542e2808b01a6400411080bd17920a0c2d986551b2210e4629d12118a510e616182cf018a17146c88a6920d63f5c0a98bf5190e30942ab804503523cba0a3c5c51b22051c62f815f1a25051e16081471fae057c697414780aa171404580d32002088405e8bc90b6619548908c7081930324062831d09ea051c371876f08aa10e267ccd011a420b2467c4d01857a0b0c6804d1589ea2f165e28146986703fc6194cef8122386a605cd5b0936302a619c0fd19152f9625f843897bf0dec1b740a5895e125c26e8e5501492f7628a84ec97b7345c27a8d1497b30fac5ec4bd18c3a347a5e3cbc709fe)) (q (ReplayFast.packedGroup 6 0x242c4794c3f88e6119c2368b8b1a124b04683413d856e44f415c4135827a04d4463490b8a6a4782354c6350f322fb448591af0d5130668b58c18944b294c8b58a24987b125482a4c3ba43615b48ca8c39846a0ff42b74b258a660d92354c90d0d5229120ccc635116a2c943e0402d805a0662618c63925b516ae28c85aa84170dfc10548c581fa2312562c0fd15890ce607a8338962b408c3fe4025806a0092403c577162910e61b384388d3b0cd440343f98c721a7209fc647027d0c3631b87c083a70c341fc407f857a01fa0c3c1d3030d052618881488a130afc28440fb81f64d82013c1cf004d309e33d92d2984b07bc8ab4c1d859a406a462c4b111892b160e7907c901f476c4074a9da5c22b12451d1db11452866325911c94271e7431a91af0ada417450c8a1307fa190434e4a93952614cc54e4c1980ee2b3a2b7c0b924824af21ffc3ff0ade160a45ac6610f9a1cb43ce856d116a41724b2c92b12ba46844b24c179b3e128a4b0d141091e03947d489609217242c29a8a1a982b2a5c2998aa2981746b45958537164d302631a87c11c9a1e7c31186410c86160c54f4c078a2a371a602c95b0a6e2c725ffc96b0a6e2cb25fec3991f4d2fe69518992864703441914bf78cf619f4158455d854615725facb4f0c652fb65518535124d2496480853713c9248e54b8537124d21ae720916914ed06661bd8035003e228c4358277033203a247dc9230a6a14dc54a427584ea278c29a88fa9247248c2998924965746b44b249e7920614dc4f3496992d214dc5954be9870649c21a2c345056100ee32c803a97b314dc5804bc39fea1b242f74bb3a282139a592ca530a6629422c6c58d0c652c5620b92dc8b3340342cc4b1380b6017c0e24ae188322b82355c5330d561fe2585c6c920a92c260698f468b33099c16982b0875b0eb42cc4b0788322ad2570c57508562ad255cc8131c8d2a4620f91c492c72a444b1853716492a46820853312a90d168b182b483af18c4316834503ae0d0a546c5791025075e0eb927e947f035407282128ffb147427387fd09c928a61f98812942b0e048bd49618a5613148a0494b82a20cfa191c1ff0702064419180b71cb524de0bc817d09d6147497b4921960e2c3a2e2cdbf230511de3098535028d0eb62e2847687570eac1d680e891c3139c2728415102515f62be88e0923b151c0f4852e91c315ec40984e6917b07c4732488585620b1415a48819e7e139a408c1ef01d116ae10485aa84070e8c10147fd8822204a1f2c26f17bd0efe0a58038864324dc29b8ad680eb248429b8a86807701d401d874f0f9a1e746f683e5145205368d7899880eb0c843a787cb1aea1f4c35387cd1bda1e74141803b066201d41bc83bb0c6a0d540a68799077e17dc5ea894f0a6a362458743bf877e1fa65808537129d0efe31e85fd244a3f9481283251f4e48ec30f84b304320e7c07f8493117a30da190c74f0f9a37b43ce803b066201d41bc86350f320c841f283bf0bee02c447043e58c7a17f47f290252476013c84043bf961e14cc580432186f20834348886d13b905361aa8881110a2a4430f83b317660b0407f83e4807701d43a78a8d0f9635d401d894b162640dc8fb85350a761fa4585403b8f9635d43e986a70c7a2c4c81b85fd1f4e47dc30f83870a960b9401d8b0a80eb01d40a6874f0f9a1cb41908937149e40b41b281290a6a391c56d43218e9e1f5c3ab87cb0e6e35d43e6872d0c860e4489890f70ffa0d947d3891d077e13044cc81cf256640b419081ab102225820a6c14d00ea0cc40cb837d0c861d3c3e68ded142a28fc1c3920b06e611fc1378f4f15bd28fe3a787cb1aea3e9c56f4a158f9635d487b853b1ed9053603a833115ba0e447b6853b029901d61988a8d1572248451f874f206e46bc3e98537142a2a1c1bd8a910bee01d45474ab986623db429d8bb3152317f4547495187060d7e05881c086632f6458a8a91157218dc19889510d861f7429a8b110f8e2a4457086c30e560c1c1af81ab062e297a361c3991aea38ac6e8853b0d8528ae3488b8486632f6452f8ab9162a18dc548864902724a747b284eb16122c441fe86b50a660cc45f48b0314562f0c2944be988fe3e5458c435f97d621641af4be384222d925f0c1291c8d2f664d989a107321d3c87187cd0a761d048b38e3c80771a44106803a97ab17f403a4bcf8c6e407231fc5351c9908fe2b5863f0c6a08fa57fc9210a6a2a2a4a4c2590071251e4a385370a6a2bfa4a3c9490a66251a5e4c61d17492f165e2898c978f45a4816823502522ee245ac3fd227222d25e2c23b12ed2f0e1c180b124b2149c0434bb99f6a45fc0704bab9afa2662515ca2b14bd02e61c180b897373b241584a2b847628aa5c2c5192479239e3208e4c8037006c473478380361e0a3b6c01b0ed9204e00d88129013006c40443f980360fe2115c01b04552d3e00d90628027006c009483b803620ea562c01b25992ad600d925e91c3006c90748c780363dba451c01b23d1223e00d92b6911b006c866488b80364a22441c01b1e0921e600d926490eb006c935487380364762435c01b23b9218600d91b290b7006c83d44138036104a42ac01b20b1214e00d8eb0906b006c7f8483380363f623d0c01b1e9511e600d8d9a81d3006c0744039803600e21d0c1f316d506b61df826f05ca) (ReplayFast.packedGroup 6 0x29ea549d2fb15610ede8178bb286df1c5c30f41e79eae0dbc1db836f03ce0dd2545d26d21bd29ce073914884db09b41cc8a73155d2a1e96582b0943b35ac50e4a818d1a19ca53fcba908ae354253dc63722a9252e4a583dc947b47f429543db87b6396a4b3cc0b246e259a51cc44f1abd284e5098a86946b0b4c83b4a25944a116c22f8bae945f136426989e2944f14f44eb4a259aba11745dd4a1d9606135458849658a6e4ae248fc91f12c9284e26a8a8a8b7716ec5c146198d1e18624b2cd3908ae2e822ddc45719c50a266578bf10512333a18fcd2b18ca0c7c67443278b760c9a148c29123a5250e82b9024800b00fc01e8004927703d40fd492b97622efa423c847215d247e22f8455173d24366b4861d1a4522565d184571a7921ae26984d91529211e42390d890bf0ba44bc46a988563dc2190c3210d5214dc49d911d12811c9626c8a1916351aa65718ad7223a2ba22decabd0a6e24ca29cc79d1bda4174901923a85a32b641f9852e829b14e43ac848080ef3f345a78ab48077038405c82d10e4900a60a68077007600a403a892b206e14dc5a58a98871b4a4442f8e44829b00ec0148aa700ee18f44cc874f0f9a1e7428c8e4709ca04a41fe8f8b176901de014803b00ea2a944958535206d01d694e8029007601d454c8aa5241a13645474075807600a426a8aa4805301dc01d8029037e196428c90e5206e408c723813b0266231c27284190072258443991cb083e195c1c6863d00ea053432e87d30d4e134c2fe91fb142d0e36952824304f216f41194077871a00ec54f8641188a0e3401d802900ee1aa432e87cd0e5a291c7238129229e1464272841502761f2c6ba924d15391aa694e8922874317dc5ea438d80521d3c3e6879d20ba09461fe924e829b29ec29b891e80ef00ec01485191c9a19046048a42805300a403b814d040b141c872414d805240dc03b803b084a05340cc823504a2081452242518a6a2434102c779234d06668f58f831c9204cc09d88c6829b04e47c14029a06e01dc01d8199029a00ec33087cd0f961f3c3548dc5034204e410287410e5a00a45238a1d14ee453c1b1889504e2044c777812d071a2892014c79d00524172102ca81142628f20a6d03700ee00ec0a681998a0e06641028bed18c62912102c50f033244fc57f4199a41a2a220a6cc43029a19843eb87570f9a1cb409c863d1772081411a8a471f0a21aa0a6c6610f9a37b43ce8a7f150214d42b6825120ba30e448f4077807601dc81b88fb1522053454a84d31515053629984d9150d01de01d903711f604e4549864109ce13ac28383fd232a305201dc19913320c043218bb50252391c0a6819900762664321865d0f9a1cb43eb87570e8201dc4e7414d833200ec4cc864306022ed4094814d1b8a0d947c18c0a829b190c0cc899906022ed40948e47033200ec0a6899912ca0c043218bb5025219743eb875712863714513896b14720e845a14a27a35e28d456591aa92cb190c32e87cd0e5a1d043eb875700ed250e0cc803b133205344b28dc51285259695986430cba1f5c3ab87cd0e821cb460c8a35164a28ba0a6c199029a2be249cc399220d22d632e830d8f9e0c320a6c1990076053451344458136025c80c403b927206644cc803b0602190c198cb05176900ee0cc803b1272273c321899906022ed40948acb120a391c4cc83010c8619743e68741176a196445a8331166e111426c8acc916b190c4cc8301176a0d940949227035622d48dd49399272190c32e87cd0e5a06644cc895797c240b249cc1991332190c32e87cd0e5a40b40948957257e24e48d88b26927324e40cc86430cba00ec3e58d7512ca14dc1b24957807606644a1c6430cba1f3c4a18957164e2cb429a830c92870d9429b8b2a927300ec0cc864312862bac29b8e4c807706643218af50cba1f343eb872d0eae00ec5e3899880774a7401d8659127100ee3218af50cba1f2c6ba8199170a2e24269803a970b2c9c8d08b1e95eb06645c2929d15e92e160cc84d515d6066490684d915bd081632e87cd1bda1e745c240a9840a02a25c2c56d1fca30e481247199eaa48ec7a782c90e3106660cc86430cba1f2c6ba920095df19642f04ae58bc24a9249cc5f50d26361245ac38704b22a720ccc939116a0664321865d0f9a18d43968e4715ca04a496d902d121d2b9628c8e4721ca04a48168a50927324e445a4a538ada37ca49cc51917c2190c32e87cd0e5a314c485cf751fc922d65728199116a242c52984d9149d242e3218aef0cb61f343968635205a04a47c189390f3122d60cc8ae515de00ec45a84d914a522d645a8af3121624fa578c38715392b960cc913f0c8624e472641bf837e19f45c24199a53a066256ec5f32196167256dc399222906fe10481390a324afc0df84ed1f8a10ac8eb929e944b3bc436844138826030a0ccc19917122bba0cccb89033204e45128adb1f06134c5724a2582723e0c26c8a2495b349d42954a2595b24a9c56b41998c86196c3e68ded0e5a1e745c4819915b62bcc2b6905d204a416c1fe823515ca15bc51241998c862e240cc84d915b906660cc8ae7254e2bc20ccc6430cb61f3c0cc4add8cb61f346f6865906622b7461d924298c7139c272812907fa444a604cc0924462ada629d02d14a901de8b4898300ee26fa622c9a912e246bc4c34c43934e))))) (q (q (q (ReplayFast.packedGroup 6 0x18f47f243c5903a18f46e4838f125e257487183b30d4a073c29f82c907910ea61c988d8872b40dc48a83938a3208a21b2c3fd0ef244b2197c07511ee0cbc8f083fd0a0e262c5c38ab686c701d4014432f8c6a22d4311901c86473cdc7a38474864318042d442f994ca14dc48c429d823e2f0212bc6470d6908ce0e88cee8463059414e411d823a158a06bc3010606267203ac23304ae0a0c1dd801d0f8e08c403a80d711460be206bc74f0f9a1cb44dc8e4513f204a406b42318462081c09c909684631f1c11842f98e9e1f2c6ba863d13d221144208fa7240a0ea491242f1a166151a140c74f0f9a1e7482e8ded0ada0a02168c37f15d22662140c5fd16f909fe53d8e4c84af095c11991af12f209fc8d788a312f909fe51591af12f246bc44388ee846709fc3a787cd0c6a08ca13fca2b04ae263c3a787cd12ca23c212ec5c51f6d095e12b801d145601d212bc01d0c7a2494726423386c6264a118c275206d01d64fa88a313c901c60b584ec803b0074571801d00ea01c428381dfa0462b84272407180e2077c27584e5233a25848a0816d0a3205bc55783f7108d077e03a801d0aea10ac20c807fa0462ad2038c075003a00c61848fca803b00745488070803b1964018807103be1a4c06790230cb2077c018807100ea007409c9297088e184401286a915b213ac01c88c710ea0644319886b01ce035413f8a95200e0be411985e101160cbc4958d2d112a332467f8d111a9e032403f401d803a37120efd29d00e1007600e8abb0856106457283fa814b03cc05241d78c662a34273407180e2141c0ef873d0c7a19743e987a9015a08c481b81d7128d077e7af8071006218f432e87d30f52141c11881df1c9a0c8481184e50452220420c8067007208541aa865d0f9635d43e986a70f9a37b47d38ff50bfa2f0c902838707260e548fd8f691cbe0bac54e84b30e36219436642318c7a19743e68ded0c6a08c496d8e4d09a62532118d0370fd214dc286895c83bf2c7c2868b0080e319843e6807104ea168a0ebc72512c501c67af81d700ea18f401886610f9a37b43e58d750fa61a9c3d4831d23c2077c1908071043b2c2c45640718f9635d43e68ded12aa2f0c88a923700e209bc1c382e906122f7c51641df95d623345978b1f0fd210c46f290a10c021c1426d84d111aa077c7fd821d1e49075e33087cd1bda2ac48f040ad966e2482038c7d70eae1f343a0872d157e0e345324067833a0b42018d2c503ae141c03a86590062019c1c080710bea450c1e2842b083208c404b829510f200cc0564067806201d432c80710bea0dfc17891431e8e0d9411893030bc20e8c87a834b00cd08a65d984e709ca0fcc4b0407183ae01c428380311d0e3a9c27284190bcd01c6018869103ae141c03a90131d4e15842b3876d079a0f5c19f815109cd00c60eb850700ea01c411483c5006204e41038c1104ad08a60eb850700ea0d2c09c8207142a40f40c1407180ea196403885f506fe0ac415c825d219e026c2ba87c9262501c603a81d700621964038850709ca3044168407186960c247e5807083af1b7403a86590452075a056c0ad007243d414085e0846317d417782b706ca178411842298bea450c20c842b078a009481180ad156a08a20ebc6dd0f8e075c753832310d704e494b85e686cb17d41bf82b7013615d4061865522120d9236ec1d70f8e0b9432c896723c1179e2a392ce86cb106443541d78bce0e0432c836503ae450c33d86dc83af01d40eb85e702724114570486b90ea18ca3e4c05d160d179e3e3827523c10a0618585e683af0d943e4865900ea1784140867b2286165c0eb86310c5a10ac09c814b208a2aaa140c7c907020d9436e425d8bea0dfc15882810bea0dfc12e82b88f931f1c32c861106ca17848f08c0b0bfa353a12ec25d0c5a08a62f090f480e30de41d19199045218b403842818bc2450c952828083af075c2cb425d8bea09741bc929506122aac02e914286cb0d2c03a43639036263a03ac07506ca0d8c0df90291576107c4358a12878b17d41c083c486c701d41b28af50f922a446e28a89233a19848f082d10f9a06143a0836314e214cc53a4363936a14cc54c8363142d26d655283631435228e29990368f93290452292a714850f166c292f31576106421583fb04f20ac41e288a287f721cc43c803909c62fa203acaf906ca009403a8383206a4bcc57a83fb015a030c88484190072107c87a86430cba1f342fa86590c6a17843cc87c90a0e2b3495047c987061f2429989e915b626d21fdc19707f60b440614af986ca2bd4321865d1c9a1f343968af909d604a48168bf895f3190c6e2865d0f9a1d0416881851c7a26d426a89b89577030c09ac13509d51f2632180bf200a0ac417287c915762b6c59347c98b4e134c2fe8b0e815b17d42bc88c7015a1f22571c41f15c52bd60df836495d31a44108886c86cb4b141b24ae38baa47c2566c65d0f9a1cb48c84acb922a47821b2cabd04ea47841b28a88957b1f1c0144ab18a6e134c3f4894d987a2532557c94723c1127629b849c926309e454342818f922c2414048f78a6e23da46cc93111b12aae463863281b3026c04b80cd01b24b7a10dce250435157602d855c8c9f23bc29a897c8c9b1934550864b15551936326864f1681186e925861a855b01041564a95a2764aac2954a7b8c46) (q (ReplayFast.packedGroup 6 0x12c42278cd117e2320c6708ceb011e015c35d835d19da0b0c504435d8212334403784b1020e320c0808bf1011e015c35c80fb19be0d742008ce894131b1c0e585b182c231321aec1071906073c2d8405780ae1a8c24b8ce507e60d744ce46a396c605b460f45b180ae04045f8808f020e320c0848cd1096201bc07586a319ca0fcc0b68161183e31340d4811106ba1af435c86bf1c2e03ec38087d116fe337c0fa831d0b6233a21aec35d16e6164465746a3896201bc0808bf1092e023c0838c83021233440758a09195e011c2af828b0d721afc35180fb0e02337c2008ce90aa20b9c0fd4a098b22147c2f149e5834a149c63e49e18f6e157c1418287195e0b7466749b58fbe2e0a4cec4e3183d0d7621684e309222d8c60f42e38bfa0d7417187470c461fdc7d340878456021a2a5c54b1fe9260e0e1826f1eb1154e2aa855316f10e261c481ac92d72b5401c46f384920bd465e41ad8de604a4722872b0e5a38ac3a881ad1ddd1bce05883831f6a070c0f886f2913b2c14722435f83e2136a070c38f016203843a8872d0e823914897889a81c349f472e81f105ca0d7c070818511390dbe7d387f30d4e44341b7918c92d318e480786271b9525964fa89ef12ca27d44b489010a6a1fbc8c0899492d327d44b484d513c925a64fa920d12cf13644ec4965a39227fa46cc3911341210e53f845f11b1129e253884292c73f9c6a080a51805256e0498f0c92a728e46b3430786060c1c4c3494d8ca2471a4a4c67922ea39324a3ce49046a49521a6c6510bbd080e329868f069a080c6ea414b8ca2052a49fc5750ba619448e08f5d01ce0b842219128903f207c19e4937846a01d2499d23f1e0d24ae22b8004827b04f44e54921820e363a1c6c7570e6a1d1c1c64919949a293a48bc245048600e2488c11116e10016002807c8b8714f42e1408381ea020a078c21701e248a2482c67d0cf60bd472c8853056d16b694a85ac8d9b1b3485048f78be6445a477c23b1e2123b63488ed68ff718e43fd41c7838e1f9240bc5b71fd91266724801c881b126420647e5895e124c3f244bd8db21d9427f84bd25fe2dfa253c4a7102d236622a8ba6919725ec17489c6918f039c74c48b5989e43ac15748ad9f424222451c653150122567728d388b3b10942ce486ba0220c6a338c4cd1cd5166604d90d711d9052e2e98670827b0ba44bf40a98bc24a9409e85f5256200e4099814b040e02a449b454189ca106440941799e2605e209ec5e1254a0dfc2fa82452286165c2cc805d0c5a150409e45798bea15e4121859a8bd736842f548658a322ae420c84e490b304e42129282908b3be4420c8db0a51207646d8de30945201e40385792209206e2b9900e900f201c4098f828f5b14ec3d64819a31246e20ebc4e51102106443a81d68fd318e44ca47c98bba32f23d4c2f50bc632f23d2c63710351de64fd8535120d1db63468d708e7b191432389f08e6f15fc0a385351712184a392c51f0afa13942738f651e1e461451491408e37266411d89828e2f194c16c833e8cff19ec33f83e686ef0ddc86347058c6e1aa2101c30907464b1c10145398a721e9236ec53d07951aa632586010d511b3671390c68d6b180435546a98a7a3a8a2f5d005150d179e5908431166116f64be850b12f5158e2b185bd22b6171678788128b7b158c12c85ad861201da1dfc5fd13310d0e04d80970569098632a887525020d0c13083be8b5341ac25540a9827202a22d1c5fd0a71158e3f68f0f102625222a0c3a321dd14c61e2802887c337fc1f043c5843e14c496a83c48a6314c42838075046a087c31e865d0f9a1e748d285888a6301d411a90b50a6114fe01b911e8a6301d411a8baa89b73914298889a8743092403a421f80521d3c26d83c506fe1f4c1d0821e89b7241426d90370a6a27e226dc3c506fe087c1e4c5f71b110f163a787cd1bda1e741dd83c506aa0a142b69025240a1c5c9084285850a260a1e2c74f0f9635d43e6863d050a0f142b68fe507fa0f245fe83f914110f263a787cd0f3a40942b68ded14164814908823724390f1651186c3143d0a163a787cd0f3a46bc4cc856d204a18f42fe8284865f03fc6c6421f843e04fc11a90b4843f087c5208643027e08d432e87cd0f3a40944cc421f827e08d413f8537027e08d43a787cd0f3a162420183fd216a4ae44889031122904fe00e832f027e24f481b413f865e00741b19037027e2c7403a8ae714c6232c4a9874f0f9a1f2c1ca8ded1aea16f410f8b2c827f0cbc00e807506c62b9c5318a97027e2c721b1c32f003a0d8c49e88e7003a0cbc4f74363865e00741e48363206e14dc40c895b12d61d3c1e287cd0f960d546f68d75043f136c29d85410a7e14a423f92050bfa2f0c17582e90bd6087c61b44dba04645dc4b483d79e1e456c55c413f86020e44723812919e240b409f872a879301d400e832f110e24fa1e2c7cb1aea1f343a0891712660ea694888591bb504fe6ba8737027d0e563e687d70e5a1d043ab838c87273c3c58a432f865e0e4c13a8e4d0c8227821c9c32f06c60e4c1ca91af12f24bac28c83091c8e3b0c272888102520ff403b8f0122262cba1cac63d133209447f2436597c244b2197c363065e0c2481b853709323c041e4896d0e9e19543e685ad0c650cbe1ca832f206e46bc85a8537046e0ea41b283c50793) (ReplayFast.packedGroup 6 0x72c03483bd01f61bec060893a824701e4034805f1906009c50580eb01a21a74091814f19be0c2c0ab8c1f030600fc461807d19c61ab4258810d020a004c6688ce5012a03ea0abc02701a2048c0a7830b06121a7466f805f1906055c8378ce7044a06845d94225839a3bda02fc05f19c2033406a80d3106a334406887a117e2041c5c1824b0922125c45f8ce48317009c06980cd05060a2c1438caf199e0894031887304f5017e06680d501a620d466880d10f422fc40838b83004e18bc50580eb0936062c63e8f190f6e069c141828b183e32bc08f805f0f06093c1f4857f2091062e06880d301aa1e845f8849b019a20d466881071706282c3db80cb804e18c431780d305060a1c0654127a0063392065c5ff199d02f65c180839416020a013c18b17e2041466882a503162fc40658b830206320c505808303162fc405e8ce70206320c2ab810519a2009c07586b30e0210040938cde857b110c0fac46319d5062e0fa80cd01aa009c069818b190620d466880cb1706282c51487b68497282c3db828305160a1c6578ccf00c6092c2c88cea83f312bc67241f58922009c24b8ce5093622fc670418b81962e0c01e80bd19ce009c50585571bf61abc35986b70d761c043c2877718fa062c24b81f48317282c07580a309ba12bc50b40cb8196338c0848cd10c3a33b4675846b102d032e0808bf1011e041c641810919a202f4673802701d6062c24b8ce50a4e31f40d281c9019608040c48c1f02320af2065c4b100de155c37586e501961bec17381f8831712c40838c8302022fc405e8ce7004e282c46287810efe1da43b986bb16c6307c0c58009086a0b7627a82bd82a631320c5c10117e2041c16e8c82817b009c05e8ce3057a2fc40c5835d19c2126c233435d831611bc0848cd1017a338c30e8ced06ba33aa233c107190612c450580eb0c0e152426e877f0d761a8a0c5c2bd017a338c01380d5021a1e4c641410d97e22e0c01e84b1141603ac0f885c1021a1af437486ff0eea1e0417287df0d5a062c26e87770717125c193cc7d03eb149c672418b811e12c403780eb16a6155416e849719ca149c63e81a5039207d40c587710716361a16ec0eb01461fac50b42bd817a282c075810117060a6c67082bd00fa00fc4ce42bd8d5a009c05e810305363384641810519a2338c258806f141618746768ceb08da0a7c66f85af1df90a7e1c383bd01f60f74454429b820a33440808b8319c612c407580d501a6114c2cf861d0c2a33b205ec0d5004e02f467540c18a92181a05ec467064e3be2013c02719d2135406880d301aa154464187a117e2042c66880bd05060a2c1438caf199e0b7415240bd81a2034c06a855119061e845f881071706282c3db402799d202f4671829b17e2009c6418107014f029c5118ce4814f041c5c1803d0966282c74b80d50922126c0604027811e01bc2598a0b01d6035405380270efa1374248849709363394060d1cf19c1029e14f84b30d422e0c0848cd105820af466f8ccf0b6a1dfc3b986bb014e33941f784970901029e07580d30c0a157c65782231eae3dcc141836b0182029a302c491093618122daca0b01d61374248849719d616d467246a1853e12cc50580eb0b821e0426e8491092e126c672860599c20fcc5d6429f99da18746688109021601bc302829e8b83282c156c6b10fbd0a7e641808f1416009c35689b4853702f46718ce9020a334414f829b054b1874676429b99d233940818c83039e0414668810117060a6c66782bd054a1a8214dcce502022e0c06985c1055a0a6c7ab42ad97060ab465745c18d5a1d941528e94853f041466884b3141603ac14f86ad0d6e1d943c285c109ba18741f48491175a33b214fc1031906073c0828cd100de12cc50580eb053e137430e849119d633b42da8ccf16be1f943b485c08b6b41a486d85b50c651f960818c8302022e0c50580091bf517060828cd10c3a33b40808b830f7e0a962cf8ece853f040c64181011706282c07587810ed229140828cd102022e0c06a82c3057a33b466785c1091e43c401b83e9053e3dcc3df859f054917060808b83093e28b205ecce90fca02f4672860511b6170467640c1834a31f205ec4b31416287c3c0877f0d621dcc05e8cd1020a04244da8bf0817b282c16180c117e2400c67087df017a2e0a060c101170633ac67680c1145b47346704a1f941603ac26e849709262fc4670810519a20b0c51647e599d2287c5f88101020a040c5c18cd1149a18745218ced19d6339406087e519c129365c18c83141603ac522c0690f021df43588027000601f2521c61d19da39d46754a1f99d212cc50580eb01aa023c50f8c4d00d607643b886cf0efa1d3426e849b19c2150c2798a399e92339a50fcce90966282c06a80d3019a287c641810726fe2e0c668803d1d2e126c670861d145b33b40608cea94472e0c01e84b31416125c74b4a1f811e33a42598a0b01a6287c013806900022e0c0848cd1144633940528a2985060a2c1438caf1eae333a511c069170602246cf4a1f941603ac356877d09ba126c24b8ce119ca367c2328d771705282e06a844d1416339c22d845519c23b946714a1793ca3392505cceb1416113440b8a0b01aa33b450b8f4919c1286e0d48e031e71285e22e8b830212284e30e8cd09417113407585bb19c60424080810700de))) (q (q (ReplayFast.packedGroup 6 0x4b436886d70dca1e3c0868ce909e21534288410d8026307c2938c7d04022db4641410588aa063467140ed81e6004c60f804519ca125c85840a381e6004c60f804501462e0c0768ce51cf63f7a076c0a31706001c0798013183e011404f80cb19c61b4c49540a381e6004c60f81731906058462680ed19c612c40828ce5014601143c440a3813a03cc2a88ce9098a149c63e84d500d6004c60f80450002028c38481870576204466f4105892e0f62076c00702e6320c0b08c4d0396004c60f88c319d2032c2a88ce5092e1b12003c013183e01146708f191dda2e0c35e86d5000e116c67380ed0259001e6708013000e307a076c013183e04442d840079dda1af436a80f31fb6005400340cb88c2367a052cb83195e492466840a18026307c0d48551021901de0098c1f03da078c0f48c4d190631f40d1833680cb025425784931b19004e065801319c602946738455027201dc2a4800101422e0c07c80650f021ac43c58ceb0fbe3c0c2898bf1195e196413985910836178a032c0a519ce1154092806517e1028667180a519ce115416e89d508e233aa009c0a519ce0fc40098b8308ca054c626810501422752009c12717e20fc4009849719ca130c15e4013814a339c22f87df0d6e1e1435987010d5e1aec07680770a92137425984b5095e33a46768ce50a4e02744f08c7d19a21ddc0098c82824f02946738127170603e422f81251d0a1e02093c0610002119404541258272000413980a519ce01dc2a480f908be048e248849f03f21372086c0ed0fbe04343598ce90e0223a208fc1d10db21b943b88e091fba0aec1cb831d06aa0ebc66f411b88ca3bd208cc7df01da3c5a086c0fd0fbe1abc35986bb0e023f7c3bb8326820b13cc7798ce88197029427240a18002116c22f8ce1170601840454077814a028403b8ce3019603ee6cf852881973bd42724077814a339c22a80a113aa13c427a8ce9189a04ec099813902a207b408d8c830aae230427281d300ee2c342a384cd1f5d028605284e519d611340528ce70002106c23884631706338c0328bf1171209ca032c7df0d661adc380878500ca13c427a8ce9189a054464185570eee0e2c46240658fbe1acc3c686ad0db201942888ce50aae15346418ce902a2149c0508c4c814b147406584910149032e2718ce1019605b45c18043239a1abc3ae90a9080e338c1f68d9f19c9032e22e816d170502962718ce1014a338c0b68d9f1706339405ec45d0086029e8e6849307da429a052c4e319c2000422783eb027205b41398b8317e2010c8e6849b214d019622c806481431ca463e40659d6e1f7a02fc3bb170603e4048805f078e0f5466f8cd105824e3a02fc05d000238342508caf200e3eec1508cd119ee333a02bc60319d9011e16b84c71d89009e0ae8c4c802712d42598ced111a33a2003c49b06ad0006000852b004e001c0d083690026337a003c00119d2282c0038bf1008e320c0838b8300ae1534673805f02ba31340508e8f00ca31f2050c2ad0dd101960858cd1020e2e0c50580cb0fb1017e0008ce9004e07540ec81db18fa313466f83351f89015e0238c83020e001c5f88001014e33a2023c00717e2000467484b3004e282c0758551039e004c66f869d189a011c67080570a861d3438181f680af000467480d509fe13cc51c8ce2808f126c90f8eec8027000467486831e6633b2003c00119d212cc0138a0b01d6040408281031706334464180690aa2001c34e8cdf07ba0ef41608ac50df60a7c0328f311161001e0008ce90206320c2a8810101d6313419b86ff0d6202f2000c0271416017c64180c1000233840038b83239a010c35686af0dca1aec02b8c7d008e3bb4717801317e1011e0238bf100023384003829b170647343568759200633941fb883109c9015e0008ce1000e2e0c8e686ad0eb2149c09340478002338402f80071706473435687591906279409340078002017c641810117e2001c0d48c1f02da1392009c10519a20ef466f869d03120464626400780023384013805f190603040758109020233445f88eed0d7e1c0430e8ced08023aec66f4001804e017c64180c1141603ac0098b83021204046688bf1011e000467388c308de338c03784b1000e011c0b68c1f037a011406580a10d720a7c3b88cdf05861004676404780be320c0098b8302022fc40008ce7000e11bc0848cd1004e282c07580d101a6011c34e8369189a31f4744805719d5011e6688c8319be0f74750400783522672000c013170604045f8810919a2009c02f8c830182282c07580d10aae011c0d081a513ca31f467280cb1d0612bc052835506da00040038c37199d011e0098b8302022fc4013805f1906030463b87030f0a03ec02383f107e6338c6728497118903ee02f8c83004e030463b86fd0d76155c0098b8302022fc40848cd101d63cbc051818b092e0fcc67240c1839a072c66f869d1899011e0808bf1004e18bc0668047008a32bc60f811f0fa9004e02f80790246004c0c0408389ea0ce2009c05f1906048c62681cb00f201a401380eb1186338c258810d020a334404186b116be333c11780c1012a02446728c7d024a004a060c02700f2017c64188c319c604340828cd100d2048c62681cb096203ac04186b116be333c060843919bd030603c805f1906230c671810d020a33442588123189a) (ReplayFast.packedGroup 6 0x1c670801900c5001e00c8b830002006c64183f1088646fc07384ad099233b4674800719ce117c2a6800b0c3a081c72b8cd0800f00041f88443237e006c641800702ba00042648ce919da12b46268047004e284a023c1d900322e0c07c8ced00d2001467280950026307c667904d12b60b2435886c71cf21dcc2698484804f00042648ce9189a076400c8b8301f233b407280e700d2006c641800519ca02540098c1f004e1ab435886d90dca3a344888cdf063a0f3471f83af06b631f2013c001099233a462681d900322e0c07c8013183e00fc034801b190639e40138cdf059e134c753800f0506420c5f8402781ce3c2a00cc001013e006400984ec8033006c0b98c828017006c641800519ca004c60f803f01f2071c03e8ce10d6e1e1426e8491092e1e445f840018036320c000815d00150006671801b19063134013800109ea05cc673400199c6001467283ef096e313400c804d087600042cf86108003338c0028ce507de12dc6268019009a10ec00086db0ee6412c2414001800a33946718c4d003201343a4844d07de12dc0138013183e0444037809500024ad45bf8729242a0c746748c7d19be3afc657804b008e120c3ba869b043238fc66740478002026423c8005008d01360098c1f0222001467283ef096e00043b3876b0ee636ac24192b516fe1ca490a831d19d231f466f809908f2011e71f904c804f2e0c00c85bb0026307c01f800519ca338c07c807d0d5a1d643f54019989a12440098c1f022200146728ce307de01bc00d8c83012a000424b849317e2338402e8791200e06dc0d08c7d03a2009c07c80ff170633440b982950546339c6678caf09ea36b410c8018804f07440098c1f0222009c36d86e70311009e0e88013183e04440028ce519c612dc037801b190602549438b7f09ea33a467381e302e62e0c2dd803f00fa017c08f86ac8037006c29d80050a51006e0028ce5095e009c6748057014633b40508cdf039a009c6738ce9000a339404a8013183e00040238b83007e03d46fd80a50d660b1c380801b0aae01da023c0a319da028466f802719d207c4009800101fa013402382c70152006a05ec7630dad0136674800519ca01bc671811b19c2124c02640a983da05f2023cce9014633b426680a119be07340138ce7000a339404a8013183e00043b886fb008e2fc404b80a9034631f40f480e905ae33441de855703f502a60e6800519ca02543b886fb18ed028e051804717e1029603480a48147009c67480570142337c16781cd000a339404a8013183e028c5c18069007e03d4052cde91bf5028e0518ce10142337c167802719ce33a408d8ce300de07340028ce5012a000407e85571f1a3b2c3c281a102463d1a026c00519ca0fb40098c1f009a41fa051c02700264882050c02719ce33a40028ce50026307c000804701fa155c5f8809708f233b40508b83007e071c22f8dfb19c21ab435b861d00ba1c543c28cd1024602dc7fc855d0506333c65782190fcd02860238bf1004e339c674800519ca004c60f80a319c602946708493014202a2052cceb08e20292054c49308a1029602380a48147000404b847919da07bc26480e905aa284a02bcce7089a116c22a8ce11dea338a013cce9004e028c02b80470b7602968358bf080af004c60f8ce901522e0c01f80f500fa1ab437286d9000a33940138ce3096e01bc04a804717e202946268111039605043b8805703d207bc63e8cdf072e3b52052cce9014a011c5f8805d012e028c4ea802719c6001467284b707de004c60f80a9170600fc07a807d0d5a1d9421b864b00de141c04a800116a607b402b81c90182073463e8cdf02423f1423c833b19da0fd42d08039042a1a5408a81170c56140202bc097000a339425b83ef0eca10dc037809500021dc415d80e9099a015a054c0a50146000497b40a5800a33940138ce3096e0fbc67080a50d5e02a421b806f012a473407e8b831412167c15d86031f3a33b2054c767014b00140a18ce48147028c2368cea814733840028ce519d611cc031c0bd1705009e00988c309d50016002801309d5001e0098c1f0222009a002c00b0026307c0518bf10196338c00380f30352069c6418c7d02e62e0c2dd80050d5a057462684bd00c5028e005851d0002127c803805d016a0fcc1e780cf0026307c0518b83007e068400580cb19c6027422b80f900fa1ab435787651bea04b408780150222044c01c87bf189a31f4952859f03ca053c33385ab01521a4a051c05d0002002c237808a81431d7c3c088c4813f000499640638a4e33a2023c013183e06a4003400b8026139a003c007014a018c0768b83001633441a38283024d002e0768007013e0a0c005844d0b760fc47538442801703b404f82831706001c05280630026307c051811318fa02640888c4d0016043c0798045000204643ef84970d6233944458527044633a466784b30142320c02382f319da337c0ed895a81db001c05280011db233aa052cceb014a001c0008d8e814b0294092809f9706004c60f80a3022231340898c7d000e027c3ec844d0b76117c1f88ce7088e110c7e2815d0caa3a9c463873307060712051c013183e01140518ce701da04140868b830da61f7a093c2871cce333a092c283013e00040528feb051104360038001265a028c67380ed020a004c60f804519c6)) (q (ReplayFast.packedGroup 6 0x2fdc0578279007101362fe836e808f38fc15a4041a20e229c50c403f86f2379a013d105084a47ac09a401b84e20b8a00cc37904ee0e941b94017870602c44c180b8802b1804494401388c6378a005c2f50492005c00c800b002646bc00d87a90f9246bc00d80150c82264200ac5a7002a264200dc2e9131500660058013002e42d44b740178032002c4ba801705d2004c00d87cd0f3a13941fe905d0e35006e32e864112f5006600d8975002e0ba4009800b0a9225ec2de83490f9a1f2c320854905d200644b783fd0b02478432783f91b8a25ca00cd1950e35005e00b8013001626448d7897a802f25d4009800b0c8219742d387cd0f961f5c25a879d0e5a1e1c3ab8027002e04a400c91af046e08f481683c30d4a20a44138ab7176a07c407e81cd059e1cdc3138629060a381479885830d3e14ec1f585048033009c005897512de00642a990fc804f002c00986410b4e17e417a85e3178a143426c890d003714640a34019849225d422682e9105a20ac4c886410cba169c8f687d7096a0b3c3ab8b6b01fa3e340e6878509ba12441b181a11d95005e005865d0fae1d5c00985a70bf21f3c2268a6f04920bd400b85dd0f923444616801906a5005e2d38a6f04920054298865d0fae1d5c2d385f90f9e113400b8d11185a0066025801902e205dc0af8c8f1a4631742ab80fd003500666168d11063a2e5c07c8f0300321ab462e80270db224343e88175191d005e18e89750b3e19743e685a70f9e005c01f8047009a010445e817a809b12d4226804d02c630fa026c5f9248e2e5419680f9183a3362023c42f0a0e11d41fe8fe50e3500fe18e859f0cba1f5c3ab844d007e141c013804708c613b2023c31d1722342407c832d04b6335a01fc44d007e010629181470e6e43f201fc59f172a347c07c85bf04b63362013c9750a0e45c40bd40178bf211c4239846b002e30a46848bd1009605c40af850b191630cc62b801b8f1206ac3e04017802e341c68e815f09ea315200bc58104fa1d9c3b58df51b56005c013815f1a1a006c611402798b6303400dc4ef0f86045418990fa802f13d461592470fa205c464640158cba1f343ce8cb1197a16246bf83530ae20c7400a8b7b02ee11ac0af8cb9196e13d462440158b3e12d407c8453239a32dc35685bf1c0e1a6465640138016092417a813d0026006c2f18015002e0d4c18e80271902059c0ad8171183631245bd803f0c82142c27a865d196e1f5c231875707862f74579403f807e113495a8dab0d660202013c00b002a04f44ba8c0f0785005e09e824905ea32c44ba83c30ea21d4c39687cf0cba18943208b6102520c5c53540158036178c22685dd0b3e004c09e800b04920bd4013804700820d4c0268b7b009e37ec35686af0eca381c3ae801518920cb40aa832b195a306c65982cb04be005c5eb8cb508c61efc65b4015889a37ec357875d0d5a1b645e69309002a32dc231840b1969013e021803f196a306c2318155196e020c624404d809a25fc11c8994809b113402081f10b3e141c026817b065a0cac02b80f51bf6096c3598cd30e0207342838249009d015e283824917022e3410b81cd0596097c3878701009f31dc0d08fa5027d013607e844d008205542cf804d009e015c5b78b99172216e498484f517021b8437182171be21dbc873825e80af167c6fd825b0d5a1b6402b85b91a424c2462f405798964c2466b404f8b3e16dc2df8b9904b63372026c44d008205542cf804d16de072c68a8b9108c62e3c0e5806b03e211342df8b810aae12d4166814700ca08cc7988b930a4e2dd2026c155089a167c6fd825b0d5a1abc35886d90eba013402b804f0b7e312c66a8801081a239a02bc4bf2612114c62a404f9bf61abc3ae86ad0db2346c62b85ed1799013636c859f089a096c03481550a0e118c0268cd718ae0ca40e58801179a2f6c0068e8c809b1b643b2859f1b2e4c2462c809d07e61712020c1f10b3e141c1248cb10302060c5c5804101ea37ec12d86ad00021d942dc85bf1a2634245f284bf086e365c278845307d2342c6878d07013a04ec4048a8a808f07c4283831d06a6060c09480dd1329009e00d85e3089a17742cf813d04920bd4238846b004e32c46838d09009e0a6413e83eb17e61d9c76e903c804f006c2f184710026141c038401b802604f400582f51a220d4c00d831d1a22092465e850712fe265411c8027172e05ac0af8c2d18ba04443e886db1bea27bc3208e4d035604b2013c1f1063a344403c80f5003201ec0bd8c5d0d5a04a40e586d91002050432083051769006e17a813d1a220d4c18e8249197a25d400583c3191e1d4c0b3815b02e21f3c6168c5d172e197402581110c8205146d586b301f201ea00cc31d065a0cac66d91d51a31004e09e82f500263444686851d0bc5004e09e800b0cc21f5c3ab801312ea0f0c17a8353063a00642f18d2302de058c0bb8c2d18ba2e5c3e880f51c2e1bfc8f081ab0aaa0cda00cc44d0cc21f5c3ab83c3199a07343e986a70f9a1c7c8f0861f0aaa12d4167801b1f0e214407e8018803703f4433886900331b3c765878510961372009c13d04920bd43d4851d1971002e17a8249130a3c7465887a906a60e4c3e44007956a41da002c6011c6500060028ce1000207d40034005800e11340098c1f00322e0c01f8005014e3392003c00519ca) (ReplayFast.packedGroup 6 0xe044728dc52526224432481970122025404780930bfa135488788d1070e02c4905837307a22f9a0a2c87b11ca14d431c809501261c8447541438a962662023c3dd0cfe011a0a0ce69057104f601c8873226904b68c4824c824f0c544c9412384420b1204ec09d1de5047e4418370813b132477d85d71b3901e63d88de3144900fe1a8803f1baa261c34786770246176401f8079132202744ca8079023e42843f986a70c021a3c1e586cd0c3e10bc1fe82e508ea0f9c0b284e8813b0de44ca809d1311047e01f853b0a7a047c4c94123804a00fc26c810f8f8e264a04ec9390fde1e747ba90c6807f1a3c33b8dd5007e028408785d91342136404e410f89ca028401f80790d1e19cc316862f0cee37546c989a50c020ff431c841b134e14f436686ab152d00fe272868f0cee37540918f2d1242043c6c7803f07b9048e091868f0cee1764012861909ca378c48f412389ca02841fe80790ffe259486391110f4501e6272807902461ffc34786770c32375409685d913020ff44d5812713f904b63e3861913ee1a3c33b86190bbe0ed4347861902461ffc6ea84d913420c046e584d50a6a360c8728954824f0c0411d8cf480f31a3c1bf90350d1e01e41bf8d7b239e1f1c48e852880f31a3c33986771baa18643e3863b01ca177c208842109ce28f4093819700f1049e1dd8fa906aa2a741c38a03009a27f2091c7c70c32048c532812589aa264a091c9930c32375c26c8a5c823f08443478564821f3cb449083e6815b18dc3f4406180c240da033c9d90a1e047a030c0ad253a141c030806709ca043c091850d167a25742128537163d048e4ec894f084a2f62087c50700ce13941fe84e7025218f43a787cd0f3a160c3138bb51331019e28380670c7a242a033c50700c2139c09484e52046019c014874f0f9a1f2c3968ded1aea087409181df1e1e238408741238a0e048c4ec850d1675048e07e8425046a0c6c17c4067815a141c72840618a0e018432084e709ca375c09483fd083e019c7f2810fa31604fc11a90c30e9d019e09f8235133242d45ff40618a0e408c27384e51bae043c03083fd0822107c09f806700721e0c113863b180a087c7f2807f1e022cfa056c507245602b4287850b02462752056d22b0a0e408c27384e502520ff409180ad132603745449113023e03f40eb82350c7621aa091c4e507fa139c8118dd70822107c0878c0b027e019c49e87830c763f9208fcb3513b1037e27583cf0a5d031e06d8b4f0ce103064bc82e91389027687280c6805739044dc401f89aa037c01581210a6a06841aa853d0c8e15243f69029013a18dc7148ea304ae0e1c1c785fd003e48640608a82803f2ab457e856306963c3c00f826111c1027604e802b09b244fc4ec40df81be027401581210a6a281408f833d0fde4ae482f8966823f037c0908a05013a00ac29a853d0c8e417c4b386371d46095c2fe8aa90772448a06fc4d90a6a1c14300809d13b2167c015812103420d5429e861101be45f43548b5d0fda3bec5ad84330fd61dd43af840508362d6206fd05f1691027696284d9005602741c78399024214f432380df0fde1a148e48adf151e2c6421e8b1681bf00ac396889d1bda00ac04e812106aa037c48c409d824214d429e86471c861fbc3fa872d0e8237b43cb82050ab23eb426c809d149e037e52f868f06a2037c0a58a0d13320bb452e409d9136068c722402b823e00ac04e81228057068426c802a8247136456b41218a6a43f208fc1a106aa046e28e810e823317f45a241159f660d343b641138ca2377a088c643105d043e6eb8228821b02648834105a56221e207ed0e5003903d629d8712813f1e643f787510f821cec1c8918707820bac04f40f38e6223ba076c63714a5032e87488b48183408c39240b9a3d6201a054c63d0c99029e9758ab4814b00cc14e4025814a3e7c01240a5814a18e44c640a5814a275c01589c311f207cc4ea8a270c8e14d433c8ea30eae1a5a052c98d0056270c0128d7311b22684292868d014a1cbc81681f10e5615946ba9020814b009429287fe805700ac01284f713b6275447c898d0c7202944eb85350d51029601280a18d1e2f8a03dd189085900ae28f802593be01ec4e9802511f204fc29b823501462632012c98d014a08d403d89dd13be028441f90b513b2020c0128419240a245c01540a580f6274c4ee89df003a0a044ec40a1931a277c03d8075046a028492a89b2814718d44a440a193be01ec4c68075046a1d3c3e680a125662682050c07b131a274c618929311f101ee05089df00f602941bf90bb11f223b405189d6814b25dc4c689df235e27642128add046a020a051c53521fa275203dc98d13be1d3c4e180a311f20e544d980a10c7a124441c883d00520c2403d8fcb13b5028e05190bb0141028e4ef802b240a2772050c9d913be1d3c3e6898d235e25dc2fb85a313b902760f9881e80f718041d9912b00f618fc04e409f860244c487b8f911b7613040e79090813b076c25982c1065d02662b587ef0fe21e743d390c7089e235200dc3990035020e27291a909d500ae01589c281030c5417f863280f718048e14079870206440da83e080ef0df48998dc480e3220c1d5802880d313fc50d40658aee166a031ccc1198d017e50289f30862277a02ec98712e208ec4d440579e3a3322027c37b0572)))) (q (q (q (ReplayFast.packedGroup 6 0x7fc0c741a787221cac3968d750ea23e3c87b41a58a6e028a062c7070365000e062800281fb03f46ec8f8283471364012419d86f640d20c8c4d30049063609f8235127a42d448a418b88b600920c4c5fd168d061e1c78e30822f2984378910080230e3400840c58c6e19e439a87990fde1ce4322856b1dfe44c481683911efa43dc7189187022e183c30684f90189060e30091fa82fb494c1c687f682e7367c252404d8c8a0132031c063199505c6186874e810b04a404241618bfa05820b6c92f03e20e3c26d41638c7248b400140278bc2009a0b0c7af0fe21a1c192415f8a324394034802104f2090c543415d945e009202bc24900ad055e0a3802a82ab390432f8a7682a32fb423b865e80f7139c28e807b09d5052e02185e0828b360c2c9919c805700ac4c9412f932e39044de40a5843641b2042c4eb252e0fea040c3010c864acc11a8331003901fe042819280b70df40cb82f707a5010e02185750caa1d3c3e6872d093208d4040404380b6107427d80610086283c4258a911211010e02d80a500fe0d2c021407f883a1d3c3e7863514a2094c548890e80b7016c5a5812f00fe029452784d314a102961749205133101fe02d8575093201fc121902310c901fe50784d31419016e950805b083246740528aca80b715d424c807f00b6027c0a0407f8aea01fa0a0ca5b132504be0a082d1025d05064c98a5b0aea19548f5812f221242ec7c1837f156a496c2d687ec825f15d424c8655103102962ba84990caa20648f585750932442485d8f83014a158a04fc5f32535000e001809e81eb000c70240eb800621fa062c00318810246001872280872b8c2ba85d500864aa402485b280871754021841d22b235042ba809108c2165469a867b0926052c4f54091883e17546cc8043012210748ac8d410b9210fc220865523e234d423e849300aa234c43a8e390681024602185d50aea19542e690d304c6175421f85750b9a10748ac80c508c2119404840c58baa350420e85751952165469a8dbf0cf6124c86b814b166502462ba85d50b9a366423e84230b32001a021c0430aea1754954841f0759010e2ea80910bf21074220843f0b920004030844d0afe0c746a3846108d234d45d1848f008635041f684930cc210243e987610ec61a9c6f886b70a12187a048c5750122175420e844d0afe19546a785cd21a60124220843f174612d40308d4708c232a469a8dbf091e010c86b930b1a8102160b7884680d315042734053a28213aa004d06b1806014c0758109020e34440348085018a05b40a980f50006326c63381cb00d6351c2ab8c031b3e3504257849700121bf436382e721b900263b986bb0902002446b40c580a602140348107193604248358c031fce30d409780c51e7a1af436a814116ce319a0a0cc03186a3cf435f870102c2351c2ab8c77039e352c77a8d9f1a6a116c4b140699a7a01a46a380a188aa0092034c00300a60214258806f020e326c0848d1101d641ac601816102da319c61a81cb00d2352c09780a11e823cf41dd83bd063a1ae469687711b520b0c6a7412f9a22300c07ac283051640fc7338cc880d3072c2a8806880a7022c02992f709d502f60a08b22814341ac0b68c031fce308461a409b85b6026c42a8ddc812b43d420985e08127104454e409191ee0072047c65323fd005e094801680072174001809501263d4c3a740038006028441b4003800620a4048808f03e207cc42685c710c5023e17491b5011e024c38f828c8123057c050880d0006201404a808f01263d8c38e87950bde2082046d1411f05004631b8678801b14dc3ee40038006057c04a8093001a00444108151011900460488095012614d400881af0dea1bbc3d58e2b0bde3e2444f4011814202440498145112500360018011001902360af80a10122024c4058f891019004604a80930bde1ed43a380110142055a008c095012617bc3d587f30f6a1d1c43180911f1248044dc8d7310f90036050800310c60244049889f116e238c7c4838f0e8e23743fb864701ea1a22001c86302be0dec046816302aa000c41088cd11c614dc14791328007057c04a80930bde1ed43d987ab0df21dec3f9920102ba200c008800d0006024404a808f012614dc24e8f931ef606c4269840b017a04ba0aec863119235cc444415582aa05c426a815d102905c626a88cc82bb025404981af0dea1be43d5815c82c702341bd80a1116e22ac0508863012a17f426a88b10d1a40d445785171166191c2b0856d0f5902361bd886302be028404a80930bee44cc04688b1101a22dc29a85ef0f563e4c437408d82e20234431837b0bee44cc188819d216628f2046c17110c611241bd85f722660284046809501264b4c0b1813d153a149c1b58401184a340c0be860110ad05c6431815f06f617dc899852902e6060c0b8882111c607cc0d786ef0dee35d43aa86970d09060e8ae8529091602340c14173a2ba14a4245808d02e6060e31d864510ae05f60b1887317e905ce294886306f617dc899817111c614f446e417189160254049910f070e2a740b1c0af0bee465a0afcf9f10c505762f886210cf1056e0e0852b03c628f20abc89321e621ba0a2cf5b10dd02860a280a110c505160a2803f8a3e00fa0aac5350a6620520a2c095012621ec4758145114a43cc0a8cfa30e8905164758145104a) (ReplayFast.packedGroup 6 0x10c47e80250642240a014c01d11e2009c32c85f3227e1094012914311fa143411a8b05234d009e00d874f0f9635d43e68ded00c226544fa802706ca26ec7db89ff04de2f0a013c01d00c224044ca874f0fae272c013838d1375009e030801b0e9e1f2c6ba87cd1bda1964184800b0c7a27fc04f8fa6803b006c3a787cb1aea1f343a0872d00c2196400e8995004e272c00583830c7a05b44dd854f249a27fa013ca2b005100760148a2b004e0e0c01485f5088a006c0218f5f217600741218245019e17d432c85e1005649cc2ad8104805719642f092b0804f006c0218027003a00ac00e82350e9e1f34396812f00d64972015c19706fa0bdc6dc40278036196489f802680531d3c3e6872d00c219644c989f50052011c8f389b9005608d407e4047808e01844fa89930e9e1f34396801d046a00ac18d812900b5011e427806113ea264c3a787cd0e5a42ec00e8235048609140158085063500a6424874f0f9635d41dd863d13f200a41418ff51f4e48140ed82c101d500a603089f513261d3c3e6872d1b8a26e4720823501fa007200dc0290146011c00d8067132625f44d389b901ae0e640888743251a27e2033c1bf00cd006e0238029014601bc4c3896f13120c1c00d899880df019c06b806f227e020403a406f80f608d485b404780520184023802900c228ac03740a38052018405582830146068451580a713e9028e055802900c2011e0378ed1008e4bb405140ab805202ac05b80bf00cf037403340bf86f223b403a80bf0102221c4784081846a02fc04081a511e502fe4c78081134502de030806e815700a403080ab00df264c03789f4815702ac05b8c0700cd02de106869106f246f403a8235256621b44d640ab841a06a2023c061008e2652053c0290776029c5158849134e06ac4fc40a791fe011e7af804680df02044d3406b8e9e1f2c6ba87d30d4e494c30091fb12e5018603580a7027e04e4079806100d6029c09f838301561d3c3e687410e5a1e74037857f09d6139c1fe905d0b06266431189cf1ea214cc4fc80b7032e05b44df40ab80d601d4053c06f0e9e1f343ce82350b120ff4201802520621614313872d0f4a049a038d0ed004901be037874f0f9a1e740358075046a40944f4406f80d601bc09f82350e9e1f343ce858907fa09fc2bf84e50a320632037c06b00e21d3c05390370a921f346f6879d01e60e0c0d0806100de41742fe91df247612cc1f6814c814f1f2c6ba87cd1bda01c40358061014e17f406f91de814f029c575407181e60dec01483090e9e1f3c038806b13d1029e58f8b27067a2b02038c63d02c101be3a787cd0e821cb4560899902da2baa035c0710a6203cc035874f0f9a1e7403783fd082a109c2c190c70ad2029c501406f8bee4bac03740718a621d3c3e680f30f3a41741fe806b25d603cc2fb806f894612ac05780ab00e101ae89f8025021e1d3c3e587870f9a37b4396879d01e60a0c1ff90b5046a08f405f856d20ba0ff42b7812109d6014c89c8061025211fc18b8625060a1c64035806f0a06225a090c0bf0e9e1f34087879d20ba0ff43968b4c817f14c43a787cd0e5a043c09a8e45025203cc3ce874102e204843e58d75047e02fc32a896d0a6a0ea45a28ed115f504d607985310e9e1f343ce872d0e82043c09087ed227e00944508ac7026a2b442b58320826b19547878813017d048600b89be80e317dc93d8a9d091201c206cd01701b1043e3a787cd133203cc2fb85a281e71d3c3e68ded050a17f491280df8d9248ea06ed13f074102fe81184eb244e09641fe8875017e160a05bc51505fa02da05fc5690c6502de06f81bc813f0e1c1f28bc2811725d44cf89cb131642ac4e64083832611d4012407f847603ca034c14b0171009e0218026802f39047228235002d01563fd91f300b9011e0148083157a01fc03d80672046364402a906b048e29a4045837f00d203440bb80471479020e55e807b00fe0154033803720d6022c06a809f091e181c294407f80ce020c7c18425004a36f46cf807e810701840418abd00f608d40a0865f0c7a23ec726408380ce01ec05b8061010600a432c92ed0c7a0e0411a820702724bd494b84eb122e0524846858d0cae02fc0a08b77066502de0148381010601ec033820702722854589929709ce02dc06a8145091e071a041c06700f608d4012885923d6109409a90bb1b8a020c4c989471371020e212850f0cc247843e58d750106050a03dc067003a13f4577859c80cf00a43e38061078a043c03d806702a201840878067236e0f144938aa302422a7a033ca2b078a019c31e807b021e18d432d87cd0f961f3c3968d751b8a055c0aa87c100ba152c3618ace80f7043c1e28025038a01ec06e813f046a072428792b3154507261e2893d23c103760d1810f038a0f14551864301ba1d3c09487cb1aea489c36189b904b22a749268b4280f74b5403a853f027201ea0e2c1c903960834348837f021e1d3c3e6872d038a21b409483c5039a2a9a0e2c1cb041a1a441bf81c5055601d20e6c937226d072e34892f08393043c1bf83c901470f1409f82352566248c051410f8346043a0e3c5290ab624720d9c8470049026604c90a0836307041b082b4800718e400141af87fa1b320d5c74f0f9635d431e8fa7240a47dc1cf839d01d506a61c089991b8a1a44436418f86fa)) (q (ReplayFast.packedGroup 6 0x1324365816d025617746b3840f014e01d2027c4490bee0c441bd8873009e02bc44782b7091201b61b6852e80b718c402d802b085221ca02dc631061e0c442098150809b01a4023804d00da006c2b685fd000618e400c804106f63e4c3cc88230f561fbc137805b1f6e48ca036c5f5125a26dc2128150809b011c00183bb00320dec141816d0ae619140a2804d003617d402385fd0c72010430f82e5056209bc07b404d82da15cc32281450bfa0d540b0879f0f4e01341ef90250c3e235403682bf251603fc258872701221c341cf90c88007055400d804700060c2404341458f761ee46f68d7500b5021e2fe856d0c6e0064020837b05060d5403487c50fba1e643e0906710461eac6ba87511b8609bc02d8bdf0c4a191c1c38315138e051434582650782086425c82eb010d000e0aa801b00320104001806882ab01a400c863900820dec02381550f321f7418480310fde1e547e0816c82ab01a400c80410c721e643f7837b008e48cc81a86931f4e0e1c970815e817b068c05e41498346264a09fc0a10243035c5cf40c781ce41dc06340f782da03dc023408d811a264a07bc12b103502c694e809380323712043c1cf186d006694e837d032e00642fb80b10dda1a4c1ed8343010d00660498047032e14bc295801908fe14ec07b4093832e0df43498f6101260dcc150815a8127065c1be8387024209e415083670382070c049852f008e11fc6f7816d0caa41c48fa848f251e04dc6d34121870e011c0cb837d06ea18bc31883090a5e14ac23f9159024236a46f782df0ba205b200cc01906fa4594297852b22b23a4c8fa84c5006e15ec8bc82f0810f02c40c7819712a20064105808701d21224296412f8a5e11fc7bd412186fa0dd41b981ef1f7903de8be816c80f704d403d80f7025d03ce0c880f280fb113403e411f889a04fa08ec44d086d00962688024821b115c01240df88ba009206bc45f0049029e218802481330de408f4007800e0b62049c37b1159023626a80f280e714cc05f407196d62d44159405ba4223efc7d34053a392011a020c04101ba14dc040404180a644fc012804102ae146492290230a8a391c2728bb300b63c3c221849f0f8e04740bb83b1029605ac0b28c7f01b9014e0ab80531696006a029c04702ae014c09083bf0c8e09442b685831f2a1e6c23f8d751efe14a2029c0470ada055c8118053246601c41bd8449184e493c1fe84270b0621cc3cf816080e3055c02980470ada146472384e502520ff42c187a30e6a2ca481680a680b714644704053a04601041eb815680830104040815700b605b400d804102ae01cc81883fd218e1b343cd853b0f2a14a423f9055008d01060b8913f004a05b400d8041008e2114095861100a610c403d8121013208ec29d8d611285014e2ed8d668083010489f85f700a62074012844902da05c4300801b0bb604341c3913f004a309c3088a9d084e254a020c15700a605b402081911ebe1454818801b1102104457880708083055c029816d00820e1c04680730a2a40c4440809280e7006c0b68025013214ec039408d82ae05b43008f5f0c2200940aa88450bc2359a020c07100363d7c0128047008203aa038c10d00e20dda029c15700a6023428a8228811b009402980df02ae023497680d681bf02dc29b809e81af05b406b853701e605f406f40d789a6035a046c1570a320eda029d13f004a17dc0b68053025e05c400d8149008d014e023913f02ae17dc6d8802502da014c23f90551bde1ebc1c787a71432271a029c529011a014c29d81af003505de1d8814b108505c6212924f02ad052650c85fb0a71050e39e8d7881eb271c1c889a48157051c4ba91610c2501e603c802480cb0c0c18080aa80070194001806681c30194042825700e9033e89f8080807702c41c18047019e26e409780e10fde1fe40a486550952056c787803b228e46740ca883b12d503863ce919d07fa4172067c0b10706033c4c98121071e170c40f833d05ca07c43f787410361033e1c180e0802f1cb43a08016809715b40a180df019e043c08886470a6614f43558e610606368c714860b0c12012c6c082370736138426f84d701e9057e1bd85f502bd006e00d8a0080af006c02b405f8036017a0b6c01b1409055e00d877882ab006c2f3415180362872095c01b0255052e00d8a848293006c56941458036237a0a1c01b117104fe00d8512826b006c550412f80362b22093c01b1671048600d8a6c8223006c559410f80362bda082c01b153503f600d8a3081e7006c53340eb80362c8206fc01b15d9037600d890681af006c4ac40cf8036296205fc01b13f502f600d8a36816f006c56140ab803629e2053c01b1441028e00d8944813f006c49a408580362702040c01b13d501ee00d8a3280eb006c4f9406f80362842035c01b123501a600d899a80cf006c4e84065803626ba030c01b12bd016e2698f5f0049011e00d8a068087006c2fe8a3a805717cc20b8064805318040c44027a0d6364405e401b80361d3c3e58d7509aa009c014854b206d00a689f89e8804f009426c801a803b44fc0d1401b8036009c00e913f0cb201a200ec0290e9e1f3431a801d25b6263a00ec01d027e08d43a787cd0e5a1f3c31a831b0252094c72389e28053009c00e801b0e9e1f3439688f111fe00a409f8235062a0c6c31381291f02) (ReplayFast.packedGroup 6 0x3ee018826c81ef00c451f40f3806223d2076c0311b6d03ae0188e8081c700c44ba40e18062304a06ec031119d033e018923e818f48c400140c5a2a2000a05fd125000502f6899800281731f6c00140b79b6a000a058cd99000502be01883848153148400140a78cee000a052c66f0005028e3348002813f1a34001409d8cca000a04cc6630005025632980028127194400140918a36000a046c0311281021e01883b0810b00c4109408180620bea03ac5d3000501ce2eb800280e300c417a406f80622722035c5d9000501a6336800280cf19d400140658ce6000a030c66b0005017e018893280b70d3c00140579b1e03547724027804e0922029c037009f21cc13c8bde809b000c272841102260274420404b89ca1064872888109ce17d4121896106f624c2023cef501f5010e28f800280833e7c001403b9bc61392006c0030076010428b800d09ce439408a816718f101060068148807700ec0068140807700ec006803f0c223be41df80030086145c0204043800608c42e34041808235940868bbc8083035c0508bb6807f1c4c001403b801a050400fc0030ca21db428f8c7902ce391a006c0030a36003400f800303fa2654001851b09ca0ff489f899700061d6c36689150a761c4200fc5d7011d00360018031001a271c438803b14ae48c44c9801f1496000c328851b09ce139444084110266218201dc003006244fc528853703fa295428d84e507fa1d6a006c00d227e290429b8125000607f452386370f321fbc346923114920d6475a400d8006146c0fe913f0076264c346923521ee35d44c780ad001900ee001851b0bd214ec29584e7030a04a408b4031807e000a012cc691a9a13cc6a4401b863e33f485180a4803313d44f8401782d601e2008c0030cde194403c400b98f2000e00880690c720064001800b0afe011c00b849121763e0c02081290f3217f43fd91a312d239846e587bb0fde187c10c8111013e18947d383bd0189005e0088069003600640018017022200940208042802f005c0208025a53a006a00bc01b001600447af80190006005c03486390fba38ac3cc87ef071e4a440c2805300e9006e814800b0022006c20f85790ff9006e0a88011001642ec7c18041025201a40cc82350ff50046008800b00763d7c0c880250082006c005803b1ebe03cc31c87c50d4e03f40218163016e0414018818302d900ee00d8094804b002c09c84eb083e006c94e81508037002c212919d0082002c7c1812921ca006c0cc816f02d208d43fd806f132601ac0f9807080372d2c0054017832202da008c01900cd002e00c805b009644fc0128011016201a4005805700b6012c00b85f7070640ac01d801a802f005c3f780190342052c02681ad1c86043a025c05b003601a4008863700be02c400c800b0706011c025805700e6013a02fc01900b6015c008800b070601a400d8637138e03ac0938533009d016e94e801080af0044058808480a7191c7bc86888023006400580030082006c31b87dd1aea014c0348057010a004400d40578032000c030809f0c8e0e3c02d40538032000c02089c70146044400f810f00d2010e5f08e60804b068c087400b801600663e3801917120064029811a8033014c00c805f00ae00940208151008e01a4032804307fa109439f801a8087010431c86790e6a011c2758129063204cc11a8d5709fa11fc00d90670476010a012c081004a01ca03dc06d04550096040805300ae0064023806900ca4674212801b0ada12441fe81a12466160c076879b1c5601ec26f80bd0346009411d814d0b0d02068ce83fd02a2109400d873f008d015e02b804125aa054202bc0690c72014c00c808680a7014c00e80be80a7024c02986390119014e02087990fde02fc02980748033017c32a80570032097202bc09100ae17cc04a405780ae0252039c0730101024604880958102135405f4091a27e015c2128c170b520d2c0d94057a27e178c048834b00ad024696a80dd00ea02fc00f8084810f038405f405f810e4b1402f408780be178405c87c702a1017e3e3801b14de05b403a80bf0dba017c35a80ce80db038c6e7405b9f4e011a027c38f0cf2061c39a874706bd01364e3813507120182015c1a3028d008e442822117ed0066101837b252a006401180311f6e09e4096402384063edc13c83a306f64a541a5900d067e00641489189025a252c94b880e8033000c01183a706f6066c1b9804701ca3a4413780d101320c3c318862f22ca00b400c80410a5e14ac23f802b1ef6006a015c0c30826025477a914c8047000c00c837b0056034c07382ef074a09dc76982af016a008c2478529009a151a015c02b0f8e000a026c6910422424a015c019000601a4026862f0c6200ac027830900b641dc03680910152021c07440918c6218bc4478a3500da021e31c80410a5214ec338809080db006c023804108fe3a4c8ac85d10256419a015c0a70046013400c802b015203a405a848d00da0aba015c02b010d02a60018f33008e18c4317801906f6016c00d80a917ee0abc08183e306d214bc295847f22b214ec8be912102d902a600c804104de0db409740a78046000c026806906120c443178019111e123431c80410a5214ec0638091815204ac7514087809a0c44184862f00060dec2fb804f0046122c297852906da38ec158888f018e))) (q (q (ReplayFast.packedGroup 6 0x25400280650cf619f4082800f0ffa010401085ea801f000489f8005812a0194088802b001100060008005009218440654001800a00047e2806f06f6476c1b8830f0ff900160008fc5002a040c067869d010e026c6d94001802a01bc0248001070e040c067808706f6017c97480cd030220cc0bf8005006206d40dd8131026e0ad4157813d0bea14fa002c09f016e1124104806b052602b4157808f046a249444c89e680030004024861080030124000814d0002005406a80e5000a01040224005899200fa000c00f0002012400c8025006a039406a801b001e012401680010032005426280052416011604290de800b0dec04f80650c5e2f7c05e800f00020a84064800517a62da45d24035801e0124016837b23b6005401a809f00ca18bc5ef837104ee0114074820f0acd01160ee8180806b003c024800100320054012874b0301006e0078049005a000400c8015022e049c00d885317be18bc032809f0a8e0096002802501e9006e08b810b21bd00560378049001e01ec08b812701ba042409a88530036005401a802d17be18bc187806500ce04bc0358b22806b01ec0938049029900b600081250033318443b8d27003234a200ac01b00f60424093811710a604d402480dd05ca003c000828302a63f140ac814f037a090401a802d01e6112c67d8c911a5e21dc6178bfb002a0234077804521361b0200dc07b01da0a9c15480af00363f14295401b80de44fc037807b016a019c235810900a2045c09380ed054e0aa405780b9026a012406e927910a6003c0008283259202241b9804b017e15342fe801a816b01ec02480dd022e04d4093810910a618bc5ef80ca815f02f403640978aae153464c40899f8a06dc0dc817880f701bc03d808900de029c33d867d05720404028913f008202d2044c06f227e025c053867d206601bc04480af04461ff2057c0a70cfa19ec0208344812f01bc03dc47109c901be024806f00f6002405b85df0bea02bc0a0407b80f6364497c8065014e18b406185de80df004c024c093016201cc032806f0057049c03d80c701a23b9409f400f8092003c627802b012e024c089806502462fda04bc049001e025c134870b1176008402980cb800a034a007c049001e00ae08b81270fc5003e024800f012a019433e867b00ce04440158022801f02540338111201a003c03980088093032c04a811100ca019c013867b0cfa012480680730b7e0024070813e80930adc15a804905a6402483c8073027d032e62780cb0126044c032867b0cfa0a5c01140d3824a34ba066c1e103d6060203dc12701d501be04980b100e6019401bc09f001100be89f8056805701ac004402980d6000401784bb006e00ac1f785a5023a1d9c3b98487200612042f28495179e00a201bc46b0992151c3a5926c800f00bc133826b004200dc1168095000d015e0138009005e00ac02b806f01fe12c406b80df00020afc078860701a6350c03d84c5019a151c12a81ed18d103c63088d4c81bf037c03682e11a99037e0178267006e18446a191f51a99035e0138009005e00ac02b861d00dd03360138c99192a01b426285270176151c63d8c9103da043c623826b09ea1f84000406f9a16343c262860700f6034c05d8547190a344c68281ed059e095462840578056009c278854d13d900be03980b080573424004861d1a7a34fc03986108013009c037802b001203344908057005e155c0c889e2819b01bc01380090142062c6988d07102e187406f402b80de41ac013802b02e60284037802b004e062c698402ba5ee033401588e080df01bc009c01300f101be058802701e216dc03780d7179103c609f8026810313c40a44027804e491c04080b100e6024c0328127018e03ae0848d9120d604ba063c0c7112a0342013c081016201cc2db8d39004e03ac08480c6804f020405885b71a7216e4000809300ca19f433d80730226167c68680c716aa41ac0138c0101e23312040c0f71a8a181c03680d30102491a07bc0f713e214f44fb40f78c2218046a440df9a92062c69b40d380da3e72009c0d1018e004c0908d3881a303440c580d71739034669980df1741031e050810d1741031609c80f6817f34bc01280fa815f041c04f80b700ca248475f8f6a811f00140a1406f81ae2e2a027c04f01ae02845d3404f975204346a8402f992e0284649402b815e03540688037006600bc010800b09ca151c7b285290a56067c05f808f019e013c8e8802b00dd02fe01b8021005e00cc0688f6501aa02bc00585470a56067c439852909ca4744019802f0042177c5a78d9280df068c0a2899300de3bac4d340af806e035422180af020e03540698617006600bc0108079169e02fa057c0af21ca083c083808301aa1d2c8e78528815f177c06a80d3006600bc0108093169e3c3c83b86170189012e04380fd094e27b201cd023007221cc02580ae8153031c054861b1c21053674e84e482970c8c157403180622f2a07ac03101e903660188b9a815700c4055408b8062022a03bc03101b1000e03b8002811f023c00141498062232a0a2c03123f1030601880c08283171c0014135806248e2097c031120904b649f8002825700c437941278062231a092c0311361045e0188e58822b00c40f34113929a000a088c8a30005043e38b8002820b00c42224103806229ca07ec0311525) (ReplayFast.packedGroup 5 0xcc0298279270e00246d0804d0029002609c800902f5005600380cf00be052a005c00b02820014001800108920572008c00300020674002400d808600642734003800e000c020811a8007010c2728125010e139c0238019009d000633e867b000204140024001800a00043fe8021000244fc33e80110cf62e242f54001800e19f400a80110cf6003400281050002005c2be801b000629f48e04001802a003400084e6803719ec33e8007000a041400a8011001a005c2be80030b9d005e00a867b258a433c958812c8003005c000401982d6000200ac0a30001004e04e800080230264000400f80d20002006c0610001002e0008175001342b4000400780b60002002c0010086002c00284ed02d6020a002c001000a10ac20c80070b16163c051809d0086139c3408133027200e431940058002001c05180050086016c004805d01c6051c94e8613034e255c00640098012001c2ef8e7d000a003c00f8144801f002c004804300e232e40508cb6801700040048007000a010c02d8071007616dc03a824900163bd4772803f028a051c0818cbb197e1a0c659400b80861392004c0070dbe0014004814500e2010c9628249028e32e408f878d0d662dec89f80f900fa00f45f78b8900b100260008043215a002a003c001000e0024723816b0151002600392c5000a051c0a2812a800f010c27384e52046011c000804309ca04ec099816b00b6004400b80990b96216a002c041003a068c96280050252002426a8006801300042a4805b04ea0152003c00d1225001602184e68003010c00040038cfa19ec627802305a61ef406c40018002000c04980b100e6019403880368007000c000800500e20022002c4e5016e027c001801312422d92001c0010006001405b806b0116027c2b084e709ca002c29d812907fa07c45f5898712e226ac03f89a8800b000c9628005000201c41248007011602b489f800f1962427402e400f82920514060861d0d5500160a684cb0992040c0738001000a01ac05380670cf619f4317862d0b2e04540654005804e0004124806300ba038c0a383910a9a34aa001c001012a0444033802700d60924001861108c6053426484ed018a025c0a380051995000e000809500ce01ac124811100e2000c003800f1a1e331c0a2913f01c6135442f400f822201b42a380bb03da043a003c0010492009c038854d028e330c0408cb0800704440008071000611fc01740038c22039406a80e701b6133c001913f182213942088ad880070444000809500ce01ac032867d0cf601c48cc8003070e02cc02b800f000e00a2007c00104922d5c0558cca800b180408c40018002)) (q (ReplayFast.packedGroup 1 0x1c048847a800f000c00340098006001c00180910c35001e0218078800b010c0524003801a003c00880070026000c000800b227e001403b87fd0042) (ReplayFast.packedGroup 0 0x8003000e024c0024007801a000c004852911b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27260 : (runProg 6 (evenMask 217) (s27260,get4 s27260 0) p27260).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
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
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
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
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6625 := (m.poolC false [33, 54] [57] 0 0 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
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
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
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
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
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
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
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
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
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
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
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
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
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
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h52 h54 h56 h63 h64 h76 h84 h90 h106 h107 h109 h110 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s27260 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3967,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u76 Z790 76),(R (R Z5181 u20 20) u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1718,(R Z6997 u28 28),Z1718,Z1718⟩,(R u63 (R u56 Z2830 56) 63)⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z4321,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1075 u117 117),Z5437,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1893 u45 45),Z7400,(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,⟨⟨(R u71 Z361 71),(R (R Z4915 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1239 57),(R Z5659 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2212,Z7672,Z2212,Z2212⟩,Z3472⟩,⟨⟨(R u76 Z597 76),(R (R Z5068 u20 20) u84 84),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u126 Z1542 126),Z6807,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2570,Z3691⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4107 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),Z5220,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1753 106),Z7100,(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u57 Z2935 57)⟩,⟨⟨Z268,(R Z4408 u117 117),Z268,Z268⟩,⟨Z1112,(R Z5479 u107 107),Z1112,Z1112⟩,⟨Z1969,Z7464,Z1969,Z1969⟩,Z3326⟩,⟨⟨(R u65 Z424 65),Z4954,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1363 u28 28),(R Z5723 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2285,Z7717,Z2285,Z2285⟩,Z3534⟩,⟨⟨Z652,(R (R Z5090 u20 20) u84 84),Z652,Z652⟩,⟨Z1574,(R Z6844 u28 28),Z1574,Z1574⟩,Z2625,Z3780⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4145 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z887 u20 20),(R Z5316 u90 90),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1797,(R Z7156 u52 52),Z1797,Z1797⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z309 7),Z4488,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1137 7),(R Z5538 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),(R Z7522 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3378⟩,⟨⟨(R Z514 u12 12),Z4986,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1389,(R Z5809 u107 107),Z1389,Z1389⟩,⟨(R u63 Z2420 63),(R (R Z7757 u28 28) u52 52),(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3591⟩,⟨⟨(R Z702 u110 110),(R (R Z5113 u20 20) u84 84),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6884,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2651,Z3833⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4182 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z958,(R Z5366 u90 90),Z958,Z958⟩,⟨Z1846,(R Z7248 u28 28),Z1846,Z1846⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨(R u71 Z329 71),(R Z4614 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),Z5596,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2099 57),(R Z7589 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3428⟩,⟨⟨(R u76 Z581 76),Z5036,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6731,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2501 u104 104) u110 110),Z7827,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z3639⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5139 u20 20) u84 84) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1655,Z6906,Z1655,Z1655⟩,(R (R Z2717 u84 84) u120 120),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4062,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u76 Z797 76),(R Z5193 u90 90),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1735,Z7018,Z1735,Z1735⟩,(R u63 Z2839 63)⟩,⟨⟨(R u76 Z185 76),Z4327,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1082,(R Z5445 u107 107),Z1082,Z1082⟩,⟨(R u109 Z1899 109),Z7436,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z366 71),(R Z4921 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1274 121),(R Z5678 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2247,(R Z7690 u28 28),Z2247,Z2247⟩,Z3498⟩,⟨⟨(R Z621 u45 45),(R (R (R Z5074 u20 20) u84 84) u90 90),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1554,Z6815,Z1554,Z1554⟩,(R (R Z2586 u52 52) u54 54),Z3722⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4123 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R Z5254 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1757,Z7121,Z1757,Z1757⟩,(R u57 Z2947 57)⟩,⟨⟨Z287,Z4423,Z287,Z287⟩,⟨Z1118,(R Z5499 u117 117),Z1118,Z1118⟩,⟨(R Z1975 u110 110),Z7483,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3339⟩,⟨⟨Z440,Z4961,Z440,Z440⟩,⟨Z1372,Z5736,Z1372,Z1372⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R Z7737 u28 28),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,Z3550⟩,⟨⟨Z663,(R (R Z5096 u20 20) u84 84),Z663,Z663⟩,⟨Z1585,Z6852,Z1585,Z1585⟩,(R Z2634 u52 52),Z3789⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4161 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5322 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1816 u107 107),Z7204,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u7 Z316 7),Z4527,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),(R Z5557 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2021 71),(R (R Z7529 u28 28) u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3385⟩,⟨⟨Z519,Z4995,Z519,Z519⟩,⟨Z1393,(R Z5858 u117 117),Z1393,Z1393⟩,⟨Z2454,(R Z7765 u28 28),Z2454,Z2454⟩,Z3609⟩,⟨⟨(R u7 Z707 7),(R (R Z5120 u20 20) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1637,Z6888,Z1637,Z1637⟩,Z2658,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4231,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z967 u84 84),(R (R Z5383 u90 90) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1853,(R Z7256 u28 28),Z1853,Z1853⟩,Z3115⟩,⟨⟨(R u71 Z333 71),Z4702,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u56 Z1197 56),Z5603,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R u106 (R Z2186 u105 105) 106) u122 122),(R Z7594 u28 28),(R (R u106 (R Z2186 u105 105) 106) u122 122),(R (R u106 (R Z2186 u105 105) 106) u122 122)⟩,Z3445⟩,⟨⟨(R u76 Z585 76),Z5042,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1485,Z6741,Z1485,Z1485⟩,⟨Z2507,(R Z7851 u52 52),Z2507,Z2507⟩,Z3645⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1659,Z6935,Z1659,Z1659⟩,Z2738,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4075,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z803 76),(R Z5206 u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u106 Z1740 106),(R Z7058 u28 28),(R u106 Z1740 106),(R u106 Z1740 106)⟩,(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4363,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,Z5452,Z1103,Z1103⟩,⟨Z1924,(R Z7444 u28 28),Z1924,Z1924⟩,(R u126 Z3306 126)⟩,⟨⟨(R u1 Z389 1),(R Z4940 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),Z5691,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2264 u12 12) u42 42),(R (R Z7695 u28 28) u52 52),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,Z3505⟩,⟨⟨(R u109 Z629 109),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u63 Z1560 63),Z6832,(R u63 Z1560 63),(R u63 Z1560 63)⟩,Z2602,Z3742⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4131 u20 20) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z856 65),Z5266,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1773,(R Z7129 u28 28),Z1773,Z1773⟩,(R u121 Z2962 121)⟩,⟨⟨Z293,Z4443,Z293,Z293⟩,⟨Z1124,Z5514,Z1124,Z1124⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z7512 u28 28),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,Z3353⟩,⟨⟨(R u76 Z467 76),Z4972,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1377,Z5745,Z1377,Z1377⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),(R Z7741 u28 28),(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,Z3568⟩,⟨⟨(R Z677 u30 30),(R (R Z5102 u20 20) u84 84),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1601 u127 127),Z6865,(R Z1601 u127 127),(R Z1601 u127 127)⟩,Z2642,Z3806⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4165 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5341 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1820,(R Z7238 u28 28),Z1820,Z1820⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z320 71),Z4547,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),(R Z5577 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u56 (R u40 Z2036 40) 56),(R Z7578 u28 28),(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,Z3412⟩,⟨⟨(R u76 Z573 76),Z5000,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u76 Z1439 76),(R Z6309 u28 28),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u40 Z2463 40),Z7778,(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3615⟩,⟨⟨(R u7 Z716 7),(R (R Z5125 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1642,Z6892,Z1642,Z1642⟩,Z2665,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4264 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1032,Z5420,Z1032,Z1032⟩,⟨Z1860,Z7264,Z1860,Z1860⟩,(R Z3119 u122 122)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1222,(R Z5619 u107 107),Z1222,Z1222⟩,⟨Z2194,Z7614,Z2194,Z2194⟩,Z3452⟩,⟨⟨(R u76 Z589 76),(R (R Z5058 u20 20) u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1496 u125 125),Z6757,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u57 Z2516 57),Z3661⟩,⟨⟨Z758,(R (R (R Z5160 u20 20) u84 84) u107 107),Z758,Z758⟩,⟨(R u65 Z1689 65),(R Z6961 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2744 u54 54) u61 61),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4097,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),(R Z5213 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u106 Z1746 106),Z7081,(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4386 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1107,(R Z5460 u117 117),Z1107,Z1107⟩,⟨(R u40 Z1935 40),(R Z7450 u28 28),(R u40 Z1935 40),(R u40 Z1935 40)⟩,Z3319⟩,⟨⟨(R u1 Z398 1),(R Z4947 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1312 u28 28),(R Z5703 u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u106 (R u76 Z2281 76) 106),(R Z7703 u52 52),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,Z3521⟩,⟨⟨Z637,(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),Z637,Z637⟩,⟨(R u63 Z1566 63),Z6838,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R Z2610 u122 122),Z3763⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4141 u20 20) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z881,(R Z5299 u117 117),Z881,Z881⟩,⟨Z1790,Z7145,Z1790,Z1790⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z298,Z4461,Z298,Z298⟩,⟨Z1128,Z5530,Z1128,Z1128⟩,⟨(R u7 Z1992 7),Z7518,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3372⟩,⟨⟨(R u106 (R u76 Z479 76) 106),Z4980,(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨Z1384,(R Z5800 u107 107),Z1384,Z1384⟩,⟨(R (R Z2370 u42 42) u45 45),(R Z7750 u28 28),(R (R Z2370 u42 42) u45 45),(R (R Z2370 u42 42) u45 45)⟩,Z3574⟩,⟨⟨Z683,(R (R Z5108 u20 20) u84 84),Z683,Z683⟩,⟨(R Z1605 u127 127),Z6878,(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2646,Z3826⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4172 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z940 u20 20),(R Z5350 u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1827,Z7242,Z1827,Z1827⟩,Z3071⟩,⟨⟨(R u71 Z325 71),(R Z4598 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),(R Z5589 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u56 (R u40 Z2047 40) 56),Z7584,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,Z3422⟩,⟨⟨(R u76 Z577 76),Z5010,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1461,Z6625,Z1461,Z1461⟩,⟨(R Z2477 u64 64),Z7799,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3620⟩,⟨⟨(R u7 Z723 7),(R (R Z5132 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1650,Z6897,Z1650,Z1650⟩,Z2706,Z3866⟩⟩,⟨⟨⟨Z141,(R Z4306 u90 90),Z141,Z141⟩,⟨Z1054,Z5429,Z1054,Z1054⟩,⟨Z1868,Z7287,Z1868,Z1868⟩,(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z4909 u20 20) u84 84),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R Z1232 u120 120),(R Z5639 u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2202,Z7636,Z2202,Z2202⟩,Z3458⟩,⟨⟨(R u76 Z593 76),(R (R Z5062 u20 20) u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u126 Z1530 126),Z6789,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u121 Z2542 121),Z3675⟩,⟨⟨Z782,(R (R (R Z5174 u20 20) u84 84) u117 117),Z782,Z782⟩,⟨(R u65 Z1701 65),Z6988,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2825,(R (R Z3903 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4051 u20 20) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z791 76),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1724,(R (R Z6999 u28 28) u52 52),Z1724,Z1724⟩,(R u56 Z2832 56)⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z4322,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1076,(R Z5439 u117 117),Z1076,Z1076⟩,⟨Z1894,(R Z7413 u28 28),Z1894,Z1894⟩,(R u63 Z3231 63)⟩,⟨⟨(R u71 Z362 71),(R (R Z4916 u20 20) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1242 57),Z5661,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2213,Z7677,Z2213,Z2213⟩,Z3475⟩,⟨⟨(R u76 Z598 76),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u126 Z1546 126),(R Z6808 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R (R Z2581 u52 52) u54 54),Z3692⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4114,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),(R Z5231 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1754,(R Z7118 u28 28),Z1754,Z1754⟩,(R u57 Z2939 57)⟩,⟨⟨Z269,Z4414,Z269,Z269⟩,⟨Z1114,Z5488,Z1114,Z1114⟩,⟨(R (R Z1971 u104 104) u110 110),Z7467,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,Z3328⟩,⟨⟨(R u65 Z427 65),Z4955,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1364 u28 28),Z5732,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u76 Z2286 76),(R Z7728 u52 52),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3545⟩,⟨⟨Z653,(R (R Z5091 u20 20) u84 84),Z653,Z653⟩,⟨Z1580,(R (R Z6846 u28 28) u52 52),Z1580,Z1580⟩,Z2629,Z3783⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4146 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z897,(R (R Z5318 u90 90) u107 107),Z897,Z897⟩,⟨(R Z1813 u107 107),Z7157,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z312 7),(R Z4499 u117 117),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1139 7),Z5540,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),(R Z7524 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3380⟩,⟨⟨(R Z515 u12 12),(R Z4987 u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1390,(R Z5839 u117 117),Z1390,Z1390⟩,⟨(R Z2423 u45 45),(R Z7758 u28 28),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3593⟩,⟨⟨(R Z703 u110 110),(R (R Z5115 u20 20) u84 84),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6885,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2652,Z3835⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4183 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z961,(R Z5367 u90 90),Z961,Z961⟩,⟨Z1847,(R Z7250 u28 28),Z1847,Z1847⟩,Z3104⟩,⟨⟨(R u71 Z330 71),(R Z4659 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),(R Z5599 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u106 Z2177 106),(R Z7590 u28 28),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3430⟩,⟨⟨(R u76 Z582 76),Z5037,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6733,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2502 u104 104) u110 110),(R Z7828 u52 52),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,Z3641⟩,⟨⟨(R u71 Z740 71),(R (R Z5141 u20 20) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1656,Z6916,Z1656,Z1656⟩,(R (R Z2718 u84 84) u120 120),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4067,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z798,(R Z5194 u90 90),Z798,Z798⟩,⟨(R Z1736 u42 42),Z7021,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u63 Z2840 63)⟩,⟨⟨(R Z190 u84 84),(R Z4334 u107 107),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1088,Z5447,Z1088,Z1088⟩,⟨(R u109 Z1902 109),Z7437,(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z368 71),Z4922,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1276 121),Z5687,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2248,(R Z7691 u28 28),Z2248,Z2248⟩,Z3500⟩,⟨⟨(R Z623 u45 45),(R (R (R Z5075 u20 20) u84 84) u90 90),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1555,(R Z6829 u28 28),Z1555,Z1555⟩,Z2589,Z3727⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4125 u20 20) u84 84) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z851 65),Z5256,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 Z1758 106),Z7124,(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨Z289,Z4427,Z289,Z289⟩,⟨Z1119,Z5501,Z1119,Z1119⟩,⟨(R (R Z1976 u104 104) u110 110),Z7485,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,Z3341⟩,⟨⟨Z446,(R Z4962 u117 117),Z446,Z446⟩,⟨Z1373,Z5738,Z1373,Z1373⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R Z7738 u28 28),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,Z3563⟩,⟨⟨Z665,(R (R Z5097 u20 20) u84 84),Z665,Z665⟩,⟨Z1590,Z6856,Z1590,Z1590⟩,(R Z2635 u52 52),Z3801⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4162 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z913 u84 84),(R Z5327 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1817 u107 107),Z7216,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z317 7),Z4529,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),Z5566,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2022 71),(R Z7530 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3386⟩,⟨⟨(R u76 Z522 76),Z4996,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u76 Z1426 76),(R Z5864 u117 117),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u40 Z2456 40),(R (R Z7766 u28 28) u52 52),(R u40 Z2456 40),(R u40 Z2456 40)⟩,Z3611⟩,⟨⟨(R u7 Z710 7),(R (R Z5121 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1638,Z6889,Z1638,Z1638⟩,Z2660,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4254 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z968 u84 84),(R (R Z5384 u90 90) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1854,Z7258,Z1854,Z1854⟩,Z3116⟩,⟨⟨Z334,(R Z4715 u117 117),Z334,Z334⟩,⟨(R u56 Z1202 56),(R Z5604 u117 117),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),(R (R Z7595 u28 28) u52 52),(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122)⟩,Z3446⟩,⟨⟨(R u76 Z586 76),(R Z5043 u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1487,Z6744,Z1487,Z1487⟩,(R u57 Z2509 57),Z3647⟩,⟨⟨(R u71 Z748 71),(R (R Z5146 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1663 1),(R Z6936 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2740 u54 54) u61 61),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4078,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z808,Z5208,Z808,Z808⟩,⟨Z1741,(R Z7072 u28 28),Z1741,Z1741⟩,(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4371,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1104,(R Z5455 u107 107),Z1104,Z1104⟩,⟨(R u40 Z1925 40),(R Z7446 u28 28),(R u40 Z1925 40),(R u40 Z1925 40)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u1 Z392 1),(R Z4941 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1296,(R Z5694 u117 117),Z1296,Z1296⟩,⟨(R (R Z2268 u12 12) u42 42),(R Z7696 u28 28),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,Z3506⟩,⟨⟨Z631,(R (R (R Z5081 u20 20) u84 84) u90 90),Z631,Z631⟩,⟨(R u63 Z1562 63),Z6833,(R u63 Z1562 63),(R u63 Z1562 63)⟩,Z2605,Z3756⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4134 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z859,(R Z5283 u107 107),Z859,Z859⟩,⟨Z1779,(R Z7130 u28 28),Z1779,Z1779⟩,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩,⟨⟨Z294,Z4447,Z294,Z294⟩,⟨Z1125,Z5519,Z1125,Z1125⟩,⟨(R u40 (R u7 Z1986 7) 40),Z7513,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,Z3355⟩,⟨⟨(R u106 (R u76 Z470 76) 106),Z4973,(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨Z1378,(R Z5748 u117 117),Z1378,Z1378⟩,⟨(R u62 Z2362 62),(R Z7744 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3569⟩,⟨⟨(R Z678 u30 30),(R (R Z5103 u20 20) u84 84),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R Z1602 u127 127),Z6866,(R Z1602 u127 127),(R Z1602 u127 127)⟩,Z2643,Z3808⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4166 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z917,(R Z5345 u90 90),Z917,Z917⟩,⟨Z1822,Z7239,Z1822,Z1822⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z321 71),Z4548,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),Z5579,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u56 (R u40 Z2042 40) 56),Z7579,(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,Z3413⟩,⟨⟨(R u76 Z574 76),Z5006,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6409 u28 28),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u40 Z2465 40),Z7779,(R u40 Z2465 40),(R u40 Z2465 40)⟩,Z3616⟩,⟨⟨(R u7 Z719 7),(R (R Z5127 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1643,Z6893,Z1643,Z1643⟩,Z2694,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4266 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1044,(R Z5422 u107 107),Z1044,Z1044⟩,⟨Z1864,Z7271,Z1864,Z1864⟩,(R Z3120 u122 122)⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z4906 u20 20) u84 84),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R Z1229 u84 84),Z5632,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2196,Z7615,Z2196,Z2196⟩,Z3454⟩,⟨⟨(R u76 Z590 76),(R (R Z5059 u20 20) u84 84),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1497 u125 125),Z6760,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u57 Z2518 57),Z3663⟩,⟨⟨Z774,(R (R (R Z5163 u20 20) u84 84) u107 107),Z774,Z774⟩,⟨(R u65 Z1692 65),(R Z6982 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 Z2815 126),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4102,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),Z5215,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u106 Z1749 106),Z7084,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R (R Z2877 u117 117) u127 127)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4394,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,Z5462,Z1108,Z1108⟩,⟨(R u40 Z1937 40),(R (R Z7451 u28 28) u52 52),(R u40 Z1937 40),(R u40 Z1937 40)⟩,Z3321⟩,⟨⟨(R u65 Z415 65),(R Z4950 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5718 u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u106 Z2282 106),Z7705,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3524⟩,⟨⟨(R u109 Z641 109),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u63 Z1569 63),(R Z6839 u28 28),(R u63 Z1569 63),(R u63 Z1569 63)⟩,(R Z2611 u122 122),Z3775⟩⟩,⟨⟨⟨Z35,(R (R Z4142 u20 20) u84 84),Z35,Z35⟩,⟨Z882,(R Z5308 u117 117),Z882,Z882⟩,⟨Z1791,Z7148,Z1791,Z1791⟩,Z3018⟩,⟨⟨(R u7 Z304 7),Z4462,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1129,Z5535,Z1129,Z1129⟩,⟨(R u7 Z1993 7),Z7519,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3373⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R Z4982 u107 107),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨Z1386,(R Z5802 u107 107),Z1386,Z1386⟩,⟨Z2401,(R Z7751 u28 28),Z2401,Z2401⟩,Z3575⟩,⟨⟨Z689,(R (R Z5109 u20 20) u84 84),Z689,Z689⟩,⟨Z1606,(R Z6879 u52 52),Z1606,Z1606⟩,Z2647,Z3827⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4174 u20 20) u84 84) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z941 u20 20),(R Z5352 u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u40 Z1829 40),Z7244,(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R u71 Z326 71),(R Z4602 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),Z5591,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u56 (R u40 Z2049 40) 56),(R Z7586 u52 52),(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,Z3424⟩,⟨⟨(R u76 Z578 76),(R Z5023 u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1464,Z6649,Z1464,Z1464⟩,⟨Z2486,Z7802,Z2486,Z2486⟩,Z3632⟩,⟨⟨(R u7 Z725 7),(R (R Z5133 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1652,Z6898,Z1652,Z1652⟩,(R Z2713 u120 120),Z3868⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4307 u90 90),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1070,Z5432,Z1070,Z1070⟩,⟨(R Z1869 u104 104),(R Z7297 u28 28),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u7 Z342 7),(R (R Z4910 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5643 u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2204,(R Z7643 u28 28),Z2204,Z2204⟩,Z3469⟩,⟨⟨(R u76 Z594 76),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u126 Z1535 126),Z6795,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u121 Z2547 121),Z3677⟩,⟨⟨(R Z783 u12 12),(R (R Z5176 u20 20) u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1704 65),(R Z6992 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u56 Z2826 56),Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4055,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z795 76),(R (R Z5185 u20 20) u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1733 u42 42),Z7012,(R Z1733 u42 42),(R Z1733 u42 42)⟩,(R u63 (R u56 Z2834 56) 63)⟩,⟨⟨(R u76 Z178 76),Z4323,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1077,Z5441,Z1077,Z1077⟩,⟨(R Z1895 u45 45),(R Z7434 u28 28),(R Z1895 u45 45),(R Z1895 u45 45)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1245 57),(R Z5673 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2215,(R Z7688 u28 28),Z2215,Z2215⟩,Z3489⟩,⟨⟨Z599,(R (R Z5071 u20 20) u84 84),Z599,Z599⟩,⟨(R Z1547 u90 90),Z6811,(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R (R Z2582 u52 52) u54 54),Z3696⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4115,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z845 65),Z5240,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1755 106),Z7119,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u57 Z2941 57)⟩,⟨⟨Z270,Z4415,Z270,Z270⟩,⟨Z1115,(R Z5490 u117 117),Z1115,Z1115⟩,⟨(R (R Z1972 u104 104) u110 110),Z7470,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,Z3333⟩,⟨⟨(R u65 Z430 65),Z4959,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1369,Z5733,Z1369,Z1369⟩,⟨(R u76 Z2287 76),Z7729,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3546⟩,⟨⟨Z654,(R (R (R Z5093 u20 20) u84 84) u107 107),Z654,Z654⟩,⟨Z1581,(R Z6847 u28 28),Z1581,Z1581⟩,Z2632,Z3786⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4147 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z909,(R Z5320 u90 90),Z909,Z909⟩,⟨Z1814,Z7191,Z1814,Z1814⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u7 Z314 7),Z4506,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),(R Z5552 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),(R Z7527 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3382⟩,⟨⟨(R Z517 u12 12),Z4989,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1391,(R Z5843 u117 117),Z1391,Z1391⟩,⟨(R u109 Z2429 109),(R Z7763 u28 28),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3594⟩,⟨⟨(R Z704 u110 110),(R (R Z5116 u20 20) u84 84),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1634,Z6886,Z1634,Z1634⟩,Z2656,Z3839⟩⟩,⟨⟨⟨Z87,Z4209,Z87,Z87⟩,⟨(R Z964 u84 84),(R Z5368 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1848,(R Z7254 u28 28),Z1848,Z1848⟩,Z3106⟩,⟨⟨(R u71 Z331 71),Z4667,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,Z5601,Z1182,Z1182⟩,⟨(R (R (R u106 (R Z2183 u105 105) 106) u110 110) u122 122),(R Z7591 u28 28),(R (R (R u106 (R Z2183 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2183 u105 105) 106) u110 110) u122 122)⟩,Z3441⟩,⟨⟨(R u76 Z583 76),(R Z5038 u117 117),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1475,(R Z6738 u28 28),Z1475,Z1475⟩,⟨(R Z2503 u110 110),Z7829,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3642⟩,⟨⟨(R u71 Z742 71),(R (R Z5142 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1657,(R Z6922 u28 28),Z1657,Z1657⟩,Z2731,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4071,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z800,(R Z5196 u90 90),Z800,Z800⟩,⟨(R Z1738 u42 42),Z7042,(R Z1738 u42 42),(R Z1738 u42 42)⟩,(R u63 Z2842 63)⟩,⟨⟨Z194,Z4346,Z194,Z194⟩,⟨(R (R Z1100 u30 30) u54 54),Z5448,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u109 Z1908 109),Z7440,(R u109 Z1908 109),(R u109 Z1908 109)⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z386 u104 104),(R Z4937 u90 90),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u121 Z1277 121),Z5688,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2250,(R Z7693 u28 28),Z2250,Z2250⟩,Z3501⟩,⟨⟨(R Z625 u45 45),(R (R (R Z5076 u20 20) u84 84) u90 90),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1556,Z6830,Z1556,Z1556⟩,Z2596,Z3729⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4127 u20 20) u84 84) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z853 65),Z5263,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1761,(R Z7126 u52 52),Z1761,Z1761⟩,(R u121 Z2955 121)⟩,⟨⟨Z290,(R Z4434 u107 107),Z290,Z290⟩,⟨Z1121,(R Z5504 u117 117),Z1121,Z1121⟩,⟨Z1977,Z7490,Z1977,Z1977⟩,Z3351⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z4966,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1375,(R Z5739 u117 117),Z1375,Z1375⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R Z7739 u28 28) u52 52),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3564⟩,⟨⟨(R Z675 u30 30),(R (R (R Z5098 u20 20) u84 84) u117 117),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1591,Z6859,Z1591,Z1591⟩,(R Z2638 u52 52),Z3803⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4163 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5328 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1818,(R Z7217 u28 28),Z1818,Z1818⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z318 71),(R Z4539 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),(R Z5568 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),Z7548,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3388⟩,⟨⟨Z531,Z4997,Z531,Z531⟩,⟨Z1427,Z6001,Z1427,Z1427⟩,⟨(R u40 Z2459 40),(R Z7767 u28 28),(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3613⟩,⟨⟨(R u7 Z713 7),(R (R Z5122 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1640,Z6890,Z1640,Z1640⟩,Z2661,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4262 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,(R (R Z5388 u90 90) u107 107),Z969,Z969⟩,⟨Z1858,Z7261,Z1858,Z1858⟩,Z3117⟩,⟨⟨(R u7 Z335 7),(R Z4716 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1203 u20 20),Z5606,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z7596 u28 28),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,Z3449⟩,⟨⟨(R u76 Z587 76),(R Z5047 u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1490,Z6745,Z1490,Z1490⟩,(R u57 Z2512 57),Z3649⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5158 u20 20) u84 84) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1666 1),Z6945,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2741 u54 54) u61 61),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4079,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z811,Z5210,Z811,Z811⟩,⟨(R u106 Z1743 106),Z7074,(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R (R Z2874 u117 117) u120 120)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4374,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,Z5457,Z1105,Z1105⟩,⟨(R u40 Z1926 40),(R Z7447 u28 28),(R u40 Z1926 40),(R u40 Z1926 40)⟩,Z3317⟩,⟨⟨(R u1 Z395 1),(R Z4945 u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5696,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u106 Z2279 106),Z7698,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3517⟩,⟨⟨(R u109 Z632 109),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u63 Z1563 63),Z6835,(R u63 Z1563 63),(R u63 Z1563 63)⟩,(R Z2607 u122 122),Z3757⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4138 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z864,(R Z5294 u117 117),Z864,Z864⟩,⟨Z1787,(R (R Z7135 u28 28) u52 52),Z1787,Z1787⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z295,Z4450,Z295,Z295⟩,⟨Z1126,Z5521,Z1126,Z1126⟩,⟨(R u40 (R u7 Z1987 7) 40),Z7514,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,Z3357⟩,⟨⟨(R u106 Z473 106),Z4977,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1379,(R Z5796 u107 107),Z1379,Z1379⟩,⟨(R u62 Z2364 62),(R (R Z7746 u28 28) u52 52),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3570⟩,⟨⟨Z679,(R (R Z5104 u20 20) u84 84),Z679,Z679⟩,⟨(R Z1603 u127 127),(R Z6867 u52 52),(R Z1603 u127 127),(R Z1603 u127 127)⟩,Z2644,Z3809⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4170 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z935,(R Z5346 u90 90),Z935,Z935⟩,⟨(R u40 Z1823 40),Z7240,(R u40 Z1823 40),(R u40 Z1823 40)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z322 71),(R Z4594 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),(R Z5582 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u56 (R u40 Z2044 40) 56),Z7580,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,Z3415⟩,⟨⟨(R u76 Z575 76),Z5007,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1447,(R Z6553 u28 28),Z1447,Z1447⟩,⟨(R u40 Z2469 40),Z7791,(R u40 Z2469 40),(R u40 Z2469 40)⟩,Z3618⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5129 u20 20) u84 84) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1646,Z6894,Z1646,Z1646⟩,Z2695,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4278 u90 90) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1046,Z5424,Z1046,Z1046⟩,⟨(R Z1866 u104 104),Z7274,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R Z3121 u122 122)⟩,⟨⟨(R u7 Z339 7),(R (R Z4907 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5634 u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2198,Z7627,Z2198,Z2198⟩,Z3455⟩,⟨⟨(R u76 Z591 76),(R (R Z5060 u20 20) u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1498 u125 125),Z6768,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u121 Z2535 121),Z3665⟩,⟨⟨(R Z779 u12 12),(R (R Z5172 u20 20) u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1695 65),Z6983,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 Z2816 126),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4105 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z827 1),Z5216,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1750,Z7088,Z1750,Z1750⟩,(R u56 (R u40 Z2888 40) 56)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4402,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1109,(R Z5474 u107 107),Z1109,Z1109⟩,⟨(R Z1949 u54 54),Z7453,(R Z1949 u54 54),(R Z1949 u54 54)⟩,Z3323⟩,⟨⟨(R u65 Z418 65),Z4952,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,(R Z5719 u107 107),Z1341,Z1341⟩,⟨(R u106 (R u76 Z2283 76) 106),Z7708,(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,Z3527⟩,⟨⟨(R u109 Z644 109),(R (R Z5088 u20 20) u84 84),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u63 Z1571 63),(R Z6840 u28 28),(R u63 Z1571 63),(R u63 Z1571 63)⟩,(R Z2612 u122 122),Z3776⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4143 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z884,(R Z5314 u90 90),Z884,Z884⟩,⟨Z1792,Z7151,Z1792,Z1792⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u7 Z306 7),Z4469,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1132 7),Z5536,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),(R Z7520 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3375⟩,⟨⟨(R u106 Z484 106),Z4984,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1387,(R (R Z5803 u107 107) u117 117),Z1387,Z1387⟩,⟨(R u63 Z2407 63),(R (R Z7752 u28 28) u52 52),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3579⟩,⟨⟨(R Z700 u110 110),(R (R Z5110 u20 20) u84 84),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1614,Z6880,Z1614,Z1614⟩,Z2648,Z3829⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4175 u20 20) u84 84) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z942 u20 20),(R Z5358 u90 90),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u40 Z1831 40),(R Z7246 u52 52),(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u71 Z327 71),(R (R Z4607 u107 107) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),Z5592,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u40 Z2052 40),Z7587,(R u40 Z2052 40),(R u40 Z2052 40)⟩,Z3425⟩,⟨⟨(R u76 Z579 76),(R (R Z5025 u107 107) u117 117),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6705,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2487,(R Z7813 u52 52),Z2487,Z2487⟩,Z3633⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1653,(R Z6899 u52 52),Z1653,Z1653⟩,(R (R Z2714 u84 84) u120 120),Z3873⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4315,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1072 u117 117),(R Z5434 u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1870 u104 104),(R Z7322 u28 28),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5648 u117 117),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2206,(R Z7649 u28 28),Z2206,Z2206⟩,Z3470⟩,⟨⟨(R u76 Z595 76),(R (R Z5066 u20 20) u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u126 Z1536 126),Z6799,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u121 Z2548 121),Z3689⟩,⟨⟨(R u76 Z785 76),(R (R Z5178 u20 20) u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1712,(R Z6993 u28 28),Z1712,Z1712⟩,(R u63 (R u56 Z2827 56) 63),(R Z3939 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4058 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z796 76),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1734 u42 42),Z7015,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u63 Z2836 63)⟩,⟨⟨(R u76 Z182 76),Z4326,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1079,Z5443,Z1079,Z1079⟩,⟨(R Z1897 u45 45),Z7435,(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z365 71),(R (R Z4919 u20 20) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1248 57),(R (R Z5676 u107 107) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,(R Z7689 u28 28),Z2242,Z2242⟩,Z3491⟩,⟨⟨Z620,(R (R (R Z5073 u20 20) u84 84) u90 90),Z620,Z620⟩,⟨Z1553,Z6814,Z1553,Z1553⟩,(R Z2585 u54 54),Z3716⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4121 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),(R Z5243 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u106 Z1756 106),Z7120,(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u57 Z2946 57)⟩,⟨⟨Z271,Z4422,Z271,Z271⟩,⟨Z1116,(R Z5495 u117 117),Z1116,Z1116⟩,⟨(R (R Z1974 u104 104) u110 110),Z7473,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,Z3335⟩,⟨⟨(R Z436 u105 105),Z4960,(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1370,(R Z5734 u117 117),Z1370,Z1370⟩,⟨(R u109 Z2336 109),(R Z7734 u28 28),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3547⟩,⟨⟨Z657,(R (R Z5095 u20 20) u84 84),Z657,Z657⟩,⟨Z1582,Z6849,Z1582,Z1582⟩,Z2633,Z3787⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4154 u20 20) u84 84) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5321 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1815 u107 107),(R Z7192 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u7 Z315 7),(R Z4518 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),(R (R Z5555 u107 107) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),(R Z7528 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3384⟩,⟨⟨(R Z518 u12 12),Z4991,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1392,(R Z5853 u117 117),Z1392,Z1392⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z7764 u28 28) u52 52),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3596⟩,⟨⟨Z705,(R (R (R Z5118 u20 20) u84 84) u107 107),Z705,Z705⟩,⟨Z1635,Z6887,Z1635,Z1635⟩,Z2657,Z3840⟩⟩,⟨⟨⟨Z88,Z4229,Z88,Z88⟩,⟨(R Z966 u84 84),(R Z5371 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1852,(R (R Z7255 u28 28) u52 52),Z1852,Z1852⟩,Z3114⟩,⟨⟨(R u71 Z332 71),(R Z4679 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u56 Z1191 56),Z5602,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122),(R Z7593 u28 28),(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122)⟩,Z3443⟩,⟨⟨(R u76 Z584 76),Z5040,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1484,Z6740,Z1484,Z1484⟩,⟨(R (R Z2506 u104 104) u110 110),(R Z7832 u52 52),(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,Z3644⟩,⟨⟨(R u71 Z745 71),(R (R Z5143 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1658,Z6931,Z1658,Z1658⟩,Z2735,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4074,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z802 76),(R Z5197 u90 90),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1739,Z7046,Z1739,Z1739⟩,(R u63 Z2843 63)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4362,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5450 u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1920 u117 117),(R Z7442 u52 52),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u126 Z3303 126)⟩,⟨⟨Z387,(R Z4939 u90 90),Z387,Z387⟩,⟨(R u121 Z1279 121),(R Z5689 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2259,(R Z7694 u28 28),Z2259,Z2259⟩,Z3503⟩,⟨⟨Z628,(R (R (R Z5077 u20 20) u84 84) u90 90),Z628,Z628⟩,⟨(R u63 Z1557 63),Z6831,(R u63 Z1557 63),(R u63 Z1557 63)⟩,Z2598,Z3732⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4130 u20 20) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),(R Z5264 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,(R Z7128 u28 28),Z1765,Z1765⟩,(R u121 Z2957 121)⟩,⟨⟨Z292,(R Z4435 u107 107),Z292,Z292⟩,⟨Z1123,(R Z5512 u107 107),Z1123,Z1123⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z7491 u28 28),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,Z3352⟩,⟨⟨(R (R Z464 u12 12) u42 42),Z4968,(R (R Z464 u12 12) u42 42),(R (R Z464 u12 12) u42 42)⟩,⟨Z1376,(R Z5743 u117 117),Z1376,Z1376⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R Z7740 u28 28),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,Z3566⟩,⟨⟨(R Z676 u30 30),(R (R Z5100 u20 20) u84 84),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1600,(R Z6861 u52 52),Z1600,Z1600⟩,Z2640,Z3805⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4164 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z915 u90 90),(R Z5340 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u40 Z1819 40),Z7224,(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z319 71),Z4546,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),(R Z5573 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2024 u104 104),(R Z7568 u28 28),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3390⟩,⟨⟨(R Z545 u107 107),(R Z4998 u117 117),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u76 Z1430 76),Z6029,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2461,(R (R Z7768 u28 28) u52 52),Z2461,Z2461⟩,Z3614⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1641,(R Z6891 u28 28),Z1641,Z1641⟩,Z2663,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4263 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R Z5406 u90 90),Z1023,Z1023⟩,⟨Z1859,Z7262,Z1859,Z1859⟩,(R Z3118 u122 122)⟩,⟨⟨(R u7 Z336 7),(R (R Z4904 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1210,(R Z5618 u107 107),Z1210,Z1210⟩,⟨Z2191,Z7609,Z2191,Z2191⟩,Z3451⟩,⟨⟨(R u76 Z588 76),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1495 u125 125),Z6753,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u57 Z2515 57),Z3651⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1672 1),Z6948,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2743 u54 54) u61 61),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4086 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),Z5211,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1744,Z7075,Z1744,Z1744⟩,(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4385 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1106,Z5458,Z1106,Z1106⟩,⟨(R u40 Z1928 40),(R Z7449 u28 28),(R u40 Z1928 40),(R u40 Z1928 40)⟩,Z3318⟩,⟨⟨(R u1 Z396 1),(R Z4946 u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5698 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u106 Z2280 106),Z7701,(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3519⟩,⟨⟨(R u109 Z635 109),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1564,(R Z6837 u52 52),Z1564,Z1564⟩,(R Z2608 u122 122),Z3762⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4139 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z873,Z5296,Z873,Z873⟩,⟨Z1788,Z7138,Z1788,Z1788⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z296,(R Z4455 u117 117),Z296,Z296⟩,⟨Z1127,Z5525,Z1127,Z1127⟩,⟨(R u7 Z1990 7),Z7515,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3359⟩,⟨⟨(R u76 Z477 76),Z4979,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1381,(R (R Z5798 u107 107) u117 117),Z1381,Z1381⟩,⟨(R u62 Z2368 62),(R Z7747 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3572⟩,⟨⟨Z680,(R (R (R Z5106 u20 20) u84 84) u107 107),Z680,Z680⟩,⟨(R Z1604 u127 127),Z6868,(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2645,Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4171 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z938 u20 20),(R Z5347 u90 90),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u40 Z1825 40),Z7241,(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨(R u71 Z324 71),(R Z4595 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),Z5587,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u40 Z2045 40),Z7581,(R u40 Z2045 40),(R u40 Z2045 40)⟩,Z3420⟩,⟨⟨(R u76 Z576 76),(R Z5008 u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1458,(R Z6565 u28 28),Z1458,Z1458⟩,⟨(R u40 Z2472 40),(R Z7792 u52 52),(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3619⟩,⟨⟨(R u7 Z722 7),(R (R Z5131 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1649,Z6895,Z1649,Z1649⟩,Z2700,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4294 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1051,Z5425,Z1051,Z1051⟩,⟨(R Z1867 u104 104),Z7275,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R Z3123 u122 122)⟩,⟨⟨(R u7 Z340 7),(R (R Z4908 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5636,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2200,(R Z7630 u52 52),Z2200,Z2200⟩,Z3456⟩,⟨⟨(R u76 Z592 76),(R (R Z5061 u20 20) u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1499 u125 125),Z6786,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u121 Z2541 121),Z3670⟩,⟨⟨(R Z780 u12 12),(R (R Z5173 u20 20) u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1698 65),Z6984,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 Z2818 126),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4106 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z830 1),(R Z5218 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u106 Z1752 106),(R Z7097 u28 28),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩,⟨⟨Z247,(R Z4407 u117 117),Z247,Z247⟩,⟨Z1110,(R Z5475 u107 107),Z1110,Z1110⟩,⟨Z1957,Z7454,Z1957,Z1957⟩,Z3324⟩,⟨⟨(R u65 Z421 65),Z4953,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,(R (R Z5721 u107 107) u117 117),Z1358,Z1358⟩,⟨(R u106 (R u76 Z2284 76) 106),Z7714,(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,Z3528⟩,⟨⟨Z646,(R (R Z5089 u20 20) u84 84),Z646,Z646⟩,⟨(R u63 Z1572 63),(R Z6841 u28 28),(R u63 Z1572 63),(R u63 Z1572 63)⟩,Z2613,Z3778⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4144 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z885 u20 20),(R Z5315 u90 90),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1794,Z7154,Z1794,Z1794⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z308 7),(R Z4478 u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1135 7),Z5537,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),Z7521,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3376⟩,⟨⟨Z512,Z4985,Z512,Z512⟩,⟨Z1388,(R (R Z5807 u107 107) u117 117),Z1388,Z1388⟩,⟨(R u63 Z2418 63),(R Z7753 u28 28),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3589⟩,⟨⟨(R Z701 u110 110),(R (R (R Z5111 u20 20) u84 84) u117 117),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6883 u52 52),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2649,Z3830⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4176 u20 20) u84 84) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z943,(R Z5361 u90 90),Z943,Z943⟩,⟨(R u40 Z1836 40),Z7247,(R u40 Z1836 40),(R u40 Z1836 40)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u71 Z328 71),(R Z4613 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),(R Z5594 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2097 57),(R Z7588 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3427⟩,⟨⟨(R u76 Z580 76),(R Z5027 u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6713,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2490,(R Z7817 u52 52),Z2490,Z2490⟩,Z3635⟩,⟨⟨(R u71 Z736 71),(R (R Z5136 u20 20) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1654,Z6900,Z1654,Z1654⟩,(R (R Z2715 u84 84) u120 120),Z3874⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4318,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1073 u117 117),Z5436,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1871,(R Z7353 u28 28),Z1871,Z1871⟩,(R u126 Z3208 126)⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R Z4914 u20 20) u84 84),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1235,Z5656,Z1235,Z1235⟩,⟨Z2207,(R (R Z7650 u28 28) u52 52),Z2207,Z2207⟩,Z3471⟩,⟨⟨(R u76 Z596 76),(R (R Z5067 u20 20) u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u126 Z1541 126),Z6802,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2560,Z3690⟩,⟨⟨Z787,(R (R (R Z5179 u20 20) u84 84) u117 117),Z787,Z787⟩,⟨Z1715,(R Z6994 u28 28),Z1715,Z1715⟩,(R u56 Z2828 56),Z3947⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27260 ok27260)
